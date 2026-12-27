module

public import R411
public import Solution.Objects

@[expose] public section

namespace PalomarR411

open Filter MeasureTheory FourierTransform
open scoped Classical ENNReal NNReal Topology

noncomputable section
set_option maxHeartbeats 2500000

namespace ProjectionTelescope

variable {d b B q J u n : ℕ} {R : Type*}

/-- Select the incoming signal at each vertex using its unique parent. -/
lemma inputs (τ : Tree d b B q J u) (P : Fin u → Op n) (f : Hilb n) :
    ∃ g : Fin u → Hilb n, g τ.root = f ∧
      ∀ A C, C ∈ τ.kids A → g C = P C (g A) := by
  let par (C : Fin u) := if h : C ≠ τ.root then (τ.parent C h).exists.choose else τ.root
  have hpar (A C : Fin u) (h : C ∈ τ.kids A) : par C = A := by
    have hc : C ≠ τ.root := fun e => by
      have := (τ.levelZero C).mpr e
      have := τ.nextLevel A C h
      omega
    rw [show par C = (τ.parent C hc).exists.choose by simp [par, hc]]
    exact (τ.parent C hc).unique (τ.parent C hc).exists.choose_spec h
  let G : ℕ → Fin u → Hilb n := Nat.rec (motive := fun _ => Fin u → Hilb n)
    (fun _ => f) (fun _ prev C => P C (prev (par C)))
  refine ⟨fun A => G (τ.depth A) A, ?_, ?_⟩
  · simp [G, (τ.levelZero τ.root).mpr rfl]
  · intro A C h
    change G (τ.depth C) C = P C (G (τ.depth A) A)
    rw [τ.nextLevel A C h]
    change P C (G (τ.depth A) (par C)) = _
    rw [hpar A C h]

lemma residual_le {P : Op n} {s : Set (E n)} (hp : isProjection P s) (f : Hilb n) :
    ‖f - P f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq (f - P f), ← Lp.norm_fourier_eq f, fourier_sub]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (𝓕 f) (𝓕 (P f)), hp.2 f] with ξ he hm
  rw [he, Pi.sub_apply, hm]
  by_cases h : ξ ∈ s <;> simp [h]

lemma leaf_zero {P : Op n} {s : Set (E n)} (hp : isProjection P s)
    (hs : s = ∅) (f : Hilb n) : P f = 0 := by
  apply (Lp.fourierTransformₗᵢ (E n) ℂ).injective
  change 𝓕 (P f) = 𝓕 (0 : Hilb n)
  rw [FourierTransform.fourier_zero]
  apply Lp.ext
  filter_upwards [hp.2 f, Lp.coeFn_zero ℂ 2 (volume : Measure (E n))] with ξ h z
  rw [h, z]
  simp [hs]

/-- Each nonroot signal has the parent's spectrum restricted to its own mask.
Earlier restrictions can only decrease the modulus. -/
lemma spectrum (τ : Tree d b B q J u) (P : Fin u → Op n) (mask : Fin u → Set (E n))
    (hp : ∀ A, isProjection (P A) (mask A)) (f : Hilb n) (g : Fin u → Hilb n)
    (hg : g τ.root = f) (hedge : ∀ A C, C ∈ τ.kids A → g C = P C (g A)) :
    ∀ᵐ ξ : E n ∂volume, ∀ A,
      ‖(𝓕 (g A)) ξ‖ₑ ≤ ‖(𝓕 f) ξ‖ₑ ∧
      (A ≠ τ.root → ξ ∉ mask A → (𝓕 (g A)) ξ = 0) := by
  filter_upwards [ae_all_iff.mpr (fun C => ae_all_iff.mpr
    (fun A => (hp C).2 (g A)))] with ξ hx
  intro A
  induction h : τ.depth A using Nat.strong_induction_on generalizing A with
  | ind j ih =>
    by_cases he : A = τ.root
    · simp [he, hg]
    obtain ⟨U, hu⟩ := (τ.parent A he).exists
    have huj := τ.nextLevel U A hu
    have prev := (ih (τ.depth U) (by omega) U rfl).1
    rw [hedge U A hu, hx A U]
    by_cases hm : ξ ∈ mask A
    · exact ⟨by simpa [hm] using prev, fun _ h => (h hm).elim⟩
    · simp [hm]

/-- Plancherel with a real, almost-everywhere overlap bound. -/
lemma level_energy (τ : Tree d b B q J u) (mask : Fin u → Set (E (d + 1)))
    (f : Hilb (d + 1)) (g : Fin u → Hilb (d + 1))
    (hs : ∀ᵐ ξ : E (d + 1) ∂volume, ∀ A,
      ‖(𝓕 (g A)) ξ‖ₑ ≤ ‖(𝓕 f) ξ‖ₑ ∧
      (A ≠ τ.root → ξ ∉ mask A → (𝓕 (g A)) ξ = 0))
    (j : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (ho : 1 ≤ j → ∀ᵐ ξ : E (d + 1) ∂volume, ξ ≠ 0 →
      ((Finset.univ.filter fun A => τ.depth A = j ∧ ξ ∈ mask A).card : ℝ) ≤ w) :
    (∑ A ∈ Finset.univ.filter (fun A => τ.depth A = j), ‖g A‖ ^ 2) ≤
      (1 + w) * ‖f‖ ^ 2 := by
  let S := Finset.univ.filter (fun A => τ.depth A = j)
  have hpoint : ∀ᵐ ξ : E (d + 1) ∂volume,
      (∑ A ∈ S, ‖(𝓕 (g A)) ξ‖ₑ ^ 2) ≤ ENNReal.ofReal (1+w) * ‖(𝓕 f) ξ‖ₑ ^ 2 := by
    by_cases hj : j = 0
    · have hroot : S = {τ.root} := by ext A; simp [S, hj, τ.levelZero]
      filter_upwards [hs] with ξ hx
      rw [hroot, Finset.sum_singleton]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1+w) := by
        simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1+w by linarith)
      exact (pow_le_pow_left₀ (by positivity) (hx τ.root).1 2).trans
        (le_mul_of_one_le_left' h1)
    have hn : ∀ᵐ ξ : E (d + 1) ∂volume, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hs, hn, ho (by omega)] with ξ hx hξ hcount
    let U := S.filter fun A => ξ ∈ mask A
    have hu : U = Finset.univ.filter (fun A => τ.depth A = j ∧ ξ ∈ mask A) := by
      simp [U, S, Finset.filter_filter]
    have hc : (U.card : ℝ≥0∞) ≤ ENNReal.ofReal (1+w) := by
      rw [hu, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((hcount hξ).trans (by linarith))
    calc
      _ = ∑ A ∈ U, ‖(𝓕 (g A)) ξ‖ₑ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro A ha hnot
        have ha' := (Finset.mem_filter.mp ha).2
        have he : A ≠ τ.root := fun h => hj (ha'.symm.trans ((τ.levelZero A).mpr h))
        have hm : ξ ∉ mask A := fun h => hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
        simp [(hx A).2 he hm]
      _ ≤ ∑ _A ∈ U, ‖(𝓕 f) ξ‖ₑ ^ 2 := Finset.sum_le_sum fun A _ =>
        pow_le_pow_left₀ (by positivity) (hx A).1 2
      _ = (U.card : ℝ≥0∞) * ‖(𝓕 f) ξ‖ₑ ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (1+w) * ‖(𝓕 f) ξ‖ₑ ^ 2 := mul_le_mul_left hc _
    all_goals exact le_rfl
  have hn (v : Hilb (d + 1)) : ENNReal.ofReal (‖v‖^2) =
      ∫⁻ ξ : E (d + 1), ‖(𝓕 v) ξ‖ₑ ^ 2 := by
    rw [← R411.actualL2_norm_sq_energy (𝓕 v), Lp.norm_fourier_eq]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_mul (by positivity), hn f]
  simp_rw [hn]
  rw [← lintegral_finsetSum' _ (fun A _ =>
      ((Lp.stronglyMeasurable (𝓕 (g A))).measurable.enorm.pow_const 2).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae hpoint

/-- A finite parameter set permits one real envelope for all its outputs. -/
lemma local_envelope (I : Finset (Fin q)) (F : Finset R)
    (L : Fin q → R → Op n) (v : Hilb n) (k : ℝ≥0)
    (h : familySize I L v ≤ (k : ℝ≥0∞) * ‖v‖ₑ) :
    ∃ H : R411.ActualRealL2 n, ‖H‖ ≤ (k : ℝ) * ‖v‖ ∧
      ∀ i ∈ I, ∀ r ∈ F, ∀ᵐ x : E n ∂volume, ‖(L i r v) x‖ ≤ H x := by
  let U (z : ↥I × ↥F) := L z.1.val z.2.val v
  have hU : R411.actualOutputLp 2 (R411.actualFamilyMax U) ≤ (k : ℝ≥0∞) * ‖v‖ₑ := by
    rw [R411.actualOutputLp_two_eLpNorm]
    have he : R411.actualFamilyMax U =
        fun x : E n => ⨆ i : ↥I, ⨆ r : ↥F, ‖(L i.val r.val v) x‖ₑ := by
      funext x
      exact iSup_prod (f := fun z : ↥I × ↥F => ‖U z x‖ₑ)
    rw [he]
    have hm : Measurable (fun x : E n => ⨆ i : ↥I, ⨆ r : ↥F, ‖(L i.val r.val v) x‖ₑ) := by
      rw [← he]
      exact R411.actualFamilyMax_measurable U
    rw [← show eLpNorm (fun x : E n => ⨆ i : ↥I, ⨆ r : ↥F, ‖(L i.val r.val v) x‖ₑ) 2 volume = eLpNorm' (fun x : E n => ⨆ i : ↥I, ⨆ r : ↥F, ‖(L i.val r.val v) x‖ₑ) 2 volume from by rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable] <;> norm_num]
    exact (le_iSup (fun G : Finset R => eLpNorm
      (fun x : E n => ⨆ i : ↥I, ⨆ r : ↥G, ‖(L i.val r.val v) x‖ₑ) 2 volume) F).trans h
  have ht := hU.trans_lt (ENNReal.mul_lt_top (by simp) (by simp))
  refine ⟨R411.actualFamilyEnvelopeLp U ht, ?_, ?_⟩
  · rw [R411.actualFamilyEnvelopeLp_norm]
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (by simp)) hU
    simpa [ENNReal.toReal_mul] using hh
  · intro i hi r hr
    exact R411.actualFamilyEnvelopeLp_majorizes U ht (⟨i, hi⟩, ⟨r, hr⟩)

/-- Square-sum the outgoing edges at a fixed parent level. Including the
parent itself lets the same bound cover a tree consisting of just its root. -/
lemma level_envelope (τ : Tree d b B q J u) (hb : 2 ≤ b)
    (P : Fin u → Op n) (mask : Fin u → Set (E n)) (hp : ∀ A, isProjection (P A) (mask A))
    (L : Fin u → Fin q → R → Op n) (K : ℕ → ℝ≥0)
    (hk : ∀ A m, (τ.labels A).card ≤ m → ∀ v : Hilb n,
      familySize (τ.labels A) (L A) v ≤ (K m : ℝ≥0∞) * ‖v‖ₑ)
    (g : Fin u → Hilb n) (F : Finset R) (j : ℕ) :
    ∃ H : R411.ActualRealL2 n,
      (∀ᵐ x : E n ∂volume, 0 ≤ H x) ∧
      (∀ A, τ.depth A = j → ∀ C ∈ insert A (τ.kids A), ∀ i ∈ τ.labels C, ∀ r ∈ F,
        ∀ᵐ x : E n ∂volume, ‖(L C i r (g A - P C (g A))) x‖ ≤ H x) ∧
      ‖H‖ ^ 2 ≤ ((K ⌈2 * (q : ℝ) / ↑(b ^ j : ℕ)⌉₊ : ℝ) ^ 2) * ((B : ℝ) + 1) *
        ∑ A ∈ Finset.univ.filter (fun A => τ.depth A = j), ‖g A‖ ^ 2 := by
  let S := Finset.univ.filter (fun A => τ.depth A = j)
  let W (A : Fin u) := insert A (τ.kids A)
  let I := Σ A : ↥S, ↥(W A.val)
  let m := ⌈2 * (q : ℝ) / ↑(b ^ j : ℕ)⌉₊
  let v (z : I) := g z.1.val - P z.2.val (g z.1.val)
  have hcount (z : I) : (τ.labels z.2.val).card ≤ m := by
    have hs := (Finset.mem_filter.mp z.1.property).2
    have hsub : τ.labels z.2.val ⊆ τ.labels z.1.val := by
      rcases Finset.mem_insert.mp z.2.property with he | hmem
      · exact (congrArg τ.labels he).le
      · exact τ.nested _ _ hmem
    have hcap := τ.capacity z.1.val
    rw [hs] at hcap
    have ht : 0 < b ^ j := pow_pos (by omega) _
    have hr : ((τ.labels z.1.val).card : ℝ) ≤ 2 * (q : ℝ) / ↑(b ^ j : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hcap
    exact (Finset.card_le_card hsub).trans (Nat.cast_le.mp (hr.trans (Nat.le_ceil _)))
  have hex (z : I) := local_envelope (τ.labels z.2.val) F (L z.2.val) (v z) (K m)
    (hk z.2.val m (hcount z) (v z))
  choose U hnorm hdom using hex
  refine ⟨R411.levelRealSquareEnvelopeLp U, ?_, ?_, ?_⟩
  · filter_upwards [R411.levelRealSquareEnvelopeLp_ae U] with x hx
    rw [hx]
    exact R411.levelRealSquareEnvelope_nonneg U x
  · intro A hA C hC i hi r hr
    let z : I := ⟨⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩, ⟨C, hC⟩⟩
    filter_upwards [R411.levelRealSquareEnvelopeLp_ae U, hdom z i hi r hr] with x hx hd
    rw [hx]
    exact hd.trans ((le_abs_self _).trans (R411.levelRealSquareEnvelope_majorizes U z x))
  · rw [R411.levelRealSquareEnvelopeLp_norm_sq]
    change (∑ z : (Σ A : ↥S, ↥(W A.val)), ‖U z‖ ^ 2) ≤
      (K m : ℝ)^2 * ((B : ℝ) + 1) * ∑ A ∈ S, ‖g A‖ ^ 2
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort S (fun A => ‖g A‖ ^ 2), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    have hc : ((W A.val).card : ℝ) ≤ (B : ℝ) + 1 := by
      exact_mod_cast (Finset.card_insert_le A.val (τ.kids A.val)).trans
        (Nat.succ_le_succ (τ.branching A.val))
    calc
      _ ≤ ∑ _C : ↥(W A.val), ((K m : ℝ) * ‖g A.val‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro C _
        have hh := (hnorm ⟨A, C⟩).trans (mul_le_mul_of_nonneg_left
          (residual_le (hp C.val) (g A.val)) (K m).property)
        exact pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = ((W A.val).card : ℝ) * ((K m : ℝ) * ‖g A.val‖) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ((B : ℝ) + 1) * ((K m : ℝ) * ‖g A.val‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring

/-- Along a path the same label and parameter occur in each term. At a
leaf the remaining signal is discharged by the leaf operator. -/
lemma path_bound (τ : Tree d b B q J u)
    (T : Fin q → R → Op n) (P : Fin u → Op n) (mask : Fin u → Set (E n))
    (L : Fin u → Fin q → R → Op n)
    (hp : ∀ A, isProjection (P A) (mask A))
    (hleaf : ∀ A, τ.kids A = ∅ → mask A = ∅ ∧ ∀ i ∈ τ.labels A, ∀ r, L A i r = T i r)
    (hloc : ∀ A, ∀ i ∈ τ.labels A, ∀ r f, T i r (f - P A f) = L A i r (f - P A f))
    (g : Fin u → Hilb n) (hedge : ∀ A C, C ∈ τ.kids A → g C = P C (g A))
    (F : Finset R) (H : ℕ → R411.ActualRealL2 n)
    (hn : ∀ j, ∀ᵐ x : E n ∂volume, 0 ≤ H j x)
    (hdom : ∀ j A, τ.depth A = j → ∀ C ∈ insert A (τ.kids A), ∀ i ∈ τ.labels C, ∀ r ∈ F,
      ∀ᵐ x : E n ∂volume, ‖(L C i r (g A - P C (g A))) x‖ ≤ H j x)
    (i : Fin q) (r : R) (hr : r ∈ F) (A : Fin u) (hi : i ∈ τ.labels A) :
    ∀ᵐ x : E n ∂volume,
      ‖(T i r (g A)) x‖ ≤ ∑ j ∈ Finset.Ico (τ.depth A) (J + 1), H j x := by
  induction h : J - τ.depth A using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    have hj : τ.depth A < J + 1 := Nat.lt_succ_of_le (τ.levels A)
    by_cases hnil : τ.kids A = ∅
    · have hd := hdom _ A rfl A (Finset.mem_insert_self _ _) i hi r hr
      rw [leaf_zero (hp A) (hleaf A hnil).1, sub_zero, (hleaf A hnil).2 i hi r] at hd
      filter_upwards [hd, ae_all_iff.mpr hn] with x hx hn'
      rw [Finset.sum_eq_sum_Ico_succ_bot hj]
      exact hx.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn' j))
    obtain ⟨C, hc, hci⟩ := (τ.partition A (Finset.nonempty_iff_ne_empty.mpr hnil) i hi).exists
    have hnext := τ.nextLevel A C hc
    have hlt : J - τ.depth C < m := by have := τ.levels C; omega
    have htail := ih (J - τ.depth C) hlt C hci rfl
    rw [hnext] at htail
    let v := L C i r (g A - P C (g A))
    have he : T i r (g A) = v + T i r (g C) := by
      unfold v
      rw [← hloc C i hci r (g A), map_sub, hedge A C hc, sub_add_cancel]
    have hd := hdom _ A rfl C (Finset.mem_insert_of_mem hc) i hci r hr
    filter_upwards [hd, htail, Lp.coeFn_add v (T i r (g C))] with x hx hy hz
    rw [he, hz, Pi.add_apply, Finset.sum_eq_sum_Ico_succ_bot hj]
    exact (norm_add_le _ _).trans (add_le_add hx hy)

lemma numeric_bound (hd : 2 ≤ d) (hb : 2 ≤ b) (hq : 1 ≤ q) (D : ℝ) (hD : 0 < D)
    (j : ℕ) (K : ℕ → ℝ≥0) (B : ℕ) (X Y Z : ℝ) (hZ : 0 ≤ Z)
    (hx : X ^ 2 ≤ (K ⌈2 * (q : ℝ) / ↑(b ^ j : ℕ)⌉₊ : ℝ) ^ 2 * ((B : ℝ) + 1) * Y)
    (hy : Y ≤ (1 + overlapBound d q (b ^ j) D) * Z ^ 2) :
    X ≤ Real.sqrt ((B : ℝ) + 1) * Real.sqrt (1 + D) * levelCost d q (b ^ j) K * Z := by
  let t := b ^ j
  let w := overlapBound d q t D
  let k : ℝ := K ⌈2 * (q : ℝ) / (t : ℝ)⌉₊
  have hk : 0 ≤ k := (K _).property
  have ht : (1 : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ b) : 1 ≤ b ^ j)
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (2 + (q : ℝ)) := Real.log_nonneg (by linarith)
  have hw : 0 ≤ w := by unfold w overlapBound; positivity
  have hβ : beta d = R411.β d := by
    unfold beta alpha R411.β R411.α R411.α0
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hc : w ≤ D * ((t : ℝ) ^ R411.α d + (t : ℝ) ^ R411.β d * Real.log (2 + q : ℝ)) := by
    unfold w overlapBound
    rw [hβ]
    exact le_rfl
  have hs := R411.sqrt_one_add_crossing_le hD ht hq' hc hd
  change X ≤ Real.sqrt ((B : ℝ) + 1) * Real.sqrt (1 + D) *
    (((t : ℝ) ^ (alpha d / 2) + (t : ℝ) ^ (beta d / 2) * Real.sqrt (Real.log (2 + q : ℝ))) * k) * Z
  rw [hβ, show alpha d = R411.α d from rfl]
  calc
    X ≤ k * Real.sqrt ((B : ℝ) + 1) * Real.sqrt (1 + w) * Z := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (B : ℝ) + 1),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + w), mul_assoc (k ^ 2 * ((B : ℝ) + 1))]
      exact hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    _ ≤ k * Real.sqrt ((B : ℝ) + 1) *
        (Real.sqrt (1 + D) * ((t : ℝ) ^ (R411.α d / 2) +
          (t : ℝ) ^ (R411.β d / 2) * Real.sqrt (Real.log (2 + q : ℝ)))) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hZ
    _ = _ := by ring

end ProjectionTelescope

open ProjectionTelescope

theorem lemma_3_1 (d : ℕ) (hd : 2 ≤ d) (b B : ℕ) (hb : 2 ≤ b) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q J u : ℕ), 1 ≤ q → b ^ J ≤ q → q < b ^ (J + 1) →
    ∀ (τ : Tree d b B q J u) (R : Type*) (T : Fin q → R → Op (d + 1))
      (P : Fin u → Op (d + 1)) (mask : Fin u → Set (E (d + 1)))
      (L : Fin u → Fin q → R → Op (d + 1)) (K : ℕ → ℝ≥0),
    (∀ i r, isMultiplier (T i r)) →
    (∀ A, isProjection (P A) (mask A)) →
    (∀ A, τ.kids A = ∅ → mask A = ∅ ∧ ∀ i ∈ τ.labels A, ∀ r, L A i r = T i r) →
    (∀ A, ∀ i ∈ τ.labels A, ∀ r f,
      T i r (f - P A f) = L A i r (f - P A f)) →
    (∀ A m, (τ.labels A).card ≤ m → ∀ h : Hilb (d + 1),
      familySize (τ.labels A) (L A) h ≤ (K m : ℝ≥0∞) * ‖h‖ₑ) →
    (∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ᵐ ξ : E (d + 1) ∂volume, ξ ≠ 0 →
      (((Finset.univ.filter fun A => τ.depth A = j ∧ ξ ∈ mask A).card : ℕ) : ℝ)
        ≤ overlapBound d q (b ^ j) D) →
    ∀ f : Hilb (d + 1), familySize Finset.univ T f ≤
      ENNReal.ofReal (C * ∑ j ∈ Finset.range (J + 1), levelCost d q (b ^ j) K) * ‖f‖ₑ := by
  let C := Real.sqrt ((B : ℝ) + 1) * Real.sqrt (1 + D)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro q J u hq _ _ τ R T P mask L K _ hp hleaf hloc hk ho f
  obtain ⟨g, hg, hedge⟩ := inputs τ P f
  have hs := ProjectionTelescope.spectrum τ P mask hp f g hg hedge
  unfold familySize
  apply iSup_le
  intro F
  choose H hn hdom hsq using level_envelope τ hb P mask hp L K hk g F
  have hlevel (j : ℕ) (hj : j ∈ Finset.range (J+1)) :
      ‖H j‖ ≤ C * levelCost d q (b ^ j) K * ‖f‖ := by
    have hw : 0 ≤ overlapBound d q (b ^ j) D := by
      have hlog : 0 ≤ Real.log (2 + (q : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
      unfold overlapBound
      positivity
    have hy := level_energy τ mask f g hs j _ hw
      (fun hj' => ho j hj' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact numeric_bound hd hb hq D hD j K B _ _ _
      (norm_nonneg f) (hsq j) hy
  let A : R411.ActualRealL2 (d + 1) := ∑ j ∈ Finset.range (J + 1), H j
  have hA : ‖A‖ ≤ C * (∑ j ∈ Finset.range (J + 1), levelCost d q (b ^ j) K) * ‖f‖ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact (norm_sum_le _ H).trans (Finset.sum_le_sum hlevel)
  have hpoint (i : ↥(Finset.univ : Finset (Fin q))) (r : ↥F) :
      ∀ᵐ x : E (d + 1) ∂volume, ‖(T i.val r.val f) x‖ₑ ≤ ‖A x‖ₑ := by
    have h := path_bound τ T P mask L hp hleaf hloc g hedge F H hn hdom
      i.val r.val r.property τ.root (by rw [τ.allLabels]; exact i.property)
    rw [hg, (τ.levelZero τ.root).mpr rfl, ← Finset.range_eq_Ico] at h
    filter_upwards [h, R411.Lp_finset_sum_apply_ae (Finset.range (J + 1)) H] with x hx ha
    change A x = ∑ j ∈ Finset.range (J + 1), H j x at ha
    rw [← ha] at hx
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
  calc
    _ ≤ eLpNorm (fun x => A x) 2 volume := by
      apply eLpNorm_mono_eNorm_ae
      · exact (Measurable.iSup fun i : ↥(Finset.univ : Finset (Fin q)) =>
          Measurable.iSup fun r : ↥F =>
            (Lp.stronglyMeasurable (T i.val r.val f)).measurable.enorm).aestronglyMeasurable
      · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpoint i))] with x hx
        simp only [eNorm_eq_self]
        exact iSup_le fun i => iSup_le fun r => hx i r
    _ = ENNReal.ofReal ‖A‖ := by rw [← Lp.eNorm_def A, ofReal_norm]
    _ ≤ _ := by
      rw [← ofReal_norm f, mul_comm _ (ENNReal.ofReal ‖f‖),
        ← ENNReal.ofReal_mul (norm_nonneg f), mul_comm ‖f‖]
      exact ENNReal.ofReal_le_ofReal hA

end

end PalomarR411
