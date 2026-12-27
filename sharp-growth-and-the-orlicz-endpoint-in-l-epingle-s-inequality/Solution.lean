module

public import Mathlib
public import R256.ActualR256NormStatements


/-! # Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality

Independent comparison statements for Hexagon 2612.07283v3. Both variation
functionals use the entire list of successive increments of each partition. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PalomarR256

/-- A rule assigning a size to a finite list of increment lengths. -/
abbrev Rule := (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞

/-- The homogeneous r-size of the successive increments. -/
def powerSize (r : ℝ) : Rule :=
  fun _ a => ENNReal.ofReal ((∑ j, (a j) ^ r) ^ (1 / r))

/-- The iterated logarithm L, with the harmless Lean value at zero. -/
def iterLog (u : ℝ) : ℝ :=
  Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u))

/-- The exact gauge Ψα from Theorem 1.2, including the critical α = 1. -/
def gauge (α u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, 2 * t * (iterLog t) ^ (-α)

/-- The Luxemburg size on one partition. Its infimum may be zero. -/
def orliczSize (α : ℝ) : Rule :=
  fun _ a => ⨅ b : ℝ, ⨅ (_ : 0 < b), ⨅ (_ : (∑ j, gauge α (a j / b)) ≤ 1),
    ENNReal.ofReal b

/-- Supremum over all finite strictly increasing partitions, with multiplicities. -/
def variation {I H Ω : Type*} [LinearOrder I] [NormedAddCommGroup H]
    (R : Rule) (M : I → Ω → H) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ t : Fin (m + 1) → I, ⨆ (_ : StrictMono t),
    R m (fun j => ‖M (t j.succ) ω - M (t j.castSucc) ω‖)

/-- The growth factor Aᵣ. -/
def growth (r : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 + 1 / (r - 2)))

/-- Exponent of the martingale weight characteristic. -/
def weightPower (p : ℝ) : ℝ := max 1 (1 / (p - 1))

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder I]

/-- The martingale Aₚ characteristic using nonnegative conditional expectations. -/
def characteristic (p : ℝ) (P : Measure Ω) (ℱ : Filtration I mΩ)
    (w : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ i, essSup (fun ω => condLExp (ℱ i) P w ω *
    (condLExp (ℱ i) P (fun x => (w x) ^ (-1 / (p - 1))) ω) ^ (p - 1)) P

/-- Weighted Lᵖ norm of a nonnegative extended function. -/
def strongNorm (p : ℝ) (P : Measure Ω) (w g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, (g ω) ^ p * w ω ∂P) ^ (1 / p)

/-- Unweighted weak (1,1) quasi-norm. -/
def weakNorm (P : Measure Ω) (g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t), ENNReal.ofReal t * P {ω | ENNReal.ofReal t < g ω}

/-- All weighted strong inequalities with a common coefficient, over all discrete horizons.
Complex Hilbert spaces are included by restriction of scalars to the reals. -/
def strongBound (R : Rule) (p C : ℝ) : Prop :=
  ∀ (S : Type) [m : MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : S → H), Integrable f P →
    ∀ w : S → ℝ≥0∞, AEMeasurable w P → (∀ᵐ x ∂P, 0 < w x ∧ w x < ⊤) →
      characteristic p P ℱ w < ⊤ →
      strongNorm p P w (variation R (fun i => condExp (ℱ i) P f)) ≤
        ENNReal.ofReal C * (characteristic p P ℱ w) ^ (weightPower p) *
          strongNorm p P w (fun x => ENNReal.ofReal ‖f x‖)

/-- The absolute weak estimate over the same Hilbert spaces and probability spaces. -/
def weakBound (R : Rule) (C : ℝ) : Prop :=
  ∀ (S : Type) [m : MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : S → H), Integrable f P →
      weakNorm P (variation R (fun i => condExp (ℱ i) P f)) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂P

/-- Unweighted comparison norm on the output. None means weak L¹, some p means strong Lᵖ. -/
def outputNorm (mode : Option ℝ) (P : Measure Ω) (g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  match mode with
  | none => weakNorm P g
  | some p => strongNorm p P (fun _ => 1) g

/-- A finite real Gaussian martingale whose output strictly exceeds a proposed estimate.
The input is its terminal value. All adjacent increments are independent. -/
def gaussianExample (R : Rule) (mode : Option ℝ) (C : ℝ) : Prop :=
  ∃ (S : Type) (m : MeasurableSpace S),
    letI : MeasurableSpace S := m
    ∃ (P : Measure S) (N : ℕ) (ℱ : Filtration (Fin (N + 1)) m)
      (M : Fin (N + 1) → S → ℝ),
      IsProbabilityMeasure P ∧ Martingale M ℱ P ∧ IsGaussianProcess M P ∧
      iIndepFun (fun j : Fin N => fun x => M j.succ x - M j.castSucc x) P ∧
      ENNReal.ofReal C * strongNorm (mode.getD 1) P (fun _ => 1)
        (fun x => ENNReal.ofReal ‖M (Fin.last N) x‖) < outputNorm mode P (variation R M)

/-- A matching Gaussian lower bound for all r in a right neighborhood of 2. -/
def lowerGrowth (mode : Option ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 2 < r → r < 2 + δ →
    gaussianExample (powerSize r) mode (c * growth r)

open R256 R256.Actual
open scoped Classical NNReal

set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H]

/-- On natural time, the homogeneous size gives the path variation of the source. -/
lemma power_eq (r : ℝ) (M : ℕ → Ω → H) (x : Ω) :
    variation (powerSize r) M x = variationR r (fun i => M i x) := by
  unfold variation variationR
  apply iSup_congr
  intro m
  apply iSup_congr
  intro t
  by_cases h : StrictMono t
  · simp [h, powerSize, rPartition, increment]
  · simp [h]

/-- The negative power in the gauge agrees with division on positive intervals. -/
lemma gauge_eq (α u : ℝ) (hu : 0 ≤ u) : gauge α u = orliczPsiAlpha α u := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hu]
  intro t ht
  have hL : 0 ≤ iterLog t := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [iterLog]
    · exact (orliczL_pos h).le
  change 2 * t * (iterLog t) ^ (-α) = 2 * t / (iterLog t) ^ α
  rw [Real.rpow_neg hL, div_eq_mul_inv]

/-- The admissible-scale infimum is equal to the pathwise Luxemburg functional. -/
lemma lux_eq (α : ℝ) (M : ℕ → Ω → H) (x : Ω) (m : ℕ) (t : Fin (m + 1) → ℕ) :
    orliczSize α m (fun j => ‖M (t j.succ) x - M (t j.castSucc) x‖) =
      luxPartition (orliczPsiAlpha α) (fun i => M i x) t := by
  have he (b : ℝ) (hb : 0 < b) :
      (∑ j : Fin m, gauge α (‖M (t j.succ) x - M (t j.castSucc) x‖ / b)) =
        modular (orliczPsiAlpha α) (fun i => M i x) t b := by
    unfold modular increment
    exact Finset.sum_congr rfl (fun _ _ => gauge_eq _ _ (div_nonneg (norm_nonneg _) hb.le))
  unfold orliczSize luxPartition
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨b, hb, h, rfl⟩
    exact iInf_le_of_le b (iInf_le_of_le hb (iInf_le _ ((he b hb).le.trans h)))
  · refine le_iInf fun b => le_iInf fun hb => le_iInf fun h => ?_
    exact sInf_le ⟨b, hb, (he b hb).ge.trans h, rfl⟩

/-- Equality for every exponent, retaining the full list of increments. -/
lemma orlicz_eq (α : ℝ) (M : ℕ → Ω → H) (x : Ω) :
    variation (orliczSize α) M x = variationLux (orliczPsiAlpha α) (fun i => M i x) := by
  unfold variation variationLux
  apply iSup_congr
  intro m
  apply iSup_congr
  intro t
  by_cases h : StrictMono t
  · simp [h, lux_eq α M x m t]
  · simp [h]

/-- The two presentations of the weak quasi-norm agree at every threshold. -/
lemma weak_eq (P : Measure Ω) (g : Ω → ℝ≥0∞) : weakNorm P g = positiveWeakOne P g := by
  unfold weakNorm positiveWeakOne
  apply iSup_congr
  intro t
  by_cases h : 0 < t <;> simp [h]

/-- Restricting the time set along a strict order embedding can only reduce variation. -/
lemma restrict_le {J : Type*} [LinearOrder J] (R : Rule) (M : I → Ω → H)
    (e : J → I) (he : StrictMono e) (x : Ω) :
    variation R (M ∘ e) x ≤ variation R M x := by
  refine iSup_le fun m => iSup_le fun t => iSup_le fun ht => ?_
  exact le_iSup_of_le m (le_iSup_of_le (e ∘ t) (le_iSup_of_le (he.comp ht) le_rfl))

/-- Variation on the ordered finite subset s. -/
def onTimes (R : Rule) (M : I → Ω → H) (s : Finset I) : Ω → ℝ≥0∞ :=
  variation R (fun i : s => M i.val)

/-- Increasing the finite set increases all the samplewise variations. -/
lemma times_mono (R : Rule) (M : I → Ω → H) : Monotone (onTimes R M) := by
  intro s t h x
  exact restrict_le R (fun j : t => M j.val)
    (fun i : s => (⟨i.val, h i.property⟩ : t)) (fun _ _ h' => h') x

/-- A strict superlevel set for variation is the directed union of its finite tests. -/
lemma superlevel_eq (R : Rule) (M : I → Ω → H) (a : ℝ≥0∞) :
    {x | a < variation R M x} = ⋃ s : Finset I, {x | a < onTimes R M s x} := by
  ext x
  constructor
  · intro h
    change a < variation R M x at h
    unfold variation at h
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp h
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp hm
    obtain ⟨ht', hv⟩ := lt_iSup_iff.mp ht
    let s := Finset.univ.image t
    let t' := fun i => (⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ : s)
    have hmono : StrictMono t' := fun _ _ hij => ht' hij
    exact Set.mem_iUnion.mpr ⟨s, hv.trans_le (le_iSup_of_le m
      (le_iSup_of_le t' (le_iSup_of_le hmono le_rfl)))⟩
  · intro h
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    exact lt_of_lt_of_le hs (restrict_le R M (fun i : s => i.val) (fun _ _ h' => h') x)

/-- A natural-time filtration containing every time of a nonempty finite subset in order. -/
lemma lift_times (ℱ : Filtration I mΩ) (s : Finset I) (hs : s.Nonempty) :
    ∃ (G : Filtration ℕ mΩ) (e : s → ℕ), StrictMono e ∧ (∀ i, G (e i) = ℱ i.val) ∧
      ∀ j, ∃ t : I, G j = ℱ t := by
  let a := s.orderIsoOfFin rfl
  let clip : ℕ → Fin s.card := fun j => ⟨min j (s.card - 1), by
    have := Finset.card_pos.mpr hs
    omega⟩
  have hc : Monotone clip := fun _ _ h => min_le_min h le_rfl
  let G : Filtration ℕ mΩ :=
    { seq := fun j => ℱ (a (clip j)).val
      mono' := fun _ _ h => ℱ.mono (a.monotone (hc h))
      le' := fun j => ℱ.le _ }
  refine ⟨G, fun i => (a.symm i).val, fun _ _ h => a.symm.strictMono h, ?_,
    fun j => ⟨(a (clip j)).val, rfl⟩⟩
  intro i
  have hid : clip (a.symm i).val = a.symm i := by
    apply Fin.ext
    exact min_eq_left (Nat.le_sub_one_of_lt (a.symm i).isLt)
  change ℱ (a (clip (a.symm i).val)).val = ℱ i.val
  rw [hid, a.apply_symm_apply]

/-- A uniform weak estimate on natural time extends to any countable total order. -/
lemma weak_extension [Countable I] [NormedSpace ℝ H] [CompleteSpace H]
    (P : Measure Ω) (ℱ : Filtration I mΩ) (R : Rule) (f : Ω → H) (B : ℝ≥0∞)
    (h : ∀ G : Filtration ℕ mΩ, weakNorm P (variation R (fun i => condExp (G i) P f)) ≤ B) :
    weakNorm P (variation R (fun i => condExp (ℱ i) P f)) ≤ B := by
  let M := fun i => condExp (ℱ i) P f
  refine iSup_le fun t => iSup_le fun ht => ?_
  let S := fun s : Finset I => {x | ENNReal.ofReal t < onTimes R M s x}
  have hmono : Monotone S := fun _ _ hs x hx => lt_of_lt_of_le hx (times_mono R M hs x)
  change ENNReal.ofReal t * P {x | ENNReal.ofReal t < variation R M x} ≤ B
  rw [superlevel_eq]
  change ENNReal.ofReal t * P (⋃ s, S s) ≤ B
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hem : S ∅ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      change ENNReal.ofReal t < onTimes R M (∅ : Finset I) x at hx
      unfold onTimes variation at hx
      obtain ⟨m, hm⟩ := lt_iSup_iff.mp hx
      obtain ⟨t', _⟩ := lt_iSup_iff.mp hm
      exact Finset.notMem_empty _ (t' 0).property
    rw [hem, measure_empty, mul_zero]
    exact zero_le
  · obtain ⟨G, e, he, heq, _⟩ := lift_times ℱ s hs
    let N := fun i => condExp (G i) P f
    have he' : (fun i : s => M i.val) = N ∘ e := by
      funext i
      simp only [Function.comp_apply, M, N, heq]
    have hsub : S s ⊆ {x | ENNReal.ofReal t < variation R N x} := by
      intro x hx
      change ENNReal.ofReal t < variation R (fun i : s => M i.val) x at hx
      rw [he'] at hx
      exact hx.trans_le (restrict_le R N e he x)
    refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
    have HH : ENNReal.ofReal t * P {x | ENNReal.ofReal t < variation R N x} ≤
        weakNorm P (variation R N) := by
      unfold weakNorm
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    exact HH.trans (h G)

/-- Weak part of Theorem 1.1 for a discrete sequence. -/
theorem growth_weak : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 < r → weakBound (powerSize r) (C * growth r) := by
  have hC : 0 < actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  have hG : 0 < allGrowthC := mul_pos endpointGrowthC_pos (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨actualCriticalWeakC * allGrowthC, mul_pos hC hG, ?_⟩
  intro r hr S m P _ ℱ E _ _ _ _ f hf
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply weak_extension P ℱ _ f
  intro G
  rw [weak_eq]
  rw [funext (power_eq r (fun i => condExp (G i) P f))]
  have hh := actual_r_weakNorm P G f hf hr
  rw [ENNReal.ofReal_mul (mul_pos (mul_pos hC hG) (growthA_pos hr)).le,
    ofReal_integral_eq_lintegral_ofReal hf.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)] at hh
  exact hh

/-- Weak part of Theorem 1.2 for a discrete sequence. -/
theorem endpoint_weak : ∃ C : ℝ, 0 < C ∧ weakBound (orliczSize 1) C := by
  refine ⟨actualCriticalWeakC, by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg], ?_⟩
  intro S m P _ ℱ E _ _ _ _ f hf
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply weak_extension P ℱ _ f
  intro G
  rw [weak_eq]
  rw [funext (orlicz_eq 1 (fun i => condExp (G i) P f)), psiAlpha_one_eq]
  have hh := actual_critical_weakNorm P G f hf
  have hc : 0 ≤ actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  rw [ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hf.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)] at hh
  exact hh

/-- The truncation construction agrees almost everywhere with conditional Lebesgue expectation. -/
lemma cond_eq (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P) :
    @positiveCondExp Ω mΩ P m w =ᵐ[P] condLExp m P w := by
  refine (@positiveCondExp_congr_ae Ω mΩ P m w _ hw.ae_eq_mk).trans ?_
  refine Filter.EventuallyEq.trans ?_ (condLExp_congr_ae (mΩ:=m) (mΩ₀:=mΩ) hw.ae_eq_mk.symm)
  exact ae_eq_condLExp (mΩ:=m) (mΩ₀:=mΩ) hm P _
    (@measurable_positiveCondExp Ω mΩ P m _)
    (positiveCondExp_setLIntegral (m0:=mΩ) P hm _ hw.measurable_mk)

/-- Identification of the Aₚ characteristic even for nonintegrable weights. -/
lemma characteristic_eq (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℕ mΩ)
    (p : ℝ) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P) :
    characteristic p P G w = actualAp p P G w := by
  unfold characteristic actualAp
  apply iSup_congr
  intro i
  apply essSup_congr_ae
  have hd : AEMeasurable (dualWeight p w) P := hw.pow_const _
  filter_upwards [cond_eq P (G.le i) hw, cond_eq P (G.le i) hd] with x h h'
  simp only [dualWeight, neg_div] at h' ⊢
  rw [h, h']
  rfl

/-- Strict positivity of the conditional means of positive, finite weights. -/
lemma mean_pos (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P)
    (hw' : ∀ᵐ x ∂P, 0 < w x ∧ w x ≠ ⊤) :
    ∀ᵐ x ∂P, 0 < @positiveCondExp Ω mΩ P m w x := by
  obtain ⟨v, hv, hv', he⟩ := @actual_weight_representative Ω mΩ P w hw hw'
  filter_upwards [actual_positiveCondExp_strict_pos (m0:=mΩ) P hm v hv hv',
    @positiveCondExp_congr_ae Ω mΩ P m _ _ he] with x hx hx'
  exact hx.trans_eq hx'

/-- The Aₚ factor cannot annihilate an infinite right hand side. -/
lemma ap_pos (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℕ mΩ)
    {p : ℝ} (hp : 1 < p) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P)
    (hw' : ∀ᵐ x ∂P, 0 < w x ∧ w x ≠ ⊤) :
    0 < actualAp p P G w := by
  let d := dualWeight p w
  have hd : AEMeasurable d P := hw.pow_const _
  have hd' : ∀ᵐ x ∂P, 0 < d x ∧ d x ≠ ⊤ :=
    hw'.mono fun _ h => ⟨ENNReal.rpow_pos h.1 h.2, ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2⟩
  let g := fun x => positiveCondExp P (G 0) w x * positiveCondExp P (G 0) d x ^ (p - 1)
  have h : ∀ᵐ x ∂P, 0 < essSup g P := by
    filter_upwards [mean_pos P (G.le 0) hw hw', mean_pos P (G.le 0) hd hd',
      ENNReal.ae_le_essSup (μ := P) g] with x hx hy hz
    exact (ENNReal.mul_pos_iff.mpr ⟨hx, ENNReal.rpow_pos_of_nonneg hy (sub_nonneg.mpr hp.le)⟩).trans_le hz
  obtain ⟨_, hpos⟩ := h.exists
  exact hpos.trans_le (le_iSup (fun i => essSup (fun x => positiveCondExp P (G i) w x *
    positiveCondExp P (G i) d x ^ (p - 1)) P) 0)

/-- The density form and the product form of a weighted norm coincide. -/
lemma strong_eq (P : Measure Ω) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P)
    (hw' : ∀ᵐ x ∂P, 0 < w x ∧ w x < ⊤) (g : Ω → ℝ≥0∞) (p : ℝ) :
    strongNorm p P w g = positiveStrongNorm p (P.withDensity w) g := by
  unfold strongNorm positiveStrongNorm
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ P hw (hw'.mono fun _ h => h.2)]
  simp only [Pi.mul_apply, mul_comm]

/-- The coefficient at unit characteristic, increased by one for strict positivity. -/
def strongCoefficient (p : ℝ) : ℝ := (actualCriticalStrongFactor p 1).toReal + 1

/-- The extended coefficient is finite, so its real representative bounds it from above. -/
lemma coefficient_bound {p : ℝ} (hp : 1 < p) :
    actualCriticalStrongFactor p 1 ≤ ENNReal.ofReal (strongCoefficient p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : 0 < p / (p-1) := div_pos hp0 (sub_pos.mpr hp)
  have hf : actualCriticalStrongFactor p 1 ≠ ⊤ := by
    unfold actualCriticalStrongFactor actualSparseFactor
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp').le ENNReal.ofReal_ne_top))
  exact (ENNReal.ofReal_toReal hf).ge.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- Natural-time weighted endpoint and growth inequalities, including infinite inputs. -/
theorem natural_weighted (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℕ mΩ)
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {p : ℝ} (hp : 1 < p) (f : Ω → H) (hf : Integrable f P)
    (w : Ω → ℝ≥0∞) (hw : AEMeasurable w P) (hw' : ∀ᵐ x ∂P, 0 < w x ∧ w x < ⊤)
    (hQ : characteristic p P G w < ⊤) :
    let M := fun i => condExp (G i) P f
    let B := ENNReal.ofReal (strongCoefficient p) * characteristic p P G w ^ weightPower p *
      strongNorm p P w (fun x => ENNReal.ofReal ‖f x‖)
    strongNorm p P w (variation (orliczSize 1) M) ≤ B ∧
      ∀ r : ℝ, 2 < r → strongNorm p P w (variation (powerSize r) M) ≤
        ENNReal.ofReal (allGrowthC * growth r) * B := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hp' : 0 < p := by linarith
  have hwp : ∀ᵐ x ∂P, 0 < w x ∧ w x ≠ ⊤ := hw'.mono fun _ h => ⟨h.1, h.2.ne⟩
  have hpos : 0 < strongCoefficient p :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hpow : 0 ≤ weightPower p := zero_le_one.trans (le_max_left _ _)
  have hCp := coefficient_bound hp
  dsimp only
  rw [characteristic_eq P G p hw] at hQ ⊢
  rw [strong_eq P hw hw', strong_eq P hw hw' (fun x => ENNReal.ofReal ‖f x‖),
    funext (orlicz_eq 1 (fun i => condExp (G i) P f)), psiAlpha_one_eq]
  have he : positiveStrongNorm p (P.withDensity w) (fun x => ENNReal.ofReal ‖f x‖) =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂P.withDensity w) ^ (1 / p) := by
    simp only [positiveStrongNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]
  rw [he]
  by_cases hi : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂P.withDensity w) = ⊤
  · have hB := ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hpos,
      ENNReal.rpow_pos_of_nonneg (ap_pos P G hp hw hwp) hpow⟩
    rw [hi, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp'), ENNReal.mul_top hB.ne']
    refine ⟨le_top, ?_⟩
    intro r hr
    have hG : 0 < allGrowthC := mul_pos endpointGrowthC_pos (zero_lt_one.trans_le (le_max_left _ _))
    have hrg : 0 < growth r := growthA_pos hr
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hG hrg)).ne']
    exact le_top
  · let Q := (actualAp p P G w).toReal
    have hq : ENNReal.ofReal Q = actualAp p P G w := ENNReal.ofReal_toReal hQ.ne
    have hγ : ENNReal.ofReal (Q ^ gammaP p) = actualAp p P G w ^ weightPower p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ Q from ENNReal.toReal_nonneg)
        (show 0 ≤ gammaP p from hpow), hq] <;> rfl
    constructor
    · have h := actual_weighted_critical_ae P G (Q := Q) hp ENNReal.toReal_nonneg w hw hwp hq.ge f hf hi
      rw [hγ] at h
      exact h.trans (mul_le_mul_left (mul_le_mul_left hCp _) _)
    · intro r hr
      rw [strong_eq P hw hw', funext (power_eq r (fun i => condExp (G i) P f))]
      have h := actual_weighted_r_ae P G (Q := Q) hr hp ENNReal.toReal_nonneg w hw hwp hq.ge f hf hi
      rw [hγ] at h
      exact h.trans (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hCp _) _) _)


/-- All ordered partitions are captured by the directed family of finite subsets. -/
lemma variation_iSup (R : Rule) (M : I → Ω → H) (x : Ω) :
    variation R M x = ⨆ s : Finset I, onTimes R M s x := by
  apply le_antisymm
  · by_contra! h
    have hx : x ∈ {y | (⨆ s : Finset I, onTimes R M s x) < variation R M y} := h
    rw [superlevel_eq] at hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact (not_lt_of_ge (le_iSup (fun u => onTimes R M u x) s)) hs
  · exact iSup_le fun s => restrict_le R M (fun i : s => i.val) (fun _ _ h => h) x

/-- The empty ordered subset has no nonempty lists of observation times. -/
lemma onTimes_empty (R : Rule) (M : I → Ω → H) (x : Ω) :
    onTimes R M ∅ x = 0 := by
  apply le_antisymm _ bot_le
  refine iSup_le fun m => iSup_le fun t => ?_
  exact False.elim (Finset.notMem_empty _ (t 0).property)

/-- Directed convergence applies to the weighted integrals and their positive roots. -/
lemma strong_iSup [Countable I] (R : Rule) (M : I → Ω → H)
    {p : ℝ} (hp : 0 < p) (P : Measure Ω) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P)
    (hm : ∀ s, Measurable (onTimes R M s)) :
    strongNorm p P w (variation R M) = ⨆ s, strongNorm p P w (onTimes R M s) := by
  let D := fun s : Finset I => fun x => onTimes R M s x ^ p * w x
  have hD : ∀ s, AEMeasurable (D s) P := fun s =>
    ((hm s).pow_const p).aemeasurable.mul hw
  have hmon : Monotone D := fun s t h x =>
    mul_le_mul_left (ENNReal.rpow_le_rpow (times_mono R M h x) hp.le) _
  have he (x : Ω) : variation R M x ^ p * w x = ⨆ s, D s x := by
    rw [variation_iSup, ENNReal.iSup_rpow_of_pos hp, ENNReal.iSup_mul]
  unfold strongNorm
  simp_rw [he]
  rw [lintegral_iSup_directed hD hmon.directed_le, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hp)]

/-- Measurability of one partition before taking a countable supremum. -/
def MeasurableParts (R : Rule) (S : Type*) [MeasurableSpace S]
    (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Prop :=
  ∀ (m : ℕ) (X : Fin (m+1) → S → E), (∀ i, Measurable (X i)) →
    Measurable (fun x => R m (fun j => ‖X j.succ x - X j.castSucc x‖))

/-- Finite power sums and their real powers are measurable. -/
lemma power_parts [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (r : ℝ) : MeasurableParts (powerSize r) Ω H := by
  intro m X hX
  unfold powerSize
  fun_prop

/-- The rational-scale description gives measurability of the critical Luxemburg size. -/
lemma endpoint_parts [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] :
    MeasurableParts (orliczSize 1) Ω H := by
  intro m X hX
  let clip (k : ℕ) : Fin (m+1) := ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let Y : ℕ → Ω → H := X ∘ clip
  let t : Fin (m+1) → ℕ := Fin.val
  have hY : ∀ i, Measurable (Y i) := fun i => hX _
  have he (i : Fin (m+1)) : Y (t i) = X i := by
    exact congrArg X (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))
  have h := measurable_luxPartition_PsiAlpha (show (0:ℝ) ≤ 1 by norm_num) Y t hY
  have heq : (fun x => orliczSize 1 m (fun j => ‖X j.succ x - X j.castSucc x‖)) =
      (fun x => luxPartition (orliczPsiAlpha 1) (fun k => Y k x) t) := by
    funext x
    rw [← lux_eq 1 Y x m t]
    simp_rw [he]
  rw [heq]
  exact h

/-- A finite restriction of the filtration has no larger martingale characteristic. -/
lemma characteristic_mono (p : ℝ) (P : Measure Ω) (w : Ω → ℝ≥0∞)
    (ℱ : Filtration I mΩ) (G : Filtration ℕ mΩ) (h : ∀ j, ∃ i, G j = ℱ i) :
    characteristic p P G w ≤ characteristic p P ℱ w := by
  unfold characteristic
  apply iSup_le
  intro j
  obtain ⟨i, hi⟩ := h j
  rw [hi]
  exact le_iSup (fun i : I => essSup (fun x =>
      condLExp (ℱ i) P w x * (condLExp (ℱ i) P (fun x => w x ^ (-1/(p-1))) x)^(p-1)) P) i

/-- Transfer a natural-time estimate with its own weight characteristic to any countable order. -/
lemma strong_extension [Countable I] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P : Measure Ω) (ℱ : Filtration I mΩ) (R : Rule) (f : Ω → H)
    (hparts : MeasurableParts R Ω H) {p : ℝ} (hp : 0 < p)
    (w : Ω → ℝ≥0∞) (hw : AEMeasurable w P) (hQ : characteristic p P ℱ w < ⊤)
    (C : ℝ) (h : ∀ G : Filtration ℕ mΩ, characteristic p P G w < ⊤ →
      strongNorm p P w (variation R (fun i => condExp (G i) P f)) ≤
        ENNReal.ofReal C * characteristic p P G w ^ weightPower p *
          strongNorm p P w (fun x => ENNReal.ofReal ‖f x‖)) :
    strongNorm p P w (variation R (fun i => condExp (ℱ i) P f)) ≤
      ENNReal.ofReal C * characteristic p P ℱ w ^ weightPower p *
        strongNorm p P w (fun x => ENNReal.ofReal ‖f x‖) := by
  let M := fun i => condExp (ℱ i) P f
  have hm (s : Finset I) : Measurable (onTimes R M s) := by
    unfold onTimes variation
    refine Measurable.iSup fun m => Measurable.iSup fun t => Measurable.iSup_Prop (StrictMono t) ?_
    exact hparts m (fun j => M (t j).val)
      (fun j => (stronglyMeasurable_condExp.mono (ℱ.le (t j).val)).measurable)
  rw [strong_iSup R M hp P hw hm]
  apply iSup_le
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [strongNorm, onTimes_empty, ENNReal.zero_rpow_of_pos hp,
      ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]
  obtain ⟨G, e, he, heq, hG⟩ := lift_times ℱ s hs
  let N := fun i => condExp (G i) P f
  have hsub (x : Ω) : onTimes R M s x ≤ variation R N x := by
    have eq : (fun i : s => M i.val) = N ∘ e := by
      funext i
      simp only [M, N, Function.comp_apply, heq]
    unfold onTimes
    rw [eq]
    exact restrict_le R N e he x
  have hc := characteristic_mono p P w ℱ G hG
  have hV : strongNorm p P w (onTimes R M s) ≤ strongNorm p P w (variation R N) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      mul_le_mul_left (ENNReal.rpow_le_rpow (hsub x) hp.le) _) (one_div_pos.mpr hp).le
  have hpow : 0 ≤ weightPower p := zero_le_one.trans (le_max_left _ _)
  exact hV.trans ((h G (hc.trans_lt hQ)).trans
    (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hc hpow) _) _))

/-- The critical weighted estimate for a discrete sequence. -/
lemma endpoint_strong (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ strongBound (orliczSize 1) p C := by
  refine ⟨strongCoefficient p, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one, ?_⟩
  intro S m P _ ℱ E _ _ _ _ f hf w hw hw' hQ
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact strong_extension P ℱ _ f endpoint_parts (zero_lt_one.trans hp) w hw hQ _
    (fun G hG => (natural_weighted P G hp f hf w hw hw' hG).1)

/-- The weighted power estimate, with a constant independent of the variation exponent. -/
lemma growth_strong (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 < r → strongBound (powerSize r) p (C * growth r) := by
  have hc : 0 < strongCoefficient p := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hg : 0 < allGrowthC := mul_pos endpointGrowthC_pos (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨allGrowthC * (strongCoefficient p), mul_pos hg hc, ?_⟩
  intro r hr S m P _ ℱ E _ _ _ _ f hf w hw hw' hQ
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  refine strong_extension P ℱ _ f (power_parts r) (zero_lt_one.trans hp) w hw hQ _ ?_
  intro G hG
  have h := (natural_weighted P G hp f hf w hw hw' hG).2 r hr
  have hrg : 0 < growth r := growthA_pos hr
  rw [mul_right_comm allGrowthC (strongCoefficient p) (growth r),
    ENNReal.ofReal_mul (mul_pos hg hrg).le]
  simpa only [mul_assoc] using h

/-- Deleting a final zero increment leaves the size unchanged. -/
def DropsZero (R : Rule) : Prop :=
  ∀ (m : ℕ) (a : Fin (m+1) → ℝ), a (Fin.last m) = 0 →
    R (m+1) a = R m (fun j => a j.castSucc)

/-- Positive powers ignore an appended zero. -/
lemma power_drops {r : ℝ} (hr : 0 < r) : DropsZero (powerSize r) := by
  intro m a ha
  unfold powerSize
  rw [Fin.sum_univ_castSucc, ha, Real.zero_rpow hr.ne', add_zero]

/-- Each modular is unchanged after deleting a final zero, at every scale. -/
lemma orlicz_drops (α : ℝ) : DropsZero (orliczSize α) := by
  intro m a ha
  have he (b : ℝ) : (∑ j, gauge α (a j / b)) =
      ∑ j : Fin m, gauge α (a j.castSucc / b) := by
    rw [Fin.sum_univ_castSucc, ha, zero_div, show gauge α 0 = 0 by simp [gauge], add_zero]
  unfold orliczSize
  simp_rw [he]

/-- Clamp an integer time to the last observation of a finite path. -/
def cap (N k : ℕ) : Fin (N+1) := ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Clipping a partition preserves strict order or repeats its final point. -/
lemma cap_or_repeat {N m : ℕ} (t : Fin (m+2) → ℕ) (ht : StrictMono t) :
    StrictMono (cap N ∘ t) ∨
      cap N (t (Fin.last m).succ) = cap N (t (Fin.last m).castSucc) := by
  by_cases h : t (Fin.last m).castSucc < N
  · left
    intro i j hij
    have hi : i ≤ (Fin.last m).castSucc := by
      change i.val ≤ m
      have hlt : i.val < j.val := hij
      omega
    have hiN := (ht.monotone hi).trans_lt h
    change min (t i) N < min (t j) N
    rw [min_eq_left hiN.le]
    exact lt_min (ht hij) hiN
  · right
    have h₁ : N ≤ t (Fin.last m).castSucc := le_of_not_gt h
    have h₂ : N ≤ t (Fin.last m).succ :=
      h₁.trans (ht.monotone (show (Fin.last m).castSucc ≤ (Fin.last m).succ from Nat.le_succ m))
    exact Fin.ext ((min_eq_right h₂).trans (min_eq_right h₁).symm)

/-- Once the martingale is frozen, every partition reduces to a finite-horizon partition. -/
lemma frozen_variation {N : ℕ} {R : Rule} (hd : DropsZero R)
    (M : Fin (N+1) → Ω → H) (x : Ω) :
    variation R (M ∘ cap N) x ≤ variation R M x := by
  refine iSup_le fun m => iSup_le fun t => iSup_le fun ht => ?_
  induction m with
  | zero =>
    have h : StrictMono (cap N ∘ t) := by
      intro i j hij
      omega
    exact le_iSup_of_le 0 (le_iSup_of_le (cap N ∘ t) (le_iSup_of_le h le_rfl))
  | succ m ih =>
    rcases cap_or_repeat (N := N) t ht with h | h
    · exact le_iSup_of_le (m+1) (le_iSup_of_le (cap N ∘ t) (le_iSup_of_le h le_rfl))
    · let a := fun j : Fin (m+1) =>
        ‖M (cap N (t j.succ)) x - M (cap N (t j.castSucc)) x‖
      have ha : a (Fin.last m) = 0 := by
        change ‖M (cap N (t (Fin.last m).succ)) x - M (cap N (t (Fin.last m).castSucc)) x‖ = 0
        rw [h,sub_self,norm_zero]
      change R (m+1) a ≤ _
      rw [hd m a ha]
      exact ih (fun i => t i.castSucc) (fun _ _ hij => ht hij)

/-- The natural finite filtration of the independent Gaussian coordinates. -/
def meshFiltration (N : ℕ) :
    Filtration (Fin (N+1)) (inferInstance : MeasurableSpace (GSpace N)) where
  seq i := gFiltration N i.val
  mono' _ _ h := (gFiltration N).mono h
  le' i := (gFiltration N).le i.val

/-- Genuine partial sums from zero up to the last Gaussian coordinate. -/
def mesh (N : ℕ) (i : Fin (N+1)) := gPartial N i.val

/-- The chosen partial-sum representatives are adapted, including at time zero. -/
lemma mesh_adapted (N : ℕ) : StronglyAdapted (meshFiltration N) (mesh N) := by
  intro t
  change StronglyMeasurable[gFiltration N t.val]
    (fun x : GSpace N => ∑ i : Fin N, if i.val < t.val then x i else 0)
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  by_cases hi : i.val < t.val
  · simp only [if_pos hi]
    apply (comap_measurable (fun x : GSpace N => x i)).stronglyMeasurable.mono
    change _ ≤ ⨆ j : Fin N, ⨆ (_ : j.val < t.val),
      MeasurableSpace.comap (fun x : GSpace N => x j) inferInstance
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  · simp only [if_neg hi]
    exact stronglyMeasurable_const

/-- The Gaussian path is a martingale under the finite coordinate filtration. -/
lemma mesh_martingale (N : ℕ) : Martingale (mesh N) (meshFiltration N) (gMeasure N 1) :=
  (martingale_condExp (gPartial N N) (meshFiltration N) (gMeasure N 1)).congr
    (mesh_adapted N) (fun i => g_partial_condExp N 1 i.val)

/-- Each adjacent finite difference is precisely the corresponding input coordinate. -/
lemma mesh_increment (N : ℕ) (j : Fin N) (x : GSpace N) :
    mesh N j.succ x - mesh N j.castSucc x = x j := by
  unfold mesh gPartial
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have he : i.val < j.succ.val ↔ i.val < j.castSucc.val := by
      change i.val < j.val + 1 ↔ i.val < j.val
      omega
    simp only [he, sub_self]
  · simp

/-- The finite increments are independent as a family. -/
lemma mesh_independent (N : ℕ) :
    iIndepFun (fun j : Fin N => fun x => mesh N j.succ x - mesh N j.castSucc x)
      (gMeasure N 1) := by
  simp_rw [mesh_increment]
  exact g_coordinates_independent N 1

/-- Every finite marginal is a linear image of the jointly Gaussian coordinate vector. -/
lemma mesh_gaussian (N : ℕ) : IsGaussianProcess (mesh N) (gMeasure N 1) := by
  have hc (i : Fin N) : HasGaussianLaw (fun x : GSpace N => x i) (gMeasure N 1) := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [g_coordinate_law]
    infer_instance
  have hj : HasGaussianLaw (fun x : GSpace N => fun i => x i) (gMeasure N 1) :=
    iIndepFun.hasGaussianLaw (X := fun (i : Fin N) (x : GSpace N) => x i)
      hc (g_coordinates_independent N 1)
  constructor
  intro s
  let L : GSpace N →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x t => mesh N t.val x
      map_add' := by
        intro x y
        funext t
        simp only [mesh, gPartial, Pi.add_apply, ← Finset.sum_filter, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext t
        simp only [mesh, gPartial, Pi.smul_apply, ← Finset.sum_filter, RingHom.id_apply,
          Finset.smul_sum] }
  exact hj.map L.toContinuousLinearMap

/-- A single null set suffices for all integer times, including times past the last coordinate. -/
lemma mesh_compare (N : ℕ) {R : Rule} (hd : DropsZero R) :
    variation R (fun i => condExp (gFiltration N i) (gMeasure N 1) (gPartial N N))
      ≤ᵐ[gMeasure N 1] variation R (mesh N) := by
  have he (i : ℕ) (x : GSpace N) : gPartial N i x = mesh N (cap N i) x := by
    unfold mesh cap gPartial
    exact Finset.sum_congr rfl fun j _ => by simp [lt_min_iff, j.isLt]
  have ha : ∀ᵐ x ∂gMeasure N 1, ∀ i,
      condExp (gFiltration N i) (gMeasure N 1) (gPartial N N) x = gPartial N i x :=
    ae_all_iff.mpr (g_partial_condExp N 1)
  filter_upwards [ha] with x hx
  have hv : variation R (fun i => condExp (gFiltration N i) (gMeasure N 1) (gPartial N N)) x =
      variation R (mesh N ∘ cap N) x := by
    unfold variation
    simp_rw [hx, he, Function.comp_apply]
  exact hv.le.trans (frozen_variation hd (mesh N) x)

/-- Both output quasi-norms are monotone under almost everywhere domination. -/
lemma output_mono (mode : Option ℝ) (hp : 0 < mode.getD 1) (P : Measure Ω)
    {g h : Ω → ℝ≥0∞} (hgh : g ≤ᵐ[P] h) :
    outputNorm mode P g ≤ outputNorm mode P h := by
  cases mode with
  | none =>
    change weakNorm P g ≤ weakNorm P h
    refine iSup_le fun t => iSup_le fun ht =>
      le_iSup_of_le t (le_iSup_of_le ht (mul_le_mul_right (measure_mono_ae ?_) _))
    filter_upwards [hgh] with x hx using fun h' => lt_of_lt_of_le h' hx
  | some p =>
    change 0 < p at hp
    change strongNorm p P (fun _ => 1) g ≤ strongNorm p P (fun _ => 1) h
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hp).le
    apply lintegral_mono_ae
    filter_upwards [hgh] with x hx using mul_le_mul_left (ENNReal.rpow_le_rpow hx hp.le) _

/-- The terminal strong norm equals the Lp norm of the full Gaussian sum. -/
lemma mesh_input (N : ℕ) {p : ℝ} (hp : 0 < p) :
    strongNorm p (gMeasure N 1) (fun _ => 1)
        (fun x => ENNReal.ofReal ‖mesh N (Fin.last N) x‖) =
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1) := by
  have hm : AEStronglyMeasurable (gPartial N N) (gMeasure N 1) :=
    ((mesh_martingale N).integrable (Fin.last N)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  simp only [strongNorm, mesh, Fin.val_last, mul_one, ofReal_norm]

/-- A strict norm comparison on the conditional Gaussian path yields the prescribed finite model. -/
lemma gaussian_transfer (N : ℕ) {R : Rule} (hd : DropsZero R) {mode : Option ℝ}
    (hp : 0 < mode.getD 1) {C : ℝ}
    (h : ENNReal.ofReal C *
        eLpNorm (gPartial N N) (ENNReal.ofReal (mode.getD 1)) (gMeasure N 1) <
      outputNorm mode (gMeasure N 1)
        (variation R (fun i => condExp (gFiltration N i) (gMeasure N 1) (gPartial N N)))) :
    gaussianExample R mode C := by
  refine ⟨GSpace N, inferInstance, gMeasure N 1, N, meshFiltration N, mesh N,
    inferInstance, mesh_martingale N, mesh_gaussian N, mesh_independent N, ?_⟩
  rw [mesh_input N hp]
  exact h.trans_le (output_mono mode hp _ (mesh_compare N hd))

/-- On an unweighted space the two strong norm formulas agree exactly. -/
lemma output_strong (p : ℝ) (P : Measure Ω) (g : Ω → ℝ≥0∞) :
    outputNorm (some p) P g = positiveStrongNorm p P g := by
  simp only [outputNorm, strongNorm, mul_one, positiveStrongNorm]

/-- The weak comparison uses precisely the real strictly positive thresholds. -/
lemma output_weak (P : Measure Ω) (g : Ω → ℝ≥0∞) :
    outputNorm none P g = positiveWeakOne P g := weak_eq P g

/-- A nonempty Gaussian mesh has a positive finite terminal norm at every finite positive exponent. -/
lemma mesh_norm_bounds {N : ℕ} (hN : 0 < N) {p : ℝ≥0∞} (hp : p ≠ 0) (hf : p ≠ ⊤) :
    0 < eLpNorm (gPartial N N) p (gMeasure N 1) ∧
      eLpNorm (gPartial N N) p (gMeasure N 1) ≠ ⊤ := by
  rw [gaussian_terminal_eLpNorm]
  have hpos : 0 < eLpNorm id p (gaussianReal 0 1) := by
    letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    apply pos_iff_ne_zero.mpr
    intro hz
    have he : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := (eLpNorm_eq_zero_iff hp).mp hz
    obtain ⟨x, hx, heq⟩ := (hne.and he).exists
    exact hx heq
  exact ⟨ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast hN : 0 < (N : ℝ))), hpos⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_id_gaussianReal' (μ := 0) (v := 1) p hf).eLpNorm_ne_top⟩

/-- Halving the lower coefficient gives strict comparison when the input norm is finite and positive. -/
lemma strict_coefficient {c r : ℝ} (hc : 0 < c) (hr : 2 < r)
    {A B : ℝ≥0∞} (hA : 0 < A) (hfin : A ≠ ⊤)
    (h : ENNReal.ofReal (c * growthA r) * A ≤ B) :
    ENNReal.ofReal (c / 2 * growth r) * A < B := by
  have hG := growthA_pos hr
  refine lt_of_lt_of_le (ENNReal.mul_lt_mul_left hA.ne' hfin ?_) h
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hG)).mpr
  change c / 2 * growthA r < _
  exact mul_lt_mul_of_pos_right (by linarith) hG

/-- Convert the explicit reciprocal cut-off to a right neighborhood of two. -/
lemma near_two {r : ℝ} (hr : 2 < r) (h : r < 2 + 1 / (Real.exp 16 + 201)) :
    Real.exp 16 + 201 ≤ 1 / (r - 2) := by
  have hd : 0 < Real.exp 16 + 201 := by positivity
  have hl : r - 2 ≤ 1 / (Real.exp 16 + 201) := by linarith
  rw [le_div_iff₀ (sub_pos.mpr hr), mul_comm]
  exact (le_div_iff₀ hd).mp hl

/-- Both lower estimates use genuine finite Gaussian partial sums with independent increments. -/
lemma growth_lower_pair (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 2 < r)
    (h : r < 2 + 1 / (Real.exp 16 + 201)) :
    gaussianExample (powerSize r) (some p) (gaussianGrowthLowerC p / 2 * growth r) ∧
      gaussianExample (powerSize r) none (gaussianGrowthLowerC 1 / 2 * growth r) := by
  let N : ℕ := 2 ^ Nat.floor (1 / (r - 2))
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨hp0, hpf⟩ := mesh_norm_bounds hN (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
    ENNReal.ofReal_ne_top
  obtain ⟨h10, h1f⟩ := mesh_norm_bounds hN one_ne_zero ENNReal.one_ne_top
  obtain ⟨hS, hW⟩ := actual_gaussian_growth_norm_lower r p hr hp.le (near_two hr h)
  have hd := power_drops (show 0 < r by linarith)
  constructor
  · apply gaussian_transfer N hd (mode := some p) (zero_lt_one.trans hp)
    rw [output_strong, funext (power_eq r (fun i =>
      condExp (gFiltration N i) (gMeasure N 1) (gPartial N N)))]
    exact strict_coefficient (gaussianGrowthLowerC_pos p) hr hp0 hpf hS
  · apply gaussian_transfer N hd (mode := none) zero_lt_one
    change ENNReal.ofReal _ * eLpNorm _ (ENNReal.ofReal 1) _ < _
    rw [ENNReal.ofReal_one, output_weak, funext (power_eq r (fun i =>
      condExp (gFiltration N i) (gMeasure N 1) (gPartial N N)))]
    exact strict_coefficient (gaussianGrowthLowerC_pos 1) hr h10 h1f hW

/-- Failure of the subcritical gauge in strong and weak norms on the same finite mesh. -/
lemma orlicz_lower_pair (α : ℝ) (hα : 0 ≤ α) (ha : α < 1) (p : ℝ) (hp : 1 < p) (C : ℝ) :
    gaussianExample (orliczSize α) (some p) C ∧ gaussianExample (orliczSize α) none C := by
  obtain ⟨N, _, hS, hW⟩ := actual_gaussian_orlicz_norm_failure α hα ha p hp.le
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have he := funext (orlicz_eq α (fun i =>
    condExp (gFiltration N i) (gMeasure N 1) (gPartial N N)))
  constructor
  · apply gaussian_transfer N (orlicz_drops α) (mode := some p) (zero_lt_one.trans hp)
    rw [output_strong, he]
    exact hS
  · apply gaussian_transfer N (orlicz_drops α) (mode := none) zero_lt_one
    change ENNReal.ofReal _ * eLpNorm _ (ENNReal.ofReal 1) _ < _
    rw [ENNReal.ofReal_one, output_weak, he]
    exact hW

/-- Theorem 1.1. Weighted strong and unweighted weak variation bounds with sharp growth. -/
theorem theorem_1_1 :
    (∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 2 < r → strongBound (powerSize r) p (C * growth r)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 < r → weakBound (powerSize r) (C * growth r)) ∧
    (∀ p : ℝ, 1 < p → lowerGrowth (some p)) ∧ lowerGrowth none := by
  refine ⟨growth_strong, growth_weak, ?_, ?_⟩
  · intro p hp
    exact ⟨gaussianGrowthLowerC p / 2, 1 / (Real.exp 16 + 201),
      half_pos (gaussianGrowthLowerC_pos p), by positivity,
      fun r hr h => (growth_lower_pair p hp r hr h).1⟩
  · exact ⟨gaussianGrowthLowerC 1 / 2, 1 / (Real.exp 16 + 201),
      half_pos (gaussianGrowthLowerC_pos 1), by positivity,
      fun r hr h => (growth_lower_pair 2 (by norm_num) r hr h).2⟩

/-- Theorem 1.2. The critical Orlicz estimates and failure at every lower exponent. -/
theorem theorem_1_2 :
    (∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ strongBound (orliczSize 1) p C) ∧
    (∃ C : ℝ, 0 < C ∧ weakBound (orliczSize 1) C) ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 →
      (∀ p : ℝ, 1 < p → ∀ C : ℝ, 0 < C → gaussianExample (orliczSize α) (some p) C) ∧
      (∀ C : ℝ, 0 < C → gaussianExample (orliczSize α) none C)) := by
  refine ⟨endpoint_strong, endpoint_weak, ?_⟩
  intro α hα ha
  exact ⟨fun p hp C _ => (orlicz_lower_pair α hα ha p hp C).1,
    fun C _ => (orlicz_lower_pair α hα ha 2 (by norm_num) C).2⟩

end PalomarR256
