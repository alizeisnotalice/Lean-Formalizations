module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

open Filter
open scoped ENNReal Topology

/-- The input limit is taken first, at a fixed value of the outer parameter. -/
noncomputable def iteratedUpper {Δ : Type*}
    (outer : Filter Δ) (f : Δ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun δ => limsup (f δ) atTop) outer

theorem iteratedUpper_mono {Δ : Type*} {outer : Filter Δ}
    {f g : Δ → ℕ → ℝ≥0∞} (h : ∀ᶠ δ in outer, ∀ᶠ n in atTop, f δ n ≤ g δ n) :
    iteratedUpper outer f ≤ iteratedUpper outer g :=
  limsup_le_limsup (h.mono fun _ => limsup_le_limsup)

theorem iteratedUpper_add_le {Δ : Type*} (outer : Filter Δ) (f g : Δ → ℕ → ℝ≥0∞) :
    iteratedUpper outer (fun δ n => f δ n + g δ n) ≤
      iteratedUpper outer f + iteratedUpper outer g :=
  (limsup_le_limsup (Eventually.of_forall fun δ => ENNReal.limsup_add_le (f δ) (g δ))).trans
    (ENNReal.limsup_add_le _ _)

/-- The finite dyadic telescoping in (P:28)–(P:30). The last bound may have a
frequency-dependent constant `B`. At each fixed frequency the remainder
disappears, so the conclusion only retains the uniform annular constant `A`. -/
theorem telescope_dyadic_iteratedUpper {Δ : Type*} (outer : Filter Δ)
    (p : ℕ → Δ → ℕ → ℝ) {A B q : ℝ≥0∞}
    (hq : q < 1) (hB : B ≠ ∞)
    (hAnnulus : ∀ j,
      iteratedUpper outer (fun δ n => ENNReal.ofReal |p j δ n - p (j + 1) δ n|) ≤ A * q ^ j)
    (hRemainder : ∀ j,
      iteratedUpper outer (fun δ n => ENNReal.ofReal |p j δ n|) ≤ B * q ^ j) :
    iteratedUpper outer (fun δ n => ENNReal.ofReal |p 0 δ n|) ≤ A * (1 - q)⁻¹ := by
  let U := fun j => iteratedUpper outer (fun δ n => ENNReal.ofReal |p j δ n|)
  have hstep (j : ℕ) : U j ≤ A * q ^ j + U (j + 1) := by
    have hpoint (δ : Δ) (n : ℕ) :
        ENNReal.ofReal |p j δ n| ≤
          ENNReal.ofReal |p j δ n - p (j + 1) δ n| +
            ENNReal.ofReal |p (j + 1) δ n| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sub_add_cancel] using
        abs_add_le (p j δ n - p (j + 1) δ n) (p (j + 1) δ n)
    refine (iteratedUpper_mono (Eventually.of_forall fun δ => Eventually.of_forall (hpoint δ))).trans ?_
    refine (iteratedUpper_add_le _ _ _).trans ?_
    exact add_le_add_left (hAnnulus j) _
  have hpartial (N : ℕ) : U 0 ≤ (∑ j ∈ Finset.range N, A * q ^ j) + U N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih.trans (add_le_add_right (hstep N) _)
  have hg (N : ℕ) : ∑ j ∈ Finset.range N, A * q ^ j ≤ A * (1 - q)⁻¹ := by
    rw [← Finset.mul_sum, ← ENNReal.tsum_geometric]
    gcongr
    exact sum_le_tsum (Finset.range N)
  have ht : Tendsto (fun N : ℕ => A * (1 - q)⁻¹ + B * q ^ N) atTop
      (𝓝 (A * (1 - q)⁻¹)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hB))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun N =>
    (hpartial N).trans (add_le_add (hg N) (hRemainder N))

/-- Remove an amplitude cutoff after the input and regularization limits. The
tail error may depend on the fixed frequency as long as it tends to zero. -/
theorem iteratedUpper_le_of_approximation {Δ : Type*} (outer : Filter Δ)
    (f : Δ → ℕ → ℝ≥0∞) (g err : ℕ → Δ → ℕ → ℝ≥0∞) (R : ℕ → ℝ≥0∞)
    {A B : ℝ≥0∞}
    (hpoint : ∀ L, ∀ᶠ δ in outer, ∀ᶠ n in atTop, f δ n ≤ g L δ n + err L δ n)
    (happrox : ∀ L, iteratedUpper outer (g L) ≤ A)
    (herror : ∀ L, iteratedUpper outer (err L) ≤ B + R L)
    (hR : Tendsto R atTop (𝓝 0)) :
    iteratedUpper outer f ≤ A + B := by
  have hb (L : ℕ) : iteratedUpper outer f ≤ A + B + R L :=
    ((iteratedUpper_mono (hpoint L)).trans (iteratedUpper_add_le _ _ _)).trans
      ((add_le_add (happrox L) (herror L)).trans_eq (add_assoc _ _ _).symm)
  have hlim : Tendsto (fun L => A + B + R L) atTop (𝓝 (A + B)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hb

/-- Choose the input late at each fixed approximation order and fixed time
horizon. The threshold preserves the saturation estimate and can be chosen
small relative to the horizon even when that horizon goes to zero. -/
theorem select_retained_amplitude_diagonal
    (ε T : ℕ → ℝ) (eventualEstimate : ℕ → ℕ → Prop)
    (hε : Tendsto ε atTop (𝓝 0)) (hT : ∀ J, 0 < T J)
    (hest : ∀ J, ∀ᶠ n in atTop, eventualEstimate J n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ α : ℕ → ℝ, ∀ J,
        0 < α J ∧ α J ≤ 1 ∧
        α J / T J ≤ 1 / (J + 1 : ℝ) ∧
        ε (σ J) / α J ≤ 1 / (J + 1 : ℝ) ∧ eventualEstimate J (σ J) := by
  let α (J : ℕ) : ℝ := min 1 (T J / (J + 1 : ℝ))
  have hαpos (J : ℕ) : 0 < α J := lt_min (by norm_num) (div_pos (hT J) (by positivity))
  have hlate (J : ℕ) :
      ∀ᶠ n in atTop, ε n ≤ α J / (J + 1 : ℝ) ∧ eventualEstimate J n :=
    ((hε.eventually_lt_const (div_pos (hαpos J) (by positivity))).mono fun _ e => e.le).and (hest J)
  choose N hN using fun J => eventually_atTop.1 (hlate J)
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun J last => max (last + 1) (N (J + 1)))
  have hσ (J : ℕ) : N J ≤ σ J := by
    cases J with
    | zero => exact le_rfl
    | succ J => exact le_max_right _ _
  have hstrict : StrictMono σ := strictMono_nat_of_lt_succ fun J =>
    (Nat.lt_succ_self (σ J)).trans_le (le_max_left _ _)
  refine ⟨σ, hstrict, α, fun J => ⟨hαpos J, min_le_left _ _, ?_, ?_, (hN J _ (hσ J)).2⟩⟩
  · apply (div_le_iff₀ (hT J)).2
    rw [one_div_mul_eq_div]
    exact min_le_right _ _
  · apply (div_le_iff₀ (hαpos J)).2
    rw [one_div_mul_eq_div]
    exact (hN J _ (hσ J)).1

/-- Final contradiction once charge recovery forces the same activated mass to
tend to zero. The positive mass may be available only after discarding a
finite initial segment. -/
theorem no_eventually_positive_mass_with_zero_limit (mass : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (hlower : ∀ᶠ n in atTop, c ≤ mass n)
    (hvanish : Tendsto mass atTop (𝓝 0)) : False := by
  exact (not_le_of_gt hc) (ge_of_tendsto hvanish hlower)

/-- The scope statement for the joint corrected-Hessian quantity in §10.1.
After dividing the corrected identity by the positive scale, it is the joint
tensor norm and normal-distribution defect that detect the half endpoint. -/
theorem joint_corrected_quantity_eq_zero_iff_half
    {normSq normalDefect scale covariance quotient : ℝ}
    (hNorm : 0 ≤ normSq) (hDefect : 0 ≤ normalDefect) (hScale : 0 < scale)
    (hCov : 0 < covariance)
    (hidentity : normSq + normalDefect = 2 * scale * ((quotient - 1 / 2) * covariance)) :
    (normSq = 0 ∧ normalDefect = 0) ↔ quotient = 1 / 2 := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have hprod : 2 * scale * ((quotient - 1 / 2) * covariance) = 0 := by
      simpa only [zero_add] using hidentity.symm
    have hzero : (quotient - 1 / 2) * covariance = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hCov.ne')
  · intro heq
    have hzero : normSq + normalDefect = 0 := by simp [hidentity, heq]
    exact ⟨by linarith, by linarith⟩

end YauGap.Endpoint
