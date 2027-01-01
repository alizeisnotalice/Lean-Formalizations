module

public import Gap.Recovery.ActualFiniteOccupation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection
open scoped ENNReal ContDiff Interval

/-- Uniform error bound for left-endpoint rectangle sums on a mesh for
which each adjacent variation is at most `ε`. -/
theorem left_rectangle_quadrature {f : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hf : ContinuousOn f (Icc 0 ((m:ℝ)*δ)))
    (hε : ∀ (j : ℕ), j < m → ∀ t ∈ Icc ((j:ℝ)*δ) (((j+1:ℕ):ℝ)*δ),
      |f (((j:ℝ)*δ)) - f t| ≤ ε) :
    |(∑ j ∈ Finset.range m, δ * f ((j:ℝ)*δ)) - ∫ t in 0..((m:ℝ)*δ), f t| ≤
      ((m:ℝ)*δ)*ε := by
  let a := fun j : ℕ => (j:ℝ)*δ
  have ha : Monotone a := fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ.le
  have hI (j : ℕ) (hj : j < m) : IntervalIntegrable f volume (a j) (a (j+1)) := by
    have hmono := ha (Nat.le_succ j)
    apply (hf.mono ?_).intervalIntegrable
    rw [uIcc_of_le hmono]
    exact Icc_subset_Icc (by positivity) (ha (Nat.succ_le_of_lt hj))
  have hInt := intervalIntegral.sum_integral_adjacent_intervals hI
  have hLen (j : ℕ) : a (j+1) - a j = δ := by dsimp [a]; push_cast; ring
  have hZero : a 0 = 0 := by simp [a]
  rw [← hZero]
  change |(∑ j ∈ Finset.range m, δ * f (a j)) - ∫ t in a 0..a m, f t| ≤ a m*ε
  rw [← hInt, ← Finset.sum_sub_distrib, abs_le]
  have hBound (j : ℕ) (hj : j ∈ Finset.range m) :
      -(δ*ε) ≤ δ*f (a j) - (∫ t in a j..a (j+1), f t) ∧
        δ*f (a j) - (∫ t in a j..a (j+1), f t) ≤ δ*ε := by
    have hj' := Finset.mem_range.mp hj
    have hab := ha (Nat.le_succ j)
    have hlo := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := f (a j)-ε)) (hI j hj') (by
        intro t ht
        have h := (abs_le.mp (hε j hj' t ht)).2
        linarith)
    have hhi := intervalIntegral.integral_mono_on hab
      (hI j hj') (intervalIntegrable_const (c := f (a j)+ε)) (by
        intro t ht
        have h := (abs_le.mp (hε j hj' t ht)).1
        linarith)
    rw [intervalIntegral.integral_const,hLen,smul_eq_mul] at hlo hhi
    constructor <;> linarith
  have he : (∑ _ ∈ Finset.range m, δ*ε) = a m*ε := by
    simp [a,mul_assoc]
  constructor
  · rw [← he, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j hj => (hBound j hj).1
  · rw [← he]
    exact Finset.sum_le_sum fun j hj => (hBound j hj).2

variable {n : ℕ}

/-- A fixed smooth source has uniformly accurate quadrature over all start
points. Only the mesh cutoff depends on the fixed input. -/
theorem actual_round_heat_quadrature_uniform (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ {δ : ℝ}, 0 < δ → δ < γ → ∀ m : ℕ, (m:ℝ)*δ ≤ l →
      ∀ x : RoundSupport n,
        |(∑ j ∈ Finset.range m, δ * heatApply (Heat.kernel n) ((j:ℝ)*δ) f x.1) -
          Endpoint.roundHeatPrimitive n ((m:ℝ)*δ) f x.1| ≤ ((m:ℝ)*δ)*ε := by
  let S := Icc 0 l ×ˢ {y : Amb n | ‖y‖ = Real.sqrt (n:ℝ)}
  let H := Function.uncurry (fun t => heatApply (Heat.kernel n) t f)
  have hS : IsCompact S := isCompact_Icc.prod (by
    simpa [Metric.sphere] using isCompact_sphere (0 : Amb n) (Real.sqrt (n:ℝ)))
  have hc : ContinuousOn H S := (Heat.heat_continuous hn hf).mono (prod_mono_left Icc_subset_Ici_self)
  obtain ⟨γ,hγ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨γ,hγ,?_⟩
  intro δ hδ hd m hm x
  unfold Endpoint.roundHeatPrimitive
  apply left_rectangle_quadrature (f := fun t => heatApply (Heat.kernel n) t f x.1) hδ m
  · exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨⟨ht.1,ht.2.trans hm⟩,x.property⟩)
  · intro j hj t ht
    let a := (j:ℝ)*δ
    let b := (((j+1:ℕ):ℝ)*δ)
    have hjl : b ≤ l := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hj) hδ.le).trans hm
    have hja : 0 ≤ a := by positivity
    have ha : (a,x.1) ∈ S := ⟨⟨hja,ht.1.trans (ht.2.trans hjl)⟩,x.property⟩
    have ht' : (t,x.1) ∈ S := ⟨⟨hja.trans ht.1,ht.2.trans hjl⟩,x.property⟩
    have htDist : dist (a,x.1) (t,x.1) < γ := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.1)]
      apply lt_of_le_of_lt _ hd
      have he : b = a+δ := by dsimp [a,b]; push_cast; ring
      linarith only [ht.2,he]
    simpa only [H,Function.uncurry_apply_pair,Real.dist_eq] using (hU _ ha _ ht' htDist).le

end YauGap.Recovery
