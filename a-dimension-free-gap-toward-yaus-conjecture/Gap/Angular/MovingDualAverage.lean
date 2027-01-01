module

public import Gap.Angular.MovingDualParetoSum
public import Gap.Angular.LocalObstacleSourcePair

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- The global averaging step of (W16) on an arbitrary finite family of
bands. The logarithmic-time Cauchy bound is taken separately for every
band, and the exact Pareto average is bounded independently of the family. -/
theorem moving_dual_mellin_average {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
      (I : Finset ℤ) (p : X → ℝ) (q : ℤ → X → ℝ) (K : ℝ), 0 ≤ K →
      MemLp p 2 ν → (∀ j ∈ I, MemLp (q j) 2 ν) →
      (∀ j ∈ I, (∫ x,(q j x)^2 ∂ν) ≤ K) →
      ∀ f : ℤ → ℝ → X → ℝ, (∀ j ∈ I, Measurable (Function.uncurry (f j))) →
      (∀ j ∈ I, ∀ z > 1, ∀ᵐ x ∂ν,
        |f j z x| ≤ (1+z)*Real.sqrt (1+(2:ℝ)^j)*
          Real.exp (-a*(max 0 (|(j:ℝ)| * Real.log 2-B-144*Real.log (1+z)))^2)* (|p x| * |q j x|)) →
      let g (z : ℝ) := (96/z^97)*(∫ x,∑ j ∈ I,|f j z x| ∂ν)
      (∀ z > 1, Integrable (fun x ↦ ∑ j ∈ I,|f j z x|) ν) ∧
      IntegrableOn g (Ioi 1) ∧ (∫ z in Ioi 1,g z) ≤ C*Real.sqrt (∫ x,(p x)^2 ∂ν)*Real.sqrt K := by
  obtain ⟨C,hC,hPareto⟩ := moving_dual_pareto_sum ha hB
  refine ⟨C,hC,?_⟩
  intro X _ ν _ I p q K hK hp hq hqBudget f hf hBound
  let w (z : ℝ) (j : ℤ) := Real.sqrt (1+(2:ℝ)^j)*
    Real.exp (-a*(max 0 (|(j:ℝ)| * Real.log 2-B-144*Real.log (1+z)))^2)
  let N := Real.sqrt (∫ x,(p x)^2 ∂ν)*Real.sqrt K
  let g (z : ℝ) := (96/z^97)*(∫ x,∑ j ∈ I,|f j z x| ∂ν)
  let B₀ (z : ℝ) := (96/z^97)*(1+z)*(∑ j ∈ I,w z j)
  have hN : 0 ≤ N := by unfold N; positivity
  have hA (j : ℤ) (hj : j ∈ I) : Integrable (fun x ↦ |p x| * |q j x|) ν :=
    hp.abs.integrable_mul (hq j hj).abs
  have hQ (j : ℤ) (hj : j ∈ I) : (∫ x,|p x| * |q j x| ∂ν) ≤ N :=
    (integral_abs_mul_le_sqrt_mul_sqrt hp (hq j hj)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hqBudget j hj)) (Real.sqrt_nonneg _))
  have hgm : Measurable g := by
    have hm : Measurable (fun z : ℝ × X ↦ ∑ j ∈ I,|f j z.1 z.2|) :=
      Finset.measurable_sum _ fun j hj ↦ continuous_abs.measurable.comp (hf j hj)
    exact (measurable_const.div (measurable_id.pow_const (97:ℕ))).mul hm.stronglyMeasurable.integral_prod_right'.measurable
  have hI (z : ℝ) (hz : 1 < z) (j : ℤ) (hj : j ∈ I) : Integrable (fun x ↦ |f j z x|) ν := by
    refine ((hA j hj).const_mul ((1+z)*w z j)).mono' ?_ ?_
    · exact (continuous_abs.measurable.comp ((hf j hj).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards [hBound j hj z hz] with x hx
      change ‖|f j z x|‖ ≤ _
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hx.trans_eq (by unfold w; ring)
  have hUp (z : ℝ) (hz : 1 < z) : g z ≤ B₀ z*N := by
    have hz' := zero_lt_one.trans hz
    have hC' (j : ℤ) : 0 ≤ (1+z)*w z j := by unfold w; positivity
    have hJ (j : ℤ) (hj : j ∈ I) : (∫ x,|f j z x| ∂ν) ≤ (1+z)*w z j*N := by
      calc
        _ ≤ ∫ x,((1+z)*w z j)*(|p x| * |q j x|) ∂ν := integral_mono_ae (hI z hz j hj)
          ((hA j hj).const_mul _) ((hBound j hj z hz).mono fun _ hx ↦ hx.trans_eq (by unfold w; ring))
        _ = ((1+z)*w z j)*(∫ x,|p x| * |q j x| ∂ν) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hQ j hj) (hC' j)
    unfold g B₀
    rw [integral_finsetSum _ (hI z hz)]
    have hSum := Finset.sum_le_sum hJ
    refine (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 96/z^97)).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    ring
  have h₀ (z : ℝ) (hz : 1 < z) : 0 ≤ g z := by
    unfold g
    exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (zero_lt_one.trans hz).le _))
      (integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hBInt : IntegrableOn B₀ (Ioi 1) := (hPareto I).1
  have hGInt : IntegrableOn g (Ioi 1) := (hBInt.mul_const N).mono' hgm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (h₀ z hz)]
    exact hUp z hz)
  refine ⟨fun z hz ↦ integrable_finsetSum _ (hI z hz),hGInt,?_⟩
  have hDom := integral_mono_ae hGInt (hBInt.mul_const N)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hUp)
  rw [integral_mul_const] at hDom
  exact hDom.trans ((mul_le_mul_of_nonneg_right (hPareto I).2 hN).trans_eq (by unfold N; ring))

end YauGap.Geometry
