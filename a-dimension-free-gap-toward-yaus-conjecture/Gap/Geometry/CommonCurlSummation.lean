module

public import Gap.Geometry.CommonCurlComponentTime
public import Gap.Recovery.ObservedVectorLp

/-! # Summation in the actual logarithmic-time square norm -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

set_option maxHeartbeats 1200000 in
theorem finite_root_budget {ι : Type*} (I : Finset ι) (ν : Measure ℝ)
    (J : ι → ℝ → ℝ) (a : ι → ℝ) (hn : ∀ i ∈ I, 0 ≤ a i)
    (hJ : ∀ i ∈ I, Integrable (J i) ν) (hP : ∀ i ∈ I, 0 ≤ᵐ[ν] J i) :
    let N t := ∑ i ∈ I,a i*Real.sqrt (J i t)
    MemLp N 2 ν ∧ (∫ t, N t^2 ∂ν) ≤ (∑ i ∈ I,a i*Real.sqrt (∫ t,J i t ∂ν))^2 := by
  classical
  intro N
  have hS (i : ι) (hi : i ∈ I) : MemLp (fun t => a i*Real.sqrt (J i t)) 2 ν := by
    have hg := Real.continuous_sqrt.comp_aestronglyMeasurable (hJ i hi).aestronglyMeasurable
    have hI := (memLp_two_iff_integrable_sq hg).mpr ((hJ i hi).congr
      ((hP i hi).mono fun _ h => (Real.sq_sqrt h).symm))
    exact hI.const_mul _
  let F (i : ι) : Lp ℝ 2 ν := if hi : i ∈ I then (hS i hi).toLp (fun t => a i*Real.sqrt (J i t)) else 0
  have hF (i : ι) (hi : i ∈ I) : F i =ᵐ[ν] fun t => a i*Real.sqrt (J i t) := by
    dsimp only [F]
    rw [dite_eq_left hi]
    exact (hS i hi).coeFn_toLp
  have hRep : (∑ i ∈ I,F i) =ᵐ[ν] N := (Lp.coeFn_fun_finsetSum I F).trans <| by
    have hAll := (Filter.eventually_all_finset I).mpr hF
    exact hAll.mono fun t ht => Finset.sum_congr rfl ht
  have hNorm (i : ι) (hi : i ∈ I) : ‖F i‖ = a i*Real.sqrt (∫ t,J i t ∂ν) := by
    have hA : 0 ≤ ∫ t,J i t ∂ν := integral_nonneg_of_ae (hP i hi)
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hn i hi) (Real.sqrt_nonneg _))).mp
    rw [hilbert_Lp_normSq,mul_pow,Real.sq_sqrt hA,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hF i hi,hP i hi] with t ht hJ
    rw [ht,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hJ]
  have hBound := norm_sum_le I F
  have hSum : (∑ i ∈ I,‖F i‖) = ∑ i ∈ I,a i*Real.sqrt (∫ t,J i t ∂ν) := Finset.sum_congr rfl hNorm
  refine ⟨(Lp.memLp (∑ i ∈ I,F i)).ae_eq hRep,?_⟩
  have hPow := pow_le_pow_left₀ (norm_nonneg _) (hBound.trans_eq hSum) 2
  rw [hilbert_Lp_normSq] at hPow
  refine (le_of_eq ?_).trans hPow
  apply integral_congr_ae
  exact hRep.mono fun t ht => by
    change N t^2 = ‖(∑ i ∈ I,F i : Lp ℝ 2 ν) t‖^2
    rw [ht,Real.norm_eq_abs,sq_abs]

end YauGap.Geometry
