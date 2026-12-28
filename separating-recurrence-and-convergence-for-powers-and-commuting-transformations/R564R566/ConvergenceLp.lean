module
public import R564R566.ConvergencePathIntegral
public import R564R566.ConvergenceSelection
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace PTZ.R564R566

universe convU
variable {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (V:ProbabilityAction ℤ Ω μ) {k:ℕ} (f:Fin k → Ω → ComplexDisk) (hf:∀j,Measurable (f j))
variable (a:Fin k → ℤ)

def boundedPowerVector (n:ℤ) : ParameterL2 μ :=
  productStepLp μ V.shift f V.preserving hf a n

theorem shiftedProduct_powerPoint (n:ℤ) (x:Ω) :
    shiftedProduct V.shift f a n x=powerPoint V a (fun i x=>(f i x:ℂ)) n x := by
  unfold shiftedProduct powerPoint
  simp [zsmul_eq_mul,mul_comm]

theorem boundedPowerVector_coe (n:ℤ) :
    boundedPowerVector μ V f hf a n=ᵐ[μ] powerPoint V a (fun i x=>(f i x:ℂ)) n := by
  have h:=productStepLp_coe μ V.shift f V.preserving hf a n
  filter_upwards [h] with x hx
  exact hx.trans (shiftedProduct_powerPoint μ V f a n x)

theorem boundedPowerVector_norm (n:ℤ) : ‖boundedPowerVector μ V f hf a n‖ ≤ 1 :=
  productStepLp_norm μ V.shift f V.preserving hf a n

def weightedPowerVector {I:Type*} [Fintype I] (w:I → ℝ) (time:I → ℤ) : ParameterL2 μ :=
  ∑i,w i • boundedPowerVector μ V f hf a (time i)

theorem weightedPowerVector_coe {I:Type*} [Fintype I] (w:I → ℝ) (time:I → ℤ) :
    weightedPowerVector μ V f hf a w time =ᵐ[μ] weightedPowerAverage w time V a (fun j x=>(f j x:ℂ)) := by
  unfold weightedPowerVector weightedPowerAverage
  have h₁ := Lp.coeFn_finsetSum (f:=fun i=>w i • boundedPowerVector μ V f hf a (time i)) univ
  have h₂ := ae_all_iff.mpr (fun i:I=>Lp.coeFn_smul (w i) (boundedPowerVector μ V f hf a (time i)))
  have h₃ := ae_all_iff.mpr (fun i:I=>boundedPowerVector_coe μ V f hf a (time i))
  filter_upwards [h₁,h₂,h₃] with x hx h2 h3
  rw [hx,Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  rw [h2 i]
  change w i • boundedPowerVector μ V f hf a (time i) x=_
  rw [h3 i]
  rfl

theorem weightedPowerVector_norm {I:Type*} [Fintype I] (w:I → ℝ) (time:I → ℤ)
    (hw:∀i,0 ≤ w i) (hMass:∑i,w i=1) :
    ‖weightedPowerVector μ V f hf a w time‖ ≤ 1 := by
  unfold weightedPowerVector
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (hw _)]
  exact (sum_le_sum (fun i _=>mul_le_of_le_one_right (hw i) (boundedPowerVector_norm μ V f hf a (time i)))).trans_eq hMass

theorem weightedPowerVector_norm_diff {I:Type*} [Fintype I] (w v:I → ℝ) (time:I → ℤ) :
    ‖weightedPowerVector μ V f hf a w time-weightedPowerVector μ V f hf a v time‖ =
      lpNorm (fun x=>weightedPowerAverage w time V a (fun j x=>(f j x:ℂ)) x-
        weightedPowerAverage v time V a (fun j x=>(f j x:ℂ)) x) 2 μ := by
  let U:=weightedPowerVector μ V f hf a w time
  let W:=weightedPowerVector μ V f hf a v time
  have h : ‖U-W‖=Real.sqrt (∫x,‖(U-W) x‖^2 ∂μ) := by
    rw [←parameterL2_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hE : (∫x,‖(U-W) x‖^2 ∂μ)=
      ∫x,‖weightedPowerAverage w time V a (fun j x=>(f j x:ℂ)) x-
        weightedPowerAverage v time V a (fun j x=>(f j x:ℂ)) x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub U W,weightedPowerVector_coe μ V f hf a w time,
      weightedPowerVector_coe μ V f hf a v time] with x hx hU hW
    rw [hx]
    change ‖weightedPowerVector μ V f hf a w time x-weightedPowerVector μ V f hf a v time x‖^2=_
    rw [hU,hW]
  have hF : ∀ i,Measurable (fun x=>(f i x:ℂ)) := fun i=>measurable_subtypeVal.comp (hf i)
  have hm := (weightedPower_measurable w time V a _ hF).sub (weightedPower_measurable v time V a _ hF)
  change ‖U-W‖=lpNorm (weightedPowerAverage w time V a (fun j x=>(f j x:ℂ))-weightedPowerAverage v time V a (fun j x=>(f j x:ℂ))) 2 μ
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [←one_div (2:ℝ),←Real.sqrt_eq_rpow]
  exact h.trans (congrArg Real.sqrt hE)

def stageAverageAt (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) (u:ℝ) : ParameterL2 μ :=
  weightedPowerVector μ V f hf a (jointOffsetWeight.{convU} i condition u) (sampledTime P i t)

def stageAverage (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) : ParameterL2 μ :=
  weightedPowerVector μ V f hf a (mixedOffsetWeight.{convU} i condition) (sampledTime P i t)

theorem stageAverageAt_norm (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) (u:ℝ) :
    ‖stageAverageAt μ V f hf a P i t condition u‖ ≤ 1 :=
  weightedPowerVector_norm μ V f hf a _ _ (jointOffsetWeight_nonneg i condition u) (jointOffsetWeight_sum i condition u)

theorem stageAverageAt_measurable (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) :
    StronglyMeasurable (stageAverageAt μ V f hf a P i t condition) := by
  unfold stageAverageAt weightedPowerVector
  have h := Finset.stronglyMeasurable_sum (univ:Finset (OffsetSample.{convU} i×RecentBlank.{convU} i))
    (fun x _=>(jointOffsetWeight_measurable.{convU} i condition x).stronglyMeasurable.smul
      (stronglyMeasurable_const (b:=boundedPowerVector μ V f hf a (sampledTime.{convU} P i t x))))
  have he : (fun u=>∑x:OffsetSample.{convU} i×RecentBlank.{convU} i,jointOffsetWeight i condition u x • boundedPowerVector μ V f hf a (sampledTime P i t x))=
      ∑x:OffsetSample.{convU} i×RecentBlank.{convU} i,(fun u=>jointOffsetWeight i condition u x) • (fun _=>boundedPowerVector μ V f hf a (sampledTime P i t x)) := by
    funext u
    simp only [Finset.sum_apply]
    apply sum_congr rfl
    intro x hx
    rfl
  rw [he]
  exact h

theorem stageAverage_eq_integral (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) :
    stageAverage μ V f hf a P i t condition=∫u,stageAverageAt μ V f hf a P i t condition u ∂parameterMeasure := by
  unfold stageAverage stageAverageAt weightedPowerVector mixedOffsetWeight
  rw [integral_finsetSum _ (fun x _=>(jointOffsetWeight_integrable i condition x).smul_const _)]
  apply sum_congr rfl
  intro x hx
  rw [integral_smul_const]

theorem unconditioned_stage_uniform (P:ℕ → ℕ) :
    UniformTailCauchy (fun N=>Icc (1:ℤ) (convergenceM.{convU} (N+1):ℤ))
      (fun i t=>stageAverage μ V f hf a P i t false) := by
  have hMain := parameterized_convolution_path_actual μ V.shift f V.preserving hf directionPathMeasure
    (pathParameterLaw.{convU} P) (terminalSet.{convU} P) (pathParameterLaw_terminal.{convU} P)
    (pathRho_measurable.{convU} P) (pathGamma_measurable.{convU} P) a V.shift_add 0
  have hLiteral (i:ℕ) (t:ℤ) :
      (∫p,∫u,convolutionAverageLp μ V.shift f V.preserving hf a
          ((pathParameterLaw.{convU} P p).sigma u 0 (i+1) ((orderPosition P (i+1):ℤ)*t))
           ∂parameterMeasure ∂directionPathMeasure)=stageAverage μ V f hf a P i t false := by
    let A:=fun (z:DirectionPath×ℝ)=>convolutionAverageLp μ V.shift f V.preserving hf a
          ((pathParameterLaw.{convU} P z.1).sigma z.2 0 (i+1) ((orderPosition P (i+1):ℤ)*t))
    have hMeas : StronglyMeasurable A := convolutionAverageLp_stronglyMeasurable μ V.shift f V.preserving hf a _
      (fun n=>finiteSigma_coefficient_measurable _ _ (pathRho_measurable.{convU} P) (pathGamma_measurable.{convU} P) _ _ _ n)
    have hN (z:DirectionPath×ℝ) : ‖A z‖ ≤ 1 := convolutionAverageLp_norm μ V.shift f V.preserving hf a _
      ((pathParameterLaw.{convU} P z.1).sigma_prob z.2 0 (i+1) _)
    have hI : Integrable A (directionPathMeasure.prod parameterMeasure) :=
      Integrable.of_bound hMeas.aestronglyMeasurable 1 (ae_of_all _ hN)
    change (∫p,∫u,A (p,u) ∂parameterMeasure ∂directionPathMeasure)=_
    rw [integral_integral_swap hI]
    have hPoint (u:ℝ) : (∫p,A (p,u) ∂directionPathMeasure)=stageAverageAt μ V f hf a P i t false u := by
      unfold A convolutionAverageLp
      exact pathAverage_literal P i t u (boundedPowerVector μ V f hf a)
    simp_rw [hPoint]
    exact (stageAverage_eq_integral μ V f hf a P i t false).symm
  intro ε hε
  obtain ⟨K,hK⟩:=hMain ε hε
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  have ht₁ : (orderPosition P (N+1):ℤ)*t∈terminalSet.{convU} P (N+1) := mem_image.mpr ⟨t,ht,rfl⟩
  have ht₂ : (orderPosition P (N'+1):ℤ)*t'∈terminalSet.{convU} P (N'+1) := mem_image.mpr ⟨t',ht',rfl⟩
  have h := hK (N+1) (N'+1) (by omega) (by omega) _ ht₁ _ ht₂
  dsimp only at h
  rwa [hLiteral,hLiteral] at h

end PTZ.R564R566
