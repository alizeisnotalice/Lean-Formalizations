module

public import Gap.Recovery.ActualRecoveryP17Multiplier
public import Gap.Angular.LocalWedgePairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

/-- The corrected Hessian in the differentiated cutoff term is needed
only on the literal nonzero eta support; no global unweighted Hessian
cost or pointwise support of a smooth approximation is substituted. -/
theorem actual_recovery_supported_corrected_wedge (hn : 0<n)
    {η : Amb n→ℝ} {dη : Amb n→Amb n}
    (hη : VolumeHOne η dη) (hηm : Measurable η)
    {t C : ℝ} (ht : 0<t) (hC : 0≤C)
    (hMul : ∀ {w : Amb n→ℝ}, ContDiff ℝ ∞ w →
      (∫ x,w x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,t⁻¹*w x^2+‖gradS w x‖^2 ∂round n))
    {Z : Amb n→End n} (hZ : Continuous Z)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    |∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ ∂round n|≤
      2*Real.sqrt (∫ x in {x|η x≠0},hsSq (Z x) ∂round n)*
      Real.sqrt (C*(∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n)) := by
  let S := {x|η x≠0}
  let Z' := S.indicator Z
  have hS : MeasurableSet S := (measurableSet_eq_fun hηm measurable_const).compl
  have hZ'm : AEStronglyMeasurable Z' (round n) := hZ.aestronglyMeasurable.indicator hS
  have hP : MemLp (fun x=>Geometry.tensorCoordinates (Z' x)) 2 (round n) := by
    have hLp : MemLp (fun x=>Geometry.tensorCoordinates (Z x)) 2 (round n) := memLp_roundSupport (round_support n) (Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hZ)
    apply (memLp_congr_ae ?_).mp (hLp.indicator hS.nullMeasurableSet)
    apply ae_of_all
    intro x
    by_cases hx : x∈S
    · simp [Z',indicator_of_mem hx]
    · simp [Z',indicator_of_notMem hx]
  have hW := round_local_weak_wedge_pair hn ht hC univ MeasurableSet.univ hη.2.1
    (fun hw _=>hMul hw) (χ:=fun _=>1) contDiff_const (by simp) hZ'm hP hY hTan
  simp only [one_mul,one_pow,Measure.restrict_univ] at hW
  have h1 : gradS (fun _ : Amb n=>(1:ℝ))=0 := by funext x; simp [gradS,gradient]
  rw [h1] at hW
  have hEq : (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ)=ᵐ[round n]
      (fun x=>⟪Geometry.wedgeRankThree (dη x) (Z' x),Y x⟫_ℝ) := by
    filter_upwards [volumeHOne_gradient_zero_on_value_zero hn hη hηm] with x hx
    by_cases hxS : x∈S
    · rw [show Z' x=Z x from indicator_of_mem hxS _,real_inner_comm]
    · have hz : dη x=0 := hx (not_ne_iff.mp hxS)
      rw [hz,show Z' x=0 from indicator_of_notMem hxS _]
      simp only [show ∀ v : End n,Geometry.wedgeRankThree (0:Amb n) v=0 from fun v=>
          (wedgeTensorFirstLinear v).map_zero,inner_zero_left,inner_zero_right]
  have hMass : (∫ x,hsSq (Z' x) ∂round n)=∫ x in S,hsSq (Z x) ∂round n := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change hsSq (Z' x)=S.indicator (fun x=>hsSq (Z x)) x
    by_cases hx : x∈S
    · rw [show Z' x=Z x from indicator_of_mem hx _,indicator_of_mem hx]
    · rw [show Z' x=0 from indicator_of_notMem hx _,indicator_of_notMem hx]
      simp [hsSq]
  rw [integral_congr_ae hEq]
  rw [hMass] at hW
  simpa [S] using hW

end YauGap.Recovery
