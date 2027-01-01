module

public import Gap.Recovery.ActualRecoveryM27CurlIdentity
public import Gap.Endpoint.ActualResidualWedgeCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- In the M:27 differentiated cutoff term the charge outside its real
support is irrelevant; only its restricted squared charge appears in the
positive heat trace. The weak gradient vanishes there almost everywhere. -/
theorem actual_recovery_M27_supported_wedge (hn : 0<n)
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (b η : Amb n→ℝ) (hb : ContDiff ℝ ∞ b) (hηm : Measurable η)
    (dη : Amb n→Amb n) (hη : VolumeHOne η dη)
    (hηB : ∀ᵐ x ∂round n,0≤η x)
    (hE : Integrable (fun x=>⟪A x (dη x),dη x⟫_ℝ) (weighted ρ))
    {t U : ℝ} (ht : 0<t) (hU : 0≤U)
    (hHeat : ∀ᵐ x ∂round n,
      positiveHeatPrimitive n t (fun y => ρ y*({y | 0<η y}.indicator b y)^2) x≤ENNReal.ofReal U)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    |∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (normalChargeTensor ρ A b x)⟫_ℝ ∂round n|≤
      Real.sqrt (2*∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ)*
       Real.sqrt ((U/(1-Real.exp (-1)))*∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n) := by
  let S := {x | 0<η x}
  let e := S.indicator b
  have hS : MeasurableSet S := measurableSet_lt measurable_const hηm
  have hbLp : MemLp b 2 (weighted ρ) := by
    have hR := memLp_roundSupport (round_support n) hb.continuous
    exact (hR.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have he : MemLp e 2 (weighted ρ) := hbLp.indicator hS.nullMeasurableSet
  have h := actual_residual_normal_wedge_cost hn p pair he hη hE ht hU hHeat hY hTan
  have hD := volumeHOne_gradient_zero_on_value_zero hn hη hηm
  have hEq : (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (normalChargeTensor ρ A b x)⟫_ℝ) =ᵐ[round n]
      (fun x=>(ρ x*e x)*⟪Y x,Geometry.wedgeRankThree (dη x) (complement A x)⟫_ℝ) := by
    filter_upwards [hD,hηB] with x hx hPos
    by_cases hxS : x∈S
    · have hV : normalChargeTensor ρ A b x=(ρ x*b x) • complement A x := rfl
      have hw : Geometry.wedgeRankThree (dη x) ((ρ x*b x) • complement A x)=
          (ρ x*b x) • Geometry.wedgeRankThree (dη x) (complement A x) :=
        (wedgeTensorSecondLinear (dη x)).map_smul _ _
      rw [hV,hw,real_inner_smul_right]
      rw [show e x=b x from indicator_of_mem hxS _]
    · have hZero : η x=0 := le_antisymm (le_of_not_gt hxS) hPos
      have hGrad : dη x=0 := hx hZero
      change ⟪Y x,Geometry.wedgeRankThree (dη x) (normalChargeTensor ρ A b x)⟫_ℝ =
        (ρ x*e x)*⟪Y x,Geometry.wedgeRankThree (dη x) (complement A x)⟫_ℝ
      rw [hGrad,show e x=0 from indicator_of_notMem hxS _,mul_zero,zero_mul]
      have hz : Geometry.wedgeRankThree (0 : Amb n) (normalChargeTensor ρ A b x)=0 := by
        apply PiLp.ext
        rintro ⟨i,j,k⟩
        let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
        change wedgeTensor 0 (normalChargeTensor ρ A b x) (e i) (e j) (e k)=0
        simp [wedgeTensor]
      rw [hz,inner_zero_right]
  rw [integral_congr_ae hEq]
  exact h

end YauGap.Recovery
