module
public import Gap.Recovery.Section10.ActualM13MixedCauchy
public import Gap.Recovery.Section10.ActualM13OmittedTime
public import Gap.Recovery.Section10.ActualM13MassBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def actualM13PrimitiveConstant (c C : ℝ) (D : ℝ≥0) : ℝ :=
  6*C*((1-(1/2:ℝ)^(199/800:ℝ))⁻¹)^2*(1+commonPositivePrimitiveConstant c C)+
    32*C*(192*C*Real.exp 1935000+bandHeatConstant C)*(3+2*(68*(D:ℝ)/Real.log 2)^2)

theorem actual_m13_primitive_const_nonneg {c C:ℝ}(hc:0<c)(hcc:c≤C)(D:ℝ≥0) :
    0≤actualM13PrimitiveConstant c C D := by
  have hC:=hc.trans_le hcc
  have hP : 0≤commonPositivePrimitiveConstant c C:=by
    unfold commonPositivePrimitiveConstant
    positivity [commonGaussianOccupationConstant_nonneg hc hcc]
  unfold actualM13PrimitiveConstant bandHeatConstant
  positivity

set_option maxHeartbeats 1600000 in
/-- Pay the actual retained first primitive by the temporary supremum of
the same physical angle and the actual selected mass/strain budget. -/
theorem actual_m13_primitive_budget (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) (hT₁ : T≤1)
    (hη : η ∈ Ioc 0 1) (hCut : ∀t ∈ Ioc 0 T,4*cutoffTime t≤Q.U)
    (hSmall : ∀t ∈ Ioc 0 T,C*(2^52:ℝ)*t^48≤1 ∧ C*(2^196:ℝ)*t^36≤1 ∧
      C*Real.exp 1920000*(2^52:ℝ)*t^48≤1)
    (hLog : ∀t ∈ Ioc 0 T,(4*10^9:ℝ)≤ -Real.log t ∧ Real.log C ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    {F : ℝ→Amb n→ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n→ℝ} (hW:Charge W)(hWL:W=ᵐ[weighted ρ]Q.weight)(hLaw:raw (ρ*W)=Q.law)
    {M K₀ : ℝ}(hM:0≤M)(hK₀:0≤K₀)(hCost:commonTimeErrorMass Q≤K₀)
    (hAngle:∀β∈Ioc (0:ℝ) 1,mixedTime T β (RoundNormal.angularIHat n hn ρ A) W W F≤ENNReal.ofReal M) :
    (∫⁻t,∫⁻x,ENNReal.ofReal (Q.weight x*F t x*
      ⟪A x (stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (η*t) x),
      stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (η*t) x⟫_ℝ)
      ∂weighted ρ ∂logTime T) ≤ ENNReal.ofReal
      (actualM13PrimitiveConstant c C D*s*(M+s*K₀)) := by
  let τ:=weighted ρ
  let b:ℝ := (1/2:ℝ)^(199/800:ℝ)
  let J:=((1-b)⁻¹)^2
  let CP:=commonPositivePrimitiveConstant c C
  let C':=192*C*Real.exp 1935000+bandHeatConstant C
  let P:=68*(D:ℝ)/Real.log 2
  let K₁:=∫x,commonFisherBase Q x∂τ
  let K₂:=∫x,Q.weight x∂τ
  let K₃:=∫x,commonRelativeStrain Q x∂τ
  obtain ⟨hK₂,hK₁,hK₃,h₂,h₁,h₃,_⟩:=actual_m13_mass_fisher Q B.hs hCost
  change 0≤K₁ at hK₁
  change 0≤K₂ at hK₂
  change 0≤K₃ at hK₃
  change K₁≤K₀ at h₁
  change K₂≤K₀ at h₂
  change K₃≤K₀ at h₃
  have hs0:=B.hs.le
  have hC:=B.hc.trans_le B.hcc
  have hCP:0≤CP:=by unfold CP commonPositivePrimitiveConstant; positivity [commonGaussianOccupationConstant_nonneg B.hc B.hcc]
  have hJ:0≤J:=sq_nonneg _
  have hC':0≤C':=by unfold C' bandHeatConstant; positivity
  have hηp:η^(199/400:ℝ)≤1:=Real.rpow_le_one hη.1.le hη.2 (by norm_num)
  have hη₀:0≤η^(199/400:ℝ):=Real.rpow_nonneg hη.1.le _
  have hU:=common_short_intrinsic_primitive Q B m hW hWL hLaw hM hη hAngle
  have hV:=actual_m13_omitted_time Q B hT₁ hη hCut hSmall hLog hD
  have hR:=actual_m13_retained_time Q B hη m hW hWL hLaw
  refine hR.trans ((add_le_add (mul_le_mul' le_rfl hU) (mul_le_mul' le_rfl hV)).trans ?_)
  have hb1 : b≤1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb1))] 
  change 2*(2*ENNReal.ofReal ((3/2)*C*s*η^(199/400:ℝ))*
      (ENNReal.ofReal M+ENNReal.ofReal (CP*s)*ENNReal.ofReal K₃)*ENNReal.ofReal J)+
      2*ENNReal.ofReal ((16*C*C')*s^2*(2*K₁+(1+2*P^2)*K₂)*(T^2/2))≤_
  rw [←ENNReal.ofReal_mul (mul_nonneg hCP B.hs.le),←ENNReal.ofReal_add hM (by positivity),
    show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hA : (3/2:ℝ)*C*s*η^(199/400:ℝ)≤(3/2)*C*s:= mul_le_of_le_one_right (by positivity) hηp
  have hB : M+CP*s*K₃≤(1+CP)*(M+s*K₀):=by
    have h:=mul_le_mul_of_nonneg_left h₃ (mul_nonneg hCP B.hs.le)
    nlinarith only [h,mul_nonneg hCP hM,mul_nonneg B.hs.le hK₀]
  have hE : 2*K₁+(1+2*P^2)*K₂≤(3+2*P^2)*K₀:=by
    have h:=mul_le_mul_of_nonneg_left h₂ (show 0≤1+2*P^2 by positivity)
    linarith only [h,h₁]
  have hT : T^2/2≤1:=by nlinarith only [pow_le_pow_left₀ B.hT.le hT₁ 2]
  have hF : 2*(2*((3/2)*C*s*η^(199/400:ℝ))*(M+CP*s*K₃)*J)≤
      6*C*J*(1+CP)*s*(M+s*K₀):=by
    calc
      _≤2*(2*((3/2)*C*s)*((1+CP)*(M+s*K₀))*J):=by gcongr
      _ = _:=by ring
  have hG : 2*((16*C*C')*s^2*(2*K₁+(1+2*P^2)*K₂)*(T^2/2))≤
      32*C*C'*(3+2*P^2)*s*(M+s*K₀):=by
    calc
      _≤2*((16*C*C')*s^2*((3+2*P^2)*K₀)*1):=by gcongr
      _ = 32*C*C'*(3+2*P^2)*s*(s*K₀):=by ring
      _≤_:=by gcongr; linarith
  unfold actualM13PrimitiveConstant
  change _≤(6*C*J*(1+CP)+32*C*C'*(3+2*P^2))*s*(M+s*K₀)
  linarith only [hF,hG]

end YauGap.Recovery
