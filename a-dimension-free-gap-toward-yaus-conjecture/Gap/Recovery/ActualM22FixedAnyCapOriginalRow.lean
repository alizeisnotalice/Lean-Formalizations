module
public import Gap.Recovery.ActualPhaseP31FixedAngleComparison
public import Gap.Recovery.ActualPhaseP31FixedOriginalEnergyRow
public import Gap.Recovery.ActualPhaseP31FixedFullOriginalEnergyRow
public import Gap.Recovery.ActualM22FixedOriginalEnergyRowCap
public import Gap.Recovery.ActualM22FixedFullOriginalEnergyRowCap
public import Gap.Recovery.ActualM22CapProfile

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 4300000 in
theorem actual_common_M22_fixed_any_cap_original_row
    {WC:ℝ}(hWC:1≤WC)
    (W:ActualP31CommonJet B (M22CapProfile WC f))(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X (M22CapProfile WC f))
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hWM:WC≤M)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMW:2*commonBandLength c C≤M)(hMC:massConstant C*residence c C≤M)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    (hGS:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
    (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
    let F₀:=actualM22Target u M
    let L:=∫t,actualP31CommonGraph W h t∂logTime T
    let H:=commonBandLength c C
    let Db:=∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T
    let Nb:=actualP31CommonFisher (fun _ : ℕ=>X) (i:=0) W
    let Ab:=mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile WC f)^2))
    let Vb:=(X.law univ).toReal
    let E:=‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    let Tb:=∫x,X.weight x*⟪A x (roundH2Gradient L x),roundH2Gradient L x⟫_ℝ∂weighted ρ
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
      ENNReal.ofReal s⁻¹*(mixedTime T h (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2)))≤ENNReal.ofReal WC*(
      ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (4*M*s⁻¹*‖Z.total‖^2+4*M*s⁻¹*H*Db.toReal+4*M*massConstant C*residence c C*H*Vb+
        (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb)+ENNReal.ofReal (comparisonCost 1 1 c C)*ENNReal.ofReal (M*Vb)):=by
  intro u F₀ L H Db Nb Ab Vb E Tb
  have hWC0:0<WC:=lt_of_lt_of_le zero_lt_one hWC
  have hB:=actual_common_M22_fixed_original_energy_row_cap W W₀ hW₀ hW hLaw
    (M22CapProfile_smooth hf) (M22CapProfile_compact hfC) (M22CapProfile_bound hWC hF)
    (M22CapProfile_support hSupp) hD hDeriv hWC0.le hUpper hh hT Z hδ hB₀ hM hWM hB₁ hB₂ hMW hMC
    Wg hWg hG hGB hGS hGW
  dsimp only at hB
  rw [M22_cap_profile_lintegral (X:=X) (f:=f) WC hWC0.le h W₀ (roundH2Gradient u),
    (M22_cap_profile_mixed (X:=X) (f:=f) (T:=T) WC hWC0.le h W₀ F₀).1,
    (M22_cap_profile_mixed (X:=X) (f:=f) (T:=T) WC hWC0.le h W₀ F₀).2] at hB
  have hCancel : ENNReal.ofReal WC*ENNReal.ofReal WC⁻¹=1:=by
    rw [←ENNReal.ofReal_mul hWC0.le,mul_inv_cancel₀ hWC0.ne',ENNReal.ofReal_one]
  have hCancel' (a b q : ℝ≥0∞) :
      ENNReal.ofReal WC*(ENNReal.ofReal WC⁻¹*a+q*(ENNReal.ofReal WC⁻¹*b))=a+q*b:=by
    rw [mul_add,←mul_assoc,hCancel,one_mul]
    rw [←mul_assoc,mul_comm (ENNReal.ofReal WC) q,mul_assoc,←mul_assoc (ENNReal.ofReal WC),hCancel,one_mul]
  rw [←mul_add] at hB
  have hB' := mul_le_mul' (le_refl (ENNReal.ofReal WC)) hB
  rw [hCancel'] at hB'
  exact hB'
end YauGap.Recovery
