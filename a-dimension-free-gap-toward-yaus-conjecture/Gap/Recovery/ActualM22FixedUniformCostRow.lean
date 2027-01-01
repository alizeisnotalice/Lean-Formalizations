module
public import Gap.Recovery.ActualPhaseP31FixedAngleComparison
public import Gap.Recovery.ActualPhaseP31FixedOriginalEnergyRow
public import Gap.Recovery.ActualPhaseP31FixedFullOriginalEnergyRow
public import Gap.Recovery.ActualM22FixedOriginalEnergyRowCap
public import Gap.Recovery.ActualM22FixedFullOriginalEnergyRowCap
public import Gap.Recovery.ActualM22CapProfile
public import Gap.Recovery.ActualM22FixedAnyCapOriginalRow

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 4300000 in
theorem actual_common_M22_fixed_uniform_cost_row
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
    ∀ {K K₂ : ℝ}, 0≤K → 0≤K₂ →
      ‖Z.total‖^2≤s*K → Db≤ENNReal.ofReal (s*K) → Vb≤K →
      Nb≤ENNReal.ofReal K → Ab≤ENNReal.ofReal (s*K) → Tb≤K → E≤K₂ →
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
      ENNReal.ofReal s⁻¹*(mixedTime T h (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2)))≤ENNReal.ofReal (WC*((1+3*δ)*(4*M+4*M*H+4*M*massConstant C*residence c C*H+
      8*M*H+M^2+M*δ⁻¹+4*δ⁻¹*M^2+(2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2))+
      comparisonCost 1 1 c C*M)*(K+K₂)):=by
  intro u F₀ L H Db Nb Ab Vb E Tb K K₂ hK hK₂ hZ hDb hV hNb hAb hTb hE
  have hWC0:0≤WC:=le_trans zero_le_one hWC
  have hM0:0≤M:=by linarith
  have hs:=B.hs
  have hH:0≤H:=commonBandLength_nonneg B.hc B.hcc
  have hC:0<C:=B.hc.trans_le B.hcc
  have hRes:=residence_nonneg B.hc B.hcc
  have hm:0≤massConstant C:=by unfold massConstant;positivity
  have hmC:0≤massConstant C*residence c C:=mul_nonneg hm hRes
  have hComp:0≤comparisonCost 1 1 c C:=by
    unfold comparisonCost mixedFactor restrictedCoeff
    have hR:=residence_nonneg B.hc B.hcc
    positivity
  have hDb':Db.toReal≤s*K:=by
    rw [←ENNReal.toReal_ofReal (mul_nonneg hs.le hK)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hDb
  have hNb':Nb.toReal≤K:=by
    rw [←ENNReal.toReal_ofReal hK]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hNb
  have hAb':Ab.toReal≤s*K:=by
    rw [←ENNReal.toReal_ofReal (mul_nonneg hs.le hK)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hAb
  have hZ':s⁻¹*‖Z.total‖^2≤K:=(mul_le_mul_of_nonneg_left hZ (inv_nonneg.mpr hs.le)).trans_eq (by field_simp [hs.ne'])
  have hDb'':s⁻¹*Db.toReal≤K:=(mul_le_mul_of_nonneg_left hDb' (inv_nonneg.mpr hs.le)).trans_eq (by field_simp [hs.ne'])
  have hAb'':s⁻¹*Ab.toReal≤K:=(mul_le_mul_of_nonneg_left hAb' (inv_nonneg.mpr hs.le)).trans_eq (by field_simp [hs.ne'])
  have hMterm:0≤2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2:=by positivity
  have hR:=actual_common_M22_fixed_any_cap_original_row hWC W W₀ hW₀ hW hLaw hf hfC hF hSupp
    hD hDeriv hUpper hh hT Z hδ hB₀ hM hWM hB₁ hB₂ hMW hMC Wg hWg hG hGB hGS hGW
  refine hR.trans ?_
  let S:=4*M*s⁻¹*‖Z.total‖^2+4*M*s⁻¹*H*Db.toReal+4*M*massConstant C*residence c C*H*Vb+
        (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb
  let a:=4*M+4*M*H+4*M*massConstant C*residence c C*H+8*M*H+M^2+M*δ⁻¹+4*δ⁻¹*M^2
  let b:=2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2
  let d:=comparisonCost 1 1 c C*M
  have ha:0≤a:=by unfold a;positivity
  have hb:0≤b:=hMterm
  have hd:0≤d:=mul_nonneg hComp hM0
  have hS:S≤a*K+b*K₂:=by
    unfold S a b
    have h1:=mul_le_mul_of_nonneg_left hZ' (show 0≤4*M by positivity)
    have h2:=mul_le_mul_of_nonneg_left hDb'' (show 0≤4*M*H by positivity)
    have h3:=mul_le_mul_of_nonneg_left hV (show 0≤4*M*massConstant C*residence c C*H by
      have h':0≤(4*M)*(massConstant C*residence c C)*H:=by positivity
      convert h' using 1 <;> ring)
    have h4:=mul_le_mul_of_nonneg_left hE hMterm
    have h5:=mul_le_mul_of_nonneg_left hNb' (show 0≤8*M*H+M^2 by positivity)
    have h6:=mul_le_mul_of_nonneg_left hAb'' (show 0≤M*δ⁻¹ by positivity)
    have h7:=mul_le_mul_of_nonneg_left hTb (show 0≤4*δ⁻¹*M^2 by positivity)
    nlinarith only [h1,h2,h3,h4,h5,h6,h7]
  have hA:0≤1+3*δ:=by positivity
  have hV':M*Vb≤M*K:=mul_le_mul_of_nonneg_left hV hM0
  have hFinal:(1+3*δ)*(a*K+b*K₂)+d*K≤((1+3*δ)*(a+b)+d)*(K+K₂):=by
    nlinarith only [mul_nonneg (mul_nonneg hA ha) hK₂,mul_nonneg (mul_nonneg hA hb) hK,mul_nonneg hd hK₂]
  change ENNReal.ofReal WC*(ENNReal.ofReal (1+3*δ)*ENNReal.ofReal S+
      ENNReal.ofReal (comparisonCost 1 1 c C)*ENNReal.ofReal (M*Vb))≤_
  calc
    _≤ENNReal.ofReal WC*(ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (a*K+b*K₂)+
      ENNReal.ofReal (comparisonCost 1 1 c C)*ENNReal.ofReal (M*K)):=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hS))
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hV')))
    _=ENNReal.ofReal (WC*((1+3*δ)*(a*K+b*K₂)+d*K)):=by
      rw [←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul hComp,
        ←ENNReal.ofReal_add (mul_nonneg hA (add_nonneg (mul_nonneg ha hK) (mul_nonneg hb hK₂))) (mul_nonneg hComp (mul_nonneg hM0 hK)),←ENNReal.ofReal_mul hWC0]
      congr 1
      unfold d
      ring
    _≤_:=ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hFinal hWC0).trans_eq (by unfold a b d;ring))
end YauGap.Recovery
