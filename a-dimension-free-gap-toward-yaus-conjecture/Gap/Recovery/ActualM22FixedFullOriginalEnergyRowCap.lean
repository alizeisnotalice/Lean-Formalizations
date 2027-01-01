module
public import Gap.Recovery.ActualPhaseP31FixedAngleComparison
public import Gap.Recovery.ActualPhaseP31FixedOriginalEnergyRow
public import Gap.Recovery.ActualPhaseP31FixedFullOriginalEnergyRow
public import Gap.Recovery.ActualM22FixedOriginalEnergyRowCap

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 4300000 in
theorem actual_common_M22_fixed_original_energy_row_cap
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    {WC:ℝ}(hWC:0≤WC)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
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
    let Ab:=mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X (f^2))
    let Vb:=(X.law univ).toReal
    let E:=‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    let Tb:=∫x,X.weight x*⟪A x (roundH2Gradient L x),roundH2Gradient L x⟫_ℝ∂weighted ρ
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
      ENNReal.ofReal s⁻¹*(mixedTime T h (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2)))≤
      ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (4*M*s⁻¹*‖Z.total‖^2+4*M*s⁻¹*H*Db.toReal+4*M*massConstant C*residence c C*H*Vb+
        (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb)+ENNReal.ofReal (comparisonCost 1 1 c C)*ENNReal.ofReal (M*Vb) :=by
  intro u F₀ L H Db Nb Ab Vb E Tb
  let II:=mixedTime T h (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))
  let JJ:=mixedTime T h (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))
  let F:=∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T
  let R:=ENNReal.ofReal (comparisonCost 1 1 c C)*ENNReal.ofReal (M*Vb)
  let K:=ENNReal.ofReal (4*M*s⁻¹*‖Z.total‖^2+4*M*s⁻¹*H*Db.toReal+4*M*massConstant C*residence c C*H*Vb+
        (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*Nb.toReal+M*δ⁻¹*s⁻¹*Ab.toReal+4*δ⁻¹*M^2*Tb)
  have hs:=B.hs
  have hM₀:0≤M:=by linarith
  have hC:0<C:=B.hc.trans_le B.hcc
  have hCost:0≤comparisonCost 1 1 c C:=by
    unfold comparisonCost mixedFactor restrictedCoeff
    have hR:=residence_nonneg B.hc B.hcc
    positivity
  have hPow:h^gainExponent≤1:=Real.rpow_le_one hh.1.le hh.2 (by unfold gainExponent;norm_num)
  have hP:=actual_M22_fixed_original_energy_row_cap W W₀ hW₀ hW hLaw hf hfC hF hSupp hD hDeriv hWC hUpper hh hT Z
    hδ hB₀ hM hWM hB₁ hB₂ hMW hMC Wg hWg hG hGB hGS hGW
  have hP':F+ENNReal.ofReal (δ⁻¹*s⁻¹)*II≤K:=hP
  have hMass:=actualM22Target_mass (X:=X) Wg hWg hG hδ hs hM₀ hGW
  have hJJ:=common_angle X (actual_common_M22_square_mask B hf hF hSupp) (by norm_num:(0:ℝ)<1) hh hW₀ hLaw
    (actualM22Target_charge u M)
  have hJJ':JJ≤2*II+ENNReal.ofReal s*R:=by
    refine hJJ.trans ?_
    rw [show (1+1:ℝ)=2 by norm_num,ENNReal.ofReal_ofNat]
    apply add_le_add le_rfl
    have hS:comparisonCost 1 1 c C*s*h^gainExponent≤s*comparisonCost 1 1 c C:=by
      exact (mul_le_of_le_one_right (mul_nonneg hCost hs.le) hPow).trans_eq (mul_comm _ _)
    rw [←mul_assoc,←ENNReal.ofReal_mul hs.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hS) hMass
  have hCoeff:ENNReal.ofReal s⁻¹*3≤ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (δ⁻¹*s⁻¹):=by
    rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
       ←ENNReal.ofReal_mul (by positivity:0≤1+3*δ)]
    apply ENNReal.ofReal_le_ofReal
    have he: (1+3*δ)*(δ⁻¹*s⁻¹)=δ⁻¹*s⁻¹+s⁻¹*3:=by field_simp [hδ.ne',hs.ne'] <;> ring
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hA:1≤ENNReal.ofReal (1+3*δ):=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith)
  change F+ENNReal.ofReal s⁻¹*(II+JJ)≤ENNReal.ofReal (1+3*δ)*K+R
  calc
    _≤F+ENNReal.ofReal s⁻¹*(II+(2*II+ENNReal.ofReal s*R)):=add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl hJJ'))
    _=F+(ENNReal.ofReal s⁻¹*3)*II+R:=by
      have h3:II+2*II=3*II:=by
        calc
          _=1*II+2*II:=by rw [one_mul]
          _=(1+2)*II:=(add_mul 1 2 II).symm
          _=_:=by norm_num
      rw [←add_assoc,h3]
      rw [mul_add,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]
      ac_rfl
    _≤ENNReal.ofReal (1+3*δ)*F+(ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (δ⁻¹*s⁻¹))*II+R:=
      add_le_add (add_le_add (by simpa only [one_mul] using mul_le_mul' hA (le_refl F)) (mul_le_mul' hCoeff le_rfl)) le_rfl
    _=ENNReal.ofReal (1+3*δ)*(F+ENNReal.ofReal (δ⁻¹*s⁻¹)*II)+R:=by rw [mul_add,mul_assoc]
    _≤_:=add_le_add (mul_le_mul' le_rfl hP') le_rfl

end YauGap.Recovery
