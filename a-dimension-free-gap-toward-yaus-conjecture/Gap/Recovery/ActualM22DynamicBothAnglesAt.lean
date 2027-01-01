module
public import Gap.Recovery.ActualPhaseP31BorelM22At
public import Gap.Endpoint.FixedResolvedExteriorControl
public import Gap.Recovery.ActualPhaseP31ScalarBefore
public import Gap.Recovery.ActualPhaseP31CommonAngleBudget
public import Gap.Core.Transfer.Mixing
public import Gap.Recovery.ActualM22DynamicOriginalEnergyAt
public import Gap.Recovery.ActualPhaseP31M22BudgetRow
public import Gap.Endpoint.FixedResolvedOriginalEnergy
public import Gap.Recovery.ActualM22MovingAngleComparison
public import Gap.Recovery.ActualPhaseP31ProjectionReadout

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

set_option maxHeartbeats 3500000 in
theorem actual_M22_dynamic_both_angles_at (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hsupp:∀x∉Icc c C,f x=0)
    (W:ActualP31CommonJet B f){t h:ℝ}(ht:t∈Ioc 0 T)(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)(hLaw:raw (ρ*W₀)=X.law)
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)(hC:M≥massConstant C)
    {WC:ℝ}(hWM:WC≤M)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    (hSupp:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
    (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x) :
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
    let v:=actualP31CommonPrimitive W h t hh.1 ht
    let F₀:=actualM22Target u M

    let E:=‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)
    let N:=∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ
    let m:=∫x,W.val t x∂weighted ρ
    let C₀:=(4*M*s⁻¹*‖Z.tensor t‖^2+
      4*M*s⁻¹*(∫x,chargeDefectDensity ρ (W.val t) A x∂round n)+
      4*M*massConstant C*m+
      (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
      (8*M+M^2)*N+
      M*δ⁻¹*s⁻¹*RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n)
        ((W₀*commonScaleFactor X (f^2) t)∘radial n)+
      4*δ⁻¹*M^2*(∫x,X.weight x*⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ∂weighted ρ))
    (∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n)+
      ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))≤
      ENNReal.ofReal (1+3*δ)*ENNReal.ofReal C₀+ENNReal.ofReal (mixedFactor 1 (restrictedCoeff 1 C))*ENNReal.ofReal (‖Wg‖^2):=by
  intro u v F₀ E N m C₀
  let U:=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t))
  let q:=scalarRotationHeat hn (h*t).toNNReal (ρ*(W.val t))
  let P:=∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n
  let II:=ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))
  let JJ:=ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))
  let R:=ENNReal.ofReal (mixedFactor 1 (restrictedCoeff 1 C))*ENNReal.ofReal (‖Wg‖^2)
  have hs:=B.hs
  have hC':0<C:=B.hc.trans_le B.hcc
  have hM₀:0≤M:=by linarith
  have he:W.val t=ᵐ[round n](W₀*commonScaleFactor X (f^2) t):=by
    apply Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [W.val_eq t ht,hW] with x hx hy
    rw [hx]
    change X.weight x*(f (X.scale t x/s))^2=W₀ x*(f (X.scale t x/s))^2
    rw [hy]
  have hProj:=actual_P31_projected_lintegral hn (mul_pos hh.1 ht.1) pair
    (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1
    (ae_of_all _ fun x=>(W.bounded t x).1) he (Lp.memLp (roundH2Gradient u))
  have hProj0:0≤∫x,⟪projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n:=by
    have hi:=actual_directionCost_integrable hn (mul_pos hh.1 ht.1) pair
      (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1
      (ae_of_all _ fun x=>(W.bounded t x).1) (Lp.memLp (roundH2Gradient u))
    apply integral_nonneg_of_ae
    filter_upwards [hi.2,round_support n] with x hx hsx
    change 0≤⟪projected U q x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ
    rw [show projected U q x=tensorRotationHeat hn (h*t).toNNReal (stressSource ρ A (W.val t)) x from
      actual_projected_heat_eq hn (mul_pos hh.1 ht.1) pair (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1 hsx]
    exact hx
  have hBound:∀ᵐx∂round n,|roundH2Value u x|≤M:=
    ((fixed_resolved_original_energy hn p pair hs hδ hB₀ Wg hWg hG hGB).2.1).mono fun x hx=>hx.1.trans hB₁
  have hF₀: F₀=ᵐ[round n]fun x=>(roundH2Value u x)^2:=by
    filter_upwards [hBound] with x hx
    change min (M^2) ((roundH2Value u x)^2)=(roundH2Value u x)^2
    rw [min_eq_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)]
  have hAngleEq: (∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂round n)=
      RoundNormal.angularI n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n):=by
    rw [←actual_common_P31_angle_target_at B hf.continuous.measurable hF W W₀ hW₀ hW F₀ (actualM22Target_charge u M) ht hh.1]
    apply integral_congr_ae
    filter_upwards [hF₀] with x hx
    rw [hx]
  have hAng0:0≤RoundNormal.angularI n hn ρ A (h*t) (F₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n):=by
    rw [←hAngleEq]
    apply integral_nonneg_of_ae
    filter_upwards [round_support n,actual_heat_angle_nonneg hn (mul_pos hh.1 ht.1) pair
      (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1
      (ae_of_all _ fun x=>(W.bounded t x).1)] with x hx hy
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair.2.2.2 x hx).1.le) hy
  have hRow:=actual_M22_dynamic_original_energy_at B hf hfC hF hsupp W ht hh hT Z W₀ hW₀ hW
    hδ hB₀ hM hB₁ hB₂ hC hWM hUpper Wg hWg hG hGB hSupp hGW
  have hJoint:P+ENNReal.ofReal (δ⁻¹*s⁻¹)*II≤ENNReal.ofReal C₀:=by
    unfold P II
    rw [hProj,←ENNReal.ofReal_mul (by positivity:0≤δ⁻¹*s⁻¹),
      ←ENNReal.ofReal_add hProj0 (mul_nonneg (by positivity) hAng0)]
    apply ENNReal.ofReal_le_ofReal
    rw [←hAngleEq]
    exact hRow
  have hMask:=actual_common_M22_square_mask B hf hF hsupp
  have hCost:0≤mixedFactor 1 (restrictedCoeff 1 C):=by unfold mixedFactor restrictedCoeff;positivity
  have hMass:=actual_M22_target_mass_input (hn:=hn) (p:=p) (h:=pair) (s:=s) (M:=M) Wg hWg hG hδ hs
  have hJJ:JJ≤2*II+ENNReal.ofReal s*R:=by
    refine (actual_M22_angle_moving_at hMask hh ht hW₀ hLaw (actualM22Target_charge u M)).trans (add_le_add le_rfl ?_)
    unfold R
    rw [←mul_assoc,←ENNReal.ofReal_mul hs.le,mul_comm s]
    exact mul_le_mul' le_rfl hMass
  have hCoeff:ENNReal.ofReal s⁻¹*3≤ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (δ⁻¹*s⁻¹):=by
    rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
       ←ENNReal.ofReal_mul (by positivity:0≤1+3*δ)]
    apply ENNReal.ofReal_le_ofReal
    have he: (1+3*δ)*(δ⁻¹*s⁻¹)=δ⁻¹*s⁻¹+s⁻¹*3:=by field_simp [hδ.ne',hs.ne'] <;> ring
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hA:1≤ENNReal.ofReal (1+3*δ):=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith)
  change P+ENNReal.ofReal s⁻¹*(II+JJ)≤ENNReal.ofReal (1+3*δ)*ENNReal.ofReal C₀+R
  calc
    _≤P+ENNReal.ofReal s⁻¹*(II+(2*II+ENNReal.ofReal s*R)):=add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl hJJ))
    _=P+(ENNReal.ofReal s⁻¹*3)*II+R:=by
      have h3:II+2*II=3*II:=by
        calc
          _=1*II+2*II:=by rw [one_mul]
          _=(1+2)*II:=(add_mul 1 2 II).symm
          _=_:=by norm_num
      rw [←add_assoc,h3,mul_add,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]
      ac_rfl
    _≤ENNReal.ofReal (1+3*δ)*P+(ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (δ⁻¹*s⁻¹))*II+R:=
      add_le_add (add_le_add (by simpa only [one_mul] using mul_le_mul' hA (le_refl P)) (mul_le_mul' hCoeff le_rfl)) le_rfl
    _=ENNReal.ofReal (1+3*δ)*(P+ENNReal.ofReal (δ⁻¹*s⁻¹)*II)+R:=by rw [mul_add,mul_assoc]
    _≤_:=add_le_add (mul_le_mul' le_rfl hJoint) le_rfl
end YauGap.Recovery
