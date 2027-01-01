module
public import Gap.Recovery.ActualM22DynamicTime
public import Gap.Recovery.ActualM22CapProfile
public import Gap.Recovery.ActualPhaseP31RealCostReadout
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31LinearBracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}
  {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 4000000 in
theorem actual_M22_dynamic_uniform_costs
    {P:ℝ}(hP:1≤P)(W:ActualP31CommonJet B (M22CapProfile P f))(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)(Z:CommonOrderSquareTensorData (T:=T) (h:=h) X (M22CapProfile P f))
    {δ M B₀ WC:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)(hC:M≥massConstant C)
    (hWM:WC≤M)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
    (hWgm:Measurable (fun t=>‖Wg t‖^2))(hdG:Measurable (Function.uncurry dG))
    (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)
    (hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
    (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
    (hGS:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x=0∧dG t x=0)∨1≤M*X.weight x)
    (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*X.weight x)

    {K K₂:ℝ}(hK:0≤K)(hK₂:0≤K₂)
    (hZ:Z.cost≤s*K)
    (hDef:(∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T)≤ENNReal.ofReal (s*K))
    (hMass:(∫⁻t,∫⁻x,ENNReal.ofReal (W.val t x)∂weighted ρ∂logTime T)≤ENNReal.ofReal K)
    (hEnergy:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂)
    (hFisher:(∫⁻t,∫⁻x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)∂weighted ρ∂logTime T)≤ENNReal.ofReal K)
    (hAngle:mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile P f)^2))≤ENNReal.ofReal (s*K))
    (hTrace:(∫⁻t,ENNReal.ofReal (if ht:t∈Ioc 0 T then ∫x,X.weight x*⟪A x
        (roundH2Gradient (actualP31CommonPrimitive W h t hh.1 ht) x),
        roundH2Gradient (actualP31CommonPrimitive W h t hh.1 ht) x⟫_ℝ∂weighted ρ else 0)∂logTime T)≤ENNReal.ofReal K):
    let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
    let F₀ t:=actualM22Target (u t) M
    (∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient (u t) x))∂round n)+
      ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))∂logTime T)≤
      ENNReal.ofReal (P*((1+3*δ)*(8*M+4*M*massConstant C+
      (2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)+8*M+M^2+M*δ⁻¹+4*δ⁻¹*M^2)+
      mixedFactor 1 (restrictedCoeff 1 C))*(K+K₂)):=by
  intro u F₀
  have hs:=B.hs
  have hM₀:0≤M:=by linarith
  have hC₀:0≤massConstant C:=by unfold massConstant;have hcp:=B.hc.trans_le B.hcc;positivity
  have hP₀:0≤P:=zero_le_one.trans hP
  have hPpos:0<P:=zero_lt_one.trans_le hP
  let f':=M22CapProfile P f
  have hf':ContDiff ℝ ∞ f':=M22CapProfile_smooth hf
  have hfC':HasCompactSupport f':=M22CapProfile_compact hfC
  have hF':∀x,|f' x|≤1:=M22CapProfile_bound hP hF
  have hS':∀x∉Icc c C,f' x=0:=M22CapProfile_support hSupp
  let Q:=actualM22DynamicCosts W hh.1 Z W₀ Wg dG
  let a:=actualM22DynamicCostCoeff M δ s C
  let b:Fin 7→ℝ:=![4*M,4*M,4*M*massConstant C,
      2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2,8*M+M^2,M*δ⁻¹,4*δ⁻¹*M^2]
  have hB (k:Fin 7):0≤b k:=by
    fin_cases k
    · change 0≤4*M;positivity
    · change 0≤4*M;positivity
    · change 0≤4*M*massConstant C;positivity
    · change 0≤2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2;positivity
    · change 0≤8*M+M^2;positivity
    · change 0≤M*δ⁻¹;positivity
    · change 0≤4*δ⁻¹*M^2;positivity
  have hTK:(∫⁻t,ENNReal.ofReal (Q 0 t)∂logTime T)≤ENNReal.ofReal (s*K):=by
    unfold Q actualM22DynamicCosts
    try simp only [Matrix.cons_val_zero]
    rw [←ofReal_integral_eq_lintegral_ofReal Z.integrable (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (sq_nonneg _)).trans hZ)
  have hDK:(∫⁻t,ENNReal.ofReal (Q 1 t)∂logTime T)≤ENNReal.ofReal (s*K):=by
    refine le_trans ?_ hDef
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    unfold Q actualM22DynamicCosts
    try simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact le_of_eq (actual_P31_defect_ofReal W ht)
  have hMK:(∫⁻t,ENNReal.ofReal (Q 2 t)∂logTime T)≤ENNReal.ofReal K:=by
    refine le_trans ?_ hMass
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    unfold Q actualM22DynamicCosts
    try simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact le_of_eq (actual_P31_mass_ofReal W t ht)
  have hEK:(∫⁻t,ENNReal.ofReal (Q 3 t)∂logTime T)≤ENNReal.ofReal K₂:=hEnergy
  have hNK:(∫⁻t,ENNReal.ofReal (Q 4 t)∂logTime T)≤ENNReal.ofReal K:=by
    refine le_trans ?_ hFisher
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    unfold Q actualM22DynamicCosts
    try simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact le_of_eq (actual_P31_fisher_ofReal W hf' hfC' hF' hS' ht)
  have hAK:(∫⁻t,ENNReal.ofReal (Q 5 t)∂logTime T)≤ENNReal.ofReal (s*K):=hAngle
  have hVK:(∫⁻t,ENNReal.ofReal (Q 6 t)∂logTime T)≤ENNReal.ofReal K:=hTrace
  have hInputMass:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2)∂logTime T)≤ENNReal.ofReal K₂:=by
    refine (lintegral_mono_ae ?_).trans hEnergy
    filter_upwards [] with t
    have hE:0≤∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ:=integral_nonneg_of_ae
      (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hE)
  have hSum: (∑k:Fin 7,ENNReal.ofReal (a k)*(∫⁻t,ENNReal.ofReal (Q k t)∂logTime T))≤
      ENNReal.ofReal ((∑k:Fin 7,b k)*(K+K₂)):=by
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (hB k) (add_nonneg hK hK₂))]
    apply Finset.sum_le_sum
    intro k hk
    fin_cases k
    · change ENNReal.ofReal (4*M*s⁻¹)*(∫⁻t,ENNReal.ofReal (Q 0 t)∂logTime T)≤ENNReal.ofReal (4*M*(K+K₂))
      refine (mul_le_mul' le_rfl hTK).trans ?_
      rw [←ENNReal.ofReal_mul (by positivity:0≤4*M*s⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 4*M*s⁻¹*(s*K)=4*M*K by field_simp [hs.ne']]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (by positivity)
    · change ENNReal.ofReal (4*M*s⁻¹)*(∫⁻t,ENNReal.ofReal (Q 1 t)∂logTime T)≤ENNReal.ofReal (4*M*(K+K₂))
      refine (mul_le_mul' le_rfl hDK).trans ?_
      rw [←ENNReal.ofReal_mul (by positivity:0≤4*M*s⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 4*M*s⁻¹*(s*K)=4*M*K by field_simp [hs.ne']]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (by positivity)
    · change ENNReal.ofReal (b 2)*(∫⁻t,ENNReal.ofReal (Q 2 t)∂logTime T)≤_
      refine (mul_le_mul' le_rfl hMK).trans ?_
      rw [←ENNReal.ofReal_mul (hB 2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (hB 2))
    · change ENNReal.ofReal (b 3)*(∫⁻t,ENNReal.ofReal (Q 3 t)∂logTime T)≤_
      refine (mul_le_mul' le_rfl hEK).trans ?_
      rw [←ENNReal.ofReal_mul (hB 3)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hK) (hB 3))
    · change ENNReal.ofReal (b 4)*(∫⁻t,ENNReal.ofReal (Q 4 t)∂logTime T)≤_
      refine (mul_le_mul' le_rfl hNK).trans ?_
      rw [←ENNReal.ofReal_mul (hB 4)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (hB 4))
    · change ENNReal.ofReal (M*δ⁻¹*s⁻¹)*(∫⁻t,ENNReal.ofReal (Q 5 t)∂logTime T)≤ENNReal.ofReal (M*δ⁻¹*(K+K₂))
      refine (mul_le_mul' le_rfl hAK).trans ?_
      rw [←ENNReal.ofReal_mul (by positivity:0≤M*δ⁻¹*s⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      rw [show M*δ⁻¹*s⁻¹*(s*K)=M*δ⁻¹*K by field_simp [hs.ne']]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (by positivity)
    · change ENNReal.ofReal (b 6)*(∫⁻t,ENNReal.ofReal (Q 6 t)∂logTime T)≤_
      refine (mul_le_mul' le_rfl hVK).trans ?_
      rw [←ENNReal.ofReal_mul (hB 6)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK₂) (hB 6))
  let S:=∑k:Fin 7,b k
  let R:=mixedFactor 1 (restrictedCoeff 1 C)
  have hS:0≤S:=Finset.sum_nonneg fun k _=>hB k
  have hR:0≤R:=by have hC:=B.hc.trans_le B.hcc;unfold R mixedFactor restrictedCoeff;positivity
  have hCoeff:0≤(1+3*δ):=by positivity
  have hMain:=actual_M22_dynamic_both_angles_time W W₀ hW₀ hW hLaw hf' hfC' hF' hS' hh hT Z
    hδ hB₀ hM hB₁ hB₂ hC hWM hUpper Wg G dG hWgm hdG hWg hG hGB hGS hGW
  let L (g:ℝ→ℝ):ℝ≥0∞:=∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (g^2) t) x (roundH2Gradient (u t) x))∂round n)+
      ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (g^2) t)∘radial n))+
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (g^2) t)∘radial n)))∂logTime T
  have hLe:L f'≤ENNReal.ofReal (((1+3*δ)*S+R)*(K+K₂)):=by
    refine hMain.trans ?_
    calc
      _≤ENNReal.ofReal (1+3*δ)*ENNReal.ofReal (S*(K+K₂))+ENNReal.ofReal R*ENNReal.ofReal (K+K₂):=
        add_le_add (mul_le_mul' le_rfl hSum) (mul_le_mul' le_rfl (hInputMass.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK))))
      _=_:=by
        rw [←ENNReal.ofReal_mul hCoeff,←ENNReal.ofReal_mul hR,←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hScaling:L f'=ENNReal.ofReal P⁻¹*L f:=by
    unfold L f'
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [M22_cap_profile_mask_eq P hP₀]
    simp only [directionCost_smul,ENNReal.ofReal_mul (inv_nonneg.mpr hP₀),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show (P⁻¹ • (W₀*commonScaleFactor X (f^2) t)) ∘ radial n=P⁻¹ • ((W₀*commonScaleFactor X (f^2) t)∘radial n) from rfl,
      angularI_smul_second,angularIHat_smul_second]
    rw [←mul_add,←mul_left_comm,←mul_add]
  have hRaw:L f≤ENNReal.ofReal (P*(((1+3*δ)*S+R)*(K+K₂))):=by
    rw [hScaling] at hLe
    have he:=mul_le_mul' (le_refl (ENNReal.ofReal P)) hLe
    rw [←mul_assoc,←ENNReal.ofReal_mul hP₀,mul_inv_cancel₀ hPpos.ne',ENNReal.ofReal_one,one_mul,
      ←ENNReal.ofReal_mul hP₀] at he
    exact he
  refine hRaw.trans_eq ?_
  congr 1
  simp only [S,b,R,Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.cons_val_succ,Matrix.cons_val_zero]
  ring
end YauGap.Recovery
