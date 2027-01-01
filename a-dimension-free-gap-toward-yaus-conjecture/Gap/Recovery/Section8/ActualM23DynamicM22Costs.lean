module
public import Gap.Recovery.Section8.ActualM23DynamicM22Readout
public import Gap.Recovery.Section8.ActualM23DynamicMarkerBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T D δ B₀ M M₀:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}{Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 4200000 in
theorem actual_M23_dynamic_M22_costs (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
    {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
    (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)(hD:0≤D)(hδ:0<δ)(hB₀:0≤B₀)(hBM:B₀≤M)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
    (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)(hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))(hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
    (F:ℝ→Amb n→ℝ)(Z:ℝ→Amb n→Amb n)(hF:Measurable (Function.uncurry F))(hZ:Measurable (Function.uncurry Z))
    (hRep:∀t∈Ioc 0 T,let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      (roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t∧(roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t)
    {K₂ P:ℝ}(hK₂:0≤K₂)(hP:0≤P)
    (hE:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂)
    (hM22:let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let F₀ t:=actualM22Target (u t) M
      (⨆r:{r:ℝ//r∈Ioc 0 1},
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (r.val*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂logTime T)
      ≤ENNReal.ofReal P):
    let K:=2*P+3072*restrictedCoeff D C*(δ⁻¹*K₂)
    0≤K ∧
    (∀r∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂weighted ρ∂logTime T)≤ENNReal.ofReal (s*K))∧
    (∀r∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (Z t x))∂round n∂logTime T)≤ENNReal.ofReal K):=by
  intro K
  let τ:=weighted ρ
  let μ:=logTime T
  let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
  let F₀ t:=actualM22Target (u t) M
  let q:=3072*restrictedCoeff D C
  have hC:0<C:=B.hc.trans_le B.hcc
  have hq:0≤q:=by unfold q restrictedCoeff; positivity
  have hK:0≤K:=add_nonneg (mul_nonneg (by norm_num) hP) (mul_nonneg hq (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂))
  have hKP:P≤K:=by unfold K;nlinarith only [hP,mul_nonneg hq (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂)]
  have hZTan:∀ᵐt∂μ,∀ᵐx∂round n,⟪Z t x,x⟫_ℝ=0:=by
    filter_upwards [Comparison.ae_time T] with t ht
    filter_upwards [(hRep t ht).2,volumeHOne_gradient_tangent hn (roundDomain_volumeHOne (u t))] with x hx hy
    rw [←hx];exact hy
  have hGrad:(∫⁻t,ENNReal.ofReal s*(∫⁻x,ENNReal.ofReal (‖Z t x‖^2)∂round n)∂μ)≤ENNReal.ofReal (δ⁻¹*K₂):=by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
    refine le_trans ?_ (mul_le_mul' le_rfl hE)
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    have hMass: (∫x,exteriorVolumeDensity pair s (u t) x∂round n)≤2*δ⁻¹*(‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂τ)):=
      (fixed_resolved_original_energy hn p pair B.hs hδ hB₀ (Wg t) (hWg t ht) (hG t ht) (hGB t ht)).2.2.2.1
    let g:=roundH2Gradient (u t)
    have hz:Integrable (fun x=>‖g x‖^2) (round n):=(Lp.memLp g).integrable_norm_pow (by norm_num)
    have h1:(∫x,2*s*‖g x‖^2∂round n)≤∫x,exteriorVolumeDensity pair s (u t) x∂round n:=by
      apply integral_mono (hz.const_mul _) (exteriorVolumeDensity_integrable pair s (u t))
      intro x
      unfold exteriorVolumeDensity g
      exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) B.hs.le) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [integral_const_mul] at h1
    have hGrad':s*(∫x,‖g x‖^2∂round n)≤δ⁻¹*(‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂τ)):=by linarith only [h1.trans hMass]
    have he:(∫⁻x,ENNReal.ofReal (‖Z t x‖^2)∂round n)=(∫⁻x,ENNReal.ofReal (‖g x‖^2)∂round n):=by
      apply lintegral_congr_ae
      filter_upwards [(hRep t ht).2] with x hx;rw [←hx]
    rw [he,←ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun _=>sq_nonneg _),←ENNReal.ofReal_mul B.hs.le,←ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
    exact ENNReal.ofReal_le_ofReal hGrad'
  refine ⟨hK,?_,?_⟩
  · intro r hr
    have hA:(∫⁻t,ENNReal.ofReal s⁻¹*ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n))∂μ)≤ENNReal.ofReal P:=by
      have hAll:(∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (r*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂μ)≤ENNReal.ofReal P:=
        (le_iSup (fun β:{β:ℝ//β∈Ioc 0 1}=>
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (β.val*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (β.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (β.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂μ) ⟨r,hr⟩).trans hM22
      refine le_trans ?_ hAll
      apply lintegral_mono
      intro t
      exact le_trans (mul_le_mul' le_rfl le_add_self) le_add_self
    have hRead:∀ᵐt∂μ,(∫⁻x,ENNReal.ofReal ((F t x)^2*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂τ)=
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n)):=by
      filter_upwards [Comparison.ae_time T] with t ht
      have hFe:(fun x=>(F t x)^2)=ᵐ[τ]F₀ t:=by
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (hRep t ht).1,(withDensity_absolutelyContinuous _ _).ae_le
          (actual_M22_target_exact (hn:=hn) (p:=p) (pair:=pair) B.hs hδ hB₀ hBM (Wg t) (hWg t ht) (hG t ht) (hGB t ht))] with x hx hy
        change F₀ t x=(roundH2Value (u t) x)^2 at hy
        rw [←hx]
        exact hy.symm
      exact actual_M23_dynamic_angle_readout_at B J hW (actualM22Target_charge (u t) M) hFe m ht hr (hV t ht)
    rw [lintegral_congr_ae hRead]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hA
    have hAA:=mul_le_mul' (le_rfl (a:=ENNReal.ofReal s)) hA
    rw [←mul_assoc,←ENNReal.ofReal_mul B.hs.le,mul_inv_cancel₀ B.hs.ne',ENNReal.ofReal_one,one_mul,←ENNReal.ofReal_mul B.hs.le] at hAA
    exact hAA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKP B.hs.le))
  · intro r hr
    have hA:(∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (r*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n∂μ)≤ENNReal.ofReal P:=by
      refine le_trans (b:=∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (r*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂μ) (lintegral_mono fun _=>le_self_add) ?_
      exact (le_iSup (fun β:{β:ℝ//β∈Ioc 0 1}=>
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (β.val*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (β.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (β.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂μ) ⟨r,hr⟩).trans hM22
    have hDr:spatial (round n) T (projectedMass hn Z r ρ A W profile)≤ENNReal.ofReal P:=by
      refine (lintegral_congr_ae ?_).le.trans hA
      filter_upwards [Comparison.ae_time T] with t ht
      apply lintegral_congr_ae
      filter_upwards [(hRep t ht).2] with x hx
      unfold projectedMass
      rw [←hx]
    have hWr:=common_wedge Q m hr hW hLaw hZ hZTan
    have hEq:(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (Z t x))∂round n∂μ)=
        spatial (round n) T (transverse Z r ρ A W profile):=by
      unfold spatial transverse
      apply lintegral_congr_ae
      filter_upwards [Comparison.ae_time T] with t ht
      apply lintegral_congr;intro x;congr 1
      unfold wedgeDensity
      apply integral_congr_ae
      filter_upwards [hV t ht] with y hy
      rw [hy]
    have hρ:r^gainExponent≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold gainExponent;norm_num)
    have hErr:spatial (round n) T (fun t x=>‖Z t x‖^2*Comparison.profile Q.scale s c C r D t x)≤ENNReal.ofReal (q*(δ⁻¹*K₂)):=by
      unfold spatial
      rw [ENNReal.ofReal_mul hq]
      refine le_trans ?_ (mul_le_mul' le_rfl hGrad)
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards with t
      rw [←mul_assoc,←ENNReal.ofReal_mul hq,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono;intro x
      have hP:Comparison.profile Q.scale s c C r D t x≤q*s:=by
        unfold Comparison.profile errorProfile q
        exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hq B.hs.le) (Real.rpow_nonneg hr.1.le _))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (show 0≤Comparison.rate by unfold Comparison.rate bandHeatExponent;norm_num) (sq_nonneg _))))).trans (mul_le_of_le_one_right (mul_nonneg hq B.hs.le) hρ)
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hP (sq_nonneg _))).trans_eq ?_
      dsimp only
      rw [←ENNReal.ofReal_mul (mul_nonneg hq B.hs.le)]
      congr 1;ring
    rw [hEq]
    refine hWr.trans ((add_le_add (mul_le_mul' le_rfl hDr) hErr).trans_eq ?_)
    unfold K q
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_add (mul_nonneg (by norm_num) hP) (mul_nonneg hq (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂))]
end YauGap.Recovery
