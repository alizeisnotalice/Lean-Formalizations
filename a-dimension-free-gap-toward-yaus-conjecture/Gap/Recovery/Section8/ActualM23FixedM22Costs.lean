module
public import Gap.Recovery.Section8.ActualM23FixedM22Readout
public import Gap.Recovery.ActualM22TargetExact
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s c C T D δ B₀ M M₀:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}{Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 3600000 in
theorem actual_M23_fixed_M22_costs (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
    {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
    (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)(hD:0≤D)(hδ:0<δ)(hB₀:0≤B₀)
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
    {K₂ P:ℝ}(hK₂:0≤K₂)(hP:0≤P)(hE:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
    (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
    let K:=2*P+3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂)
    0≤K ∧
    (∀r∈Ioc (0:ℝ) 1,(∫⁻t,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) (actualM22Target u M) J.v r t)∂logTime T)≤ENNReal.ofReal (s*K))∧
    (∀r∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (r*t) ρ A (J.v t) x (roundH2Gradient u x))∂round n∂logTime T)≤ENNReal.ofReal K):=by
  intro u K
  have hC:0<C:=B.hc.trans_le B.hcc
  have hR:0≤3072*restrictedCoeff D C*residence c C:=by
    unfold restrictedCoeff
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hD (by positivity))) (residence_nonneg B.hc B.hcc)
  have hK:0≤K:=add_nonneg (mul_nonneg (by norm_num) hP) (mul_nonneg hR (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂))
  have hKP:P≤K:=by unfold K; nlinarith only [hP,mul_nonneg hR (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂)]
  have hMass:= (fixed_resolved_original_energy hn p pair B.hs hδ hB₀ Wg hWg hG hGB).2.2.2.1
  let Z:=roundH2Gradient u
  have hz:Integrable (fun x=>‖Z x‖^2) (round n):=(Lp.memLp Z).integrable_norm_pow (by norm_num)
  have hGrad:s*(∫x,‖Z x‖^2∂round n)≤δ⁻¹*K₂:=by
    have h1:(∫x,2*s*‖Z x‖^2∂round n)≤∫x,exteriorVolumeDensity pair s u x∂round n:=by
      apply integral_mono (hz.const_mul _) (exteriorVolumeDensity_integrable pair s u)
      intro x
      unfold exteriorVolumeDensity Z
      exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) B.hs.le) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [integral_const_mul] at h1
    have h2:=h1.trans (hMass.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg (by norm_num) (inv_nonneg.mpr hδ.le))))
    linarith only [h2]
  refine ⟨hK,?_,?_⟩
  · intro r hr
    have hB:= (le_iSup (fun r:{r:ℝ//r∈Ioc 0 1}=>spatial (round n) T (projectedMass hn (fun _=>Z) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile)) ⟨r,hr⟩).trans hM22
    have hA:ENNReal.ofReal s⁻¹*mixedTime T r (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile≤ENNReal.ofReal P:=
      (mul_le_mul' le_rfl le_add_self).trans (le_trans le_add_self hB)
    rw [actual_M23_fixed_angle_readout B J hW (actualM22Target_charge u M) m hV hr]
    have hs:ENNReal.ofReal s*ENNReal.ofReal s⁻¹=1:=by rw [←ENNReal.ofReal_mul B.hs.le,mul_inv_cancel₀ B.hs.ne',ENNReal.ofReal_one]
    have hAA:=mul_le_mul' (le_rfl (a:=ENNReal.ofReal s)) hA
    rw [←mul_assoc,hs,one_mul,←ENNReal.ofReal_mul B.hs.le] at hAA
    exact hAA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKP B.hs.le))
  · intro r hr
    have hB:= (le_iSup (fun r:{r:ℝ//r∈Ioc 0 1}=>spatial (round n) T (projectedMass hn (fun _=>Z) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile)) ⟨r,hr⟩).trans hM22
    have hPr:spatial (round n) T (projectedMass hn (fun _=>Z) r ρ A W profile)≤ENNReal.ofReal P:=le_self_add.trans hB
    have hWg:=actual_M23_fixed_wedge_readout B J hW hLaw m hV hr (Lp.stronglyMeasurable Z).measurable (volumeHOne_gradient_tangent hn (roundDomain_volumeHOne u))
    have hp:r^gainExponent≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold gainExponent;norm_num)
    have hErr:errorProfile (restrictedCoeff D C) s r*residence c C≤(3072*restrictedCoeff D C*residence c C)*s:=by
      unfold errorProfile
      have hR':0≤3072*restrictedCoeff D C:=by unfold restrictedCoeff; positivity
      calc
        _≤(3072*restrictedCoeff D C*s*1)*residence c C:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hR' B.hs.le)) (residence_nonneg B.hc B.hcc)
        _=_:=by ring
    have hQ:ENNReal.ofReal (errorProfile (restrictedCoeff D C) s r*residence c C)*(∫⁻x,ENNReal.ofReal (‖Z x‖^2)∂round n)≤ENNReal.ofReal (3072*restrictedCoeff D C*residence c C*(δ⁻¹*K₂)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun x=>sq_nonneg _)]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hErr) le_rfl).trans ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hR B.hs.le),mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGrad hR)
    refine hWg.trans ((add_le_add (mul_le_mul' le_rfl hPr) hQ).trans_eq ?_)
    unfold K
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_add (mul_nonneg (by norm_num) hP) (mul_nonneg hR (mul_nonneg (inv_nonneg.mpr hδ.le) hK₂))]
end YauGap.Recovery
