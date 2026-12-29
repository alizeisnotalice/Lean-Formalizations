module
public import R532.ShortInteriorDensityEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorComplexMultiplier (m:ℝ→ℂ)(g:GlideSchwartz)(x:ℝ):ℂ:=
  ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(m |η| *(𝓕 g) η)

theorem shortInteriorComplexMultiplier_scale {B:ℝ}(hB:0<B)(m:ℝ→ℂ)(g:GlideSchwartz)(x:ℝ):
    shortInteriorComplexMultiplier (fun u=>m (B*u)) g x=
    shortInteriorComplexMultiplier m (shortInteriorDilation B hB g) (x/B):=by
  unfold shortInteriorComplexMultiplier
  let F:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(m (B* |η|)*(𝓕 g) η)
  have H:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*(x/B):ℝ)*Complex.I)*(m |η| *(𝓕 (shortInteriorDilation B hB g)) η))=
      fun η=>((B⁻¹:ℝ):ℂ)*F (B⁻¹*η):=by
    funext η
    rw [shortInteriorDilation_fourier hB,show η/B=B⁻¹*η by ring]
    unfold F
    rw [abs_mul,abs_of_pos (inv_pos.mpr hB),show B*(B⁻¹* |η|)=|η| by rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]]
    have hE:2*Real.pi*η*(x/B)=2*Real.pi*(B⁻¹*η)*x:=by ring
    rw [hE];ring
  rw [H,integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos hB,Complex.real_smul]
  change (∫η,F η)=_
  rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hB.ne',Complex.ofReal_one,one_mul]

theorem shortInteriorComplexMultiplier_domination (m:ℝ→ℂ)(h:ℝ→ℝ)
    (hm:ContDiffOn ℝ ∞ m (Ioi 0))(hzero:∀ᶠ u:ℝ in atTop,m u=0)
    (hh:Measurable h)(hI:IntegrableOn h (Ioi 0))(hB:∀u>0,u*‖deriv (deriv m) u‖≤|h u|)(g:GlideSchwartz)(x:ℝ):
    ‖shortInteriorComplexMultiplier m g x‖ₑ≤2*shortInteriorConvolution (shortInteriorDensityEnvelope h) (fun y=>‖g y‖ₑ) x:=by
  let r:=fun u=> (m u).re
  let i:=fun u=> (m u).im
  have hr:ContDiffOn ℝ ∞ r (Ioi 0):=Complex.reCLM.contDiff.comp_contDiffOn hm
  have hi:ContDiffOn ℝ ∞ i (Ioi 0):=Complex.imCLM.contDiff.comp_contDiffOn hm
  have hD:∀u>0,deriv r u=(deriv m u).re ∧ deriv i u=(deriv m u).im:=by
    intro u hu
    have hd:=((hm.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd).deriv,(Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd).deriv⟩
  have hD2:∀u>0,deriv (deriv r) u=(deriv (deriv m) u).re ∧ deriv (deriv i) u=(deriv (deriv m) u).im:=by
    intro u hu
    have hdM:ContDiffOn ℝ ∞ (deriv m) (Ioi 0):=hm.deriv_of_isOpen isOpen_Ioi (by simp)
    have hD':= ((hdM.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    have hR:deriv r=ᶠ[𝓝 u] fun v=>(deriv m v).re:=(eventually_gt_nhds hu).mono (fun v hv=>(hD v hv).1)
    have hI':deriv i=ᶠ[𝓝 u] fun v=>(deriv m v).im:=(eventually_gt_nhds hu).mono (fun v hv=>(hD v hv).2)
    rw [hR.deriv_eq,hI'.deriv_eq]
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hD').deriv,(Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hD').deriv⟩
  have hRB:∀u>0,|shortInteriorTriangleDensity r u|≤|h u|:=by
    intro u hu
    unfold shortInteriorTriangleDensity
    rw [abs_mul,abs_of_pos hu,(hD2 u hu).1]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hu.le).trans (hB u hu)
  have hIB:∀u>0,|shortInteriorTriangleDensity i u|≤|h u|:=by
    intro u hu
    unfold shortInteriorTriangleDensity
    rw [abs_mul,abs_of_pos hu,(hD2 u hu).2]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hu.le).trans (hB u hu)
  have hRA:∀ᵐ u∂(volume.restrict (Ioi (0:ℝ))),|shortInteriorTriangleDensity r u|≤|h u|:=by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu;exact hRB u hu
  have hIA:∀ᵐ u∂(volume.restrict (Ioi (0:ℝ))),|shortInteriorTriangleDensity i u|≤|h u|:=by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu;exact hIB u hu
  have hRI:IntegrableOn (shortInteriorTriangleDensity r) (Ioi 0):=hI.abs.mono' (shortInteriorTriangleDensity_measurable r).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hRA)
  have hII:IntegrableOn (shortInteriorTriangleDensity i) (Ioi 0):=hI.abs.mono' (shortInteriorTriangleDensity_measurable i).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hIA)
  obtain ⟨R,hR⟩:=eventually_atTop.mp hzero
  have hRlim:Tendsto r atTop (𝓝 0):=tendsto_const_nhds.congr' (hzero.mono fun u hu=>by unfold r;rw [hu];simp)
  have hIlim:Tendsto i atTop (𝓝 0):=tendsto_const_nhds.congr' (hzero.mono fun u hu=>by unfold i;rw [hu];simp)
  have hRder:Tendsto (fun u=>u*deriv r u) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with u hu
    have H:r=ᶠ[𝓝 u] fun _:ℝ=>0:=(eventually_gt_nhds hu).mono (fun v hv=>by unfold r;rw [hR v hv.le];simp)
    rw [H.deriv_eq,deriv_const,mul_zero]
  have hIder:Tendsto (fun u=>u*deriv i u) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with u hu
    have H:i=ᶠ[𝓝 u] fun _:ℝ=>0:=(eventually_gt_nhds hu).mono (fun v hv=>by unfold i;rw [hR v hv.le];simp)
    rw [H.deriv_eq,deriv_const,mul_zero]
  have hRow (k:ℝ→ℝ)(hk:ContDiffOn ℝ ∞ k (Ioi 0))(hkI:IntegrableOn (shortInteriorTriangleDensity k) (Ioi 0))
      (hkL:Tendsto k atTop (𝓝 0))(hkD:Tendsto (fun u=>u*deriv k u) atTop (𝓝 0))
      (hkB:∀ᵐ u∂(volume.restrict (Ioi (0:ℝ))),|shortInteriorTriangleDensity k u|≤|h u|):
      ‖shortInteriorMultiplier k g x‖ₑ≤ shortInteriorConvolution (shortInteriorDensityEnvelope h) (fun y=>‖g y‖ₑ) x:=by
    rw [shortInteriorMultiplier_split k 0 (hk.of_le (by simp)) hkI hkL hkD,Complex.ofReal_zero,zero_mul,zero_add,←ofReal_norm]
    exact (shortInteriorTriangleMix_dominated k hkI g x).trans (lintegral_mono fun y=>mul_le_mul_left (shortInteriorDensityEnvelope_mono hkB (x-y)) _)
  have hEq:shortInteriorComplexMultiplier m g x=shortInteriorMultiplier r g x+Complex.I*shortInteriorMultiplier i g x:=by
    unfold shortInteriorComplexMultiplier shortInteriorMultiplier
    let F:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((r |η|:ℂ)*(𝓕 g) η)
    let G:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((i |η|:ℂ)*(𝓕 g) η)
    have hInt (k:ℝ→ℝ)(hk:ContDiffOn ℝ ∞ k (Ioi 0))(hkI:IntegrableOn (shortInteriorTriangleDensity k) (Ioi 0))
        (hkL:Tendsto k atTop (𝓝 0))(hkD:Tendsto (fun u=>u*deriv k u) atTop (𝓝 0)):
        Integrable (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((k |η|:ℂ)*(𝓕 g) η)):=by
      have hEq:=shortInteriorTriangleMix_repr k 0 (hk.of_le (by simp)) hkI hkL hkD
      have hM:Measurable (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)):=by fun_prop
      have hF:Integrable (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangleMix k η*(𝓕 g) η)):=by
        have H:Integrable (fun η:ℝ=>(Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*shortInteriorTriangleMix k η)*(𝓕 g) η):=
          (𝓕 g).integrable.bdd_mul (c:=∫u in Ioi 0,|shortInteriorTriangleDensity k u|) (hM.mul (shortInteriorTriangleMix_measurable k)).aestronglyMeasurable (ae_of_all _ fun η=>by rw [norm_mul,Complex.norm_exp];simp [Complex.mul_re];exact shortInteriorMix_norm_bound k hkI η)
        convert H using 1;ext η;ring
      refine hF.congr ?_
      filter_upwards [hEq] with η hη
      change (k |η|:ℂ)=(0:ℂ)+shortInteriorTriangleMix k η at hη
      rw [hη,zero_add]
    have hF:=hInt r hr hRI hRlim hRder
    have hG:=hInt i hi hII hIlim hIder
    rw [←integral_const_mul,←integral_add hF (hG.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ (fun η=>by dsimp only;rw [←Complex.re_add_im (m |η|)];unfold r i;ring)
  rw [hEq]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_mul,show ‖Complex.I‖ₑ=1 by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],one_mul,two_mul]
  exact add_le_add (hRow r hr hRI hRlim hRder hRA) (hRow i hi hII hIlim hIder hIA)

end
end R532
