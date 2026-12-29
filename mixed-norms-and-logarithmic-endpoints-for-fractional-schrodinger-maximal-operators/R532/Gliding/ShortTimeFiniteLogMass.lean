module
public import R532.Gliding.ShortTimeTailSegment

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

def shortSmallLogDensity (β z:ℝ):ℝ:=z⁻¹*(actualLogLevel 1 (1/z))^(-β)
def shortSmallLogModel (β z:ℝ):ℝ:=z⁻¹*(Real.log (1/z))^(-β)

theorem shortSmallLogModel_deriv {β z:ℝ}(hβ:1<β)(hz:0<z)(hz':z<1):
    HasDerivAt (fun z:ℝ=>(Real.log (1/z))^(1-β)/(β-1)) (shortSmallLogModel β z) z:=by
  have hL:0<Real.log (1/z):=Real.log_pos ((lt_div_iff₀ hz).2 (by simpa using hz'))
  have H:HasDerivAt (fun x:ℝ=>Real.log (1/x)) (-1/z) z:=by
    have H':=(((hasDerivAt_id z).inv hz.ne').log (inv_ne_zero hz.ne'))
    convert H' using 1
    · funext x;simp [one_div]
    · simp only [id_eq,Pi.inv_apply];field_simp <;> ring
  have HH:=((Real.hasDerivAt_rpow_const (p:=1-β) (Or.inl hL.ne')).comp z H).div_const (β-1)
  have H':HasDerivAt (fun z:ℝ=>(Real.log (1/z))^(1-β)/(β-1)) ((1-β)*(Real.log (1/z))^(1-β-1)*(-1/z)/(β-1)) z:=HH
  convert H' using 1
  unfold shortSmallLogModel
  rw [show 1-β-1= -β by ring]
  field_simp [show β-1≠0 by linarith] <;> ring

theorem shortSmallLogModel_mass {β R:ℝ}(hβ:1<β)(hR:0<R)(hR':R<1):
    IntegrableOn (shortSmallLogModel β) (Ioc 0 R) ∧
      ∫z in Ioc (0:ℝ) R,shortSmallLogModel β z=(Real.log (1/R))^(1-β)/(β-1):=by
  let F:=fun z:ℝ=>(Real.log (1/z))^(1-β)/(β-1)
  have hC:ContinuousOn (shortSmallLogModel β) (Ioo (0:ℝ) 1):=by
    unfold shortSmallLogModel
    have H:ContinuousOn (fun z:ℝ=>1/z) (Ioo (0:ℝ) 1):=continuousOn_const.div continuousOn_id (fun z hz=>hz.1.ne')
    have HL:=H.log (fun z hz=>(div_pos zero_lt_one hz.1).ne')
    have hd:ContinuousOn (fun z:ℝ=>z) (Ioo (0:ℝ) 1):=continuousOn_id
    exact (hd.inv₀ (fun z hz=>hz.1.ne')).mul (HL.rpow_const (fun z hz=>Or.inl (Real.log_pos ((lt_div_iff₀ hz.1).mpr (by simpa using hz.2))).ne'))
  have hPos:∀z∈Ioo (0:ℝ) 1,0≤shortSmallLogModel β z:=by
    intro z hz;unfold shortSmallLogModel
    exact mul_nonneg (inv_nonneg.mpr hz.1.le) (Real.rpow_nonneg (Real.log_pos ((lt_div_iff₀ hz.1).mpr (by simpa using hz.2))).le _)
  let a:=fun L:ℝ=>R/(max 1 L)
  have ha₀:∀L,0<a L:=fun L=>div_pos hR (zero_lt_one.trans_le (le_max_left _ _))
  have haR:∀L,a L≤R:=fun L=>div_le_self hR.le (le_max_left _ _)
  have haT:Tendsto a atTop (𝓝 0):=by
    have hM:Tendsto (fun L:ℝ=>max 1 L) atTop atTop:=tendsto_atTop_mono (fun x=>le_max_right _ _) tendsto_id
    simpa only [a,div_eq_mul_inv,Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp hM).const_mul R
  have hEq:∀L,(∫z in a L..R,shortSmallLogModel β z)=F R-F (a L):=by
    intro L
    have hC':ContinuousOn (shortSmallLogModel β) (Icc (a L) R):=hC.mono (fun z hz=>⟨(ha₀ L).trans_le hz.1,hz.2.trans_lt hR'⟩)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz=>?_ ) (hC'.intervalIntegrable_of_Icc (haR L))
    rw [uIcc_of_le (haR L)] at hz
    exact shortSmallLogModel_deriv hβ ((ha₀ L).trans_le hz.1) (hz.2.trans_lt hR')
  have hI:IntegrableOn (shortSmallLogModel β) (Ioc 0 R):=by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I:=F R) (a:=a) (l:=(atTop:Filter ℝ))
    · intro L
      exact (hC.mono (show Icc (a L) R⊆Ioo 0 1 from fun z hz=>⟨(ha₀ L).trans_le hz.1,hz.2.trans_lt hR'⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact haT
    · apply Eventually.of_forall
      intro L
      have H: (∫z in Ioc (a L) R,‖shortSmallLogModel β z‖)=∫z in a L..R,shortSmallLogModel β z:=by
        rw [intervalIntegral.integral_of_le (haR L)]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        dsimp only
        rw [Real.norm_of_nonneg (hPos z ⟨(ha₀ L).trans hz.1,hz.2.trans_lt hR'⟩)]
      rw [H,hEq]
      exact sub_le_self _ (by
        unfold F
        exact div_nonneg (Real.rpow_nonneg (Real.log_pos ((lt_div_iff₀ (ha₀ L)).mpr (by linarith [haR L]))).le _) (by linarith))
  have hT:Tendsto (F ∘ a) atTop (𝓝 0):=by
    have hL:Tendsto (fun L:ℝ=>1/a L) atTop atTop:=by
      unfold a
      simp_rw [one_div,inv_div]
      exact (tendsto_atTop_mono (fun L:ℝ=>le_max_right (1:ℝ) L) tendsto_id).atTop_div_const hR
    have H:=((tendsto_rpow_neg_atTop (show 0<β-1 by linarith)).comp (Real.tendsto_log_atTop.comp hL)).div_const (β-1)
    simpa only [Function.comp_def,neg_sub,zero_div,F] using H
  refine ⟨hI,?_⟩
  have hCov:AECover (volume.restrict (Ioc (0:ℝ) R)) atTop (fun L=>Ioc (a L) R):=aecover_Ioc_of_Ioc haT tendsto_const_nhds
  have H:Tendsto (fun L:ℝ=>∫z in a L..R,shortSmallLogModel β z) atTop (𝓝 (∫z in Ioc (0:ℝ) R,shortSmallLogModel β z)):=by
    apply (hCov.integral_tendsto_of_countably_generated hI).congr'
    apply Eventually.of_forall
    intro L
    dsimp only
    rw [Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr]
    · exact (intervalIntegral.integral_of_le (haR L)).symm
    · intro z hz;exact ⟨(ha₀ L).trans hz.1,hz.2⟩
  have H':Tendsto (fun L:ℝ=>∫z in a L..R,shortSmallLogModel β z) atTop (𝓝 (F R)):=by
    simp_rw [hEq]
    change Tendsto (fun L=>F (a L)) atTop (𝓝 0) at hT
    simpa only [sub_zero] using tendsto_const_nhds.sub hT
  exact tendsto_nhds_unique H H'

end
end R532
