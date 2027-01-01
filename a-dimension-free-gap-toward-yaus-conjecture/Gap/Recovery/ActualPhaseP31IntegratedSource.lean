module
public import Gap.Recovery.ActualPhaseP31PrimitiveLate
public import Gap.Endpoint.VolumeHOneTimeGraph
public import Gap.Endpoint.OverlapStressCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Mixed
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem actual_P31_band_log_mass (B:Transport.Range X c C T){x:Amb n}(hx:‖x‖=Real.sqrt n):
    (logTime T) {t|x∈centralBand c C s X.scale t}≤ENNReal.ofReal (commonBandLength c C):=by
  let g t:=X.scale t x
  let D: Set ℝ:={t|c*s≤g t ∧ g t≤C*s}
  have hg:Measurable g:=Measurable.of_uncurry_right (X.scale_joint_measurable B.hs.le)
  have hD:MeasurableSet D:=(measurableSet_le measurable_const hg).inter (measurableSet_le hg measurable_const)
  change (logTime T) D≤_
  rw [logTime_eq_log_coordinate D hD]
  have he:{l:ℝ|Real.exp l∈D∧Real.exp l≤T}=
      {l:ℝ|Real.exp l≤T∧c*s≤X.scale (Real.exp l) x∧X.scale (Real.exp l) x≤C*s}:=by
    ext l;exact and_comm
  rw [he]
  exact X.log_band_length B.hs hx B.hc B.hcc B.hU

set_option maxHeartbeats 2100000 in
theorem actual_P31_common_jet_prod_memLp (W:ActualP31CommonJet B f)
    (hF:∀x,|f x|≤1){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    (hUpper:∀ᵐx∂round n,X.weight x≤2):
    MemLp (fun z:Amb n×ℝ=>W.val z.2 z.1) 2 ((round n).prod (logTime T))∧
    MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 ((round n).prod (logTime T)):=by
  obtain ⟨a,ha,hCut⟩:=actual_P31_common_late_cutoff B
  let μ:=round n
  let ν:=logTime T
  let ν₀:=ν.restrict (Ioi a)
  let _ : IsFiniteMeasure ν₀:=actual_P31_late_logtime_finite B.hT ha
  let F(z:Amb n×ℝ):=W.val z.2 z.1
  let G(z:Amb n×ℝ):=W.grad z.2 z.1
  have hFm:Measurable F:=W.measurable_val.comp measurable_swap
  have hGm:Measurable G:=W.measurable_grad.comp measurable_swap
  have hC:0<C:=B.hc.trans_le B.hcc
  let L:=Real.sqrt (4608*C^2/a)
  have hL:0≤L:=Real.sqrt_nonneg _
  have hLate:∀ᵐ z∂ν₀.prod μ,‖W.grad z.1 z.2‖≤‖commonGradient X z.2‖+4*D*L:=by
    let Gm:=W.measurable_grad.norm
    have hMeas:AEMeasurable (fun z:ℝ×Amb n=>‖commonGradient X z.2‖+4*D*L) (ν₀.prod μ):=
      (((actual_common_weight_HOne X B.hs.le).2.1.aestronglyMeasurable.norm.comp_snd).aemeasurable.add aemeasurable_const)
    suffices h:∀ᵐ z∂ν₀.prod μ,‖W.grad z.1 z.2‖≤hMeas.mk _ z by
      filter_upwards [h,hMeas.ae_eq_mk] with z hz he
      rw [he];exact hz
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (Gm) hMeas.measurable_mk)).mpr
    filter_upwards [ae_restrict_of_ae (ae_time T),ae_restrict_mem measurableSet_Ioi,Measure.ae_ae_of_ae_prod hMeas.ae_eq_mk] with t ht hta hMe
    filter_upwards [hMe,round_support n,hUpper,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (W.grad_eq t ht)] with x he hx hUp hd
    rw [←he]
    change ‖W.grad t x‖≤‖commonGradient X x‖+4*D*L
    by_cases hBand:x∈centralBand c C s X.scale t
    · have hA:0≤X.weight x:=(X.weight_bounded B.hs.le).1 x
      have hα:|commonScaleFactor X f t x|≤1:=hF _
      have h₁: (commonScaleFactor X f t x)^2≤1:=by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hα 2
      have htU: t≤X.U:=by linarith only [ht.1,(B.time ht).1]
      have hsp := (X.spatial B.hs ht.1 htU hx).1
      have hNorm: ‖s⁻¹ • gradS (X.scale t) x‖≤L:=by
        have hV:0≤X.scale t x:=(mul_pos B.hc B.hs).le.trans hBand.1
        have hsq:‖gradS (X.scale t) x‖^2*t≤4608*(C*s)^2:=
          (by simpa only [mul_comm] using hsp:‖gradS (X.scale t) x‖^2*t≤4608*(X.scale t x)^2).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hBand.2 2) (by norm_num))
        apply le_of_sq_le_sq _ hL
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),mul_pow,
          Real.sq_sqrt (by positivity :0≤4608*C^2/a)]
        have hD:‖gradS (X.scale t) x‖^2≤4608*(C*s)^2/t:=(le_div_iff₀ ht.1).mpr hsq
        refine (mul_le_mul_of_nonneg_left hD (sq_nonneg s⁻¹)).trans ?_
        rw [show s⁻¹^2*(4608*(C*s)^2/t)=4608*C^2/t by field_simp [B.hs.ne',ht.1.ne']]
        exact div_le_div_of_nonneg_left (by positivity) ha hta.le
      have hD':‖commonScaleFactorGrad X f t x‖≤D*L:=by
        unfold commonScaleFactorGrad
        rw [ite_eq_left (show t∈Ioc 0 X.U from ⟨ht.1,htU⟩),norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hDeriv _) hNorm (norm_nonneg _) hD
      rw [hd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) h₁
      · rw [norm_smul,norm_smul,Real.norm_of_nonneg hA,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
        have h2:2*|commonScaleFactor X f t x|≤2:=by linarith
        refine (mul_le_mul hUp (mul_le_mul h2 hD' (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans_eq ?_
        ring
    · rw [(W.support t ht x hBand).2,norm_zero]
      positivity
  -- turn the late L² estimate into the full log-time physical graph
  have hGmν:MemLp G 2 (μ.prod ν₀):=by
    have hB:MemLp (fun z:Amb n×ℝ=>‖commonGradient X z.1‖+4*D*L) 2 (μ.prod ν₀):=
      (((actual_common_weight_HOne X B.hs.le).2.1.comp_fst ν₀).norm).add (memLp_const _)
    exact hB.mono' hGm.aestronglyMeasurable
      ((Measure.measurePreserving_swap.quasiMeasurePreserving.ae hLate).mono fun z hz=>by
        exact hz)
  have hFmν:MemLp F 2 (μ.prod ν₀):=MemLp.of_bound hFm.aestronglyMeasurable 2
    (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (W.bounded z.2 z.1).1];exact (W.bounded z.2 z.1).2)
  let E: Set (Amb n×ℝ):={z|z.2∈Ioi a}
  have hE:MeasurableSet E:=measurable_snd measurableSet_Ioi
  have hμν:μ.prod ν₀=(μ.prod ν).restrict E:=by
    have he:E=univ ×ˢ Ioi a:=by ext z; simp [E]
    rw [he,←Measure.prod_restrict,Measure.restrict_univ]
  have hZero:∀ᵐz∂μ.prod ν,z∉E→F z=0∧G z=0:=by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (round_support n),Measure.quasiMeasurePreserving_snd.ae (ae_time T)] with z hx ht he
    exact W.support z.2 ht z.1 (hCut z.2 ht (le_of_not_gt he) z.1 hx)
  rw [hμν] at hGmν hFmν
  refine ⟨(memLp_indicator_iff_restrict hE.nullMeasurableSet).mpr hFmν |>.ae_eq ?_,
    (memLp_indicator_iff_restrict hE.nullMeasurableSet).mpr hGmν |>.ae_eq ?_⟩
  all_goals
    filter_upwards [hZero] with z hz
    by_cases h:z∈E
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      first | exact (hz h).1.symm | exact (hz h).2.symm
end YauGap.Recovery
