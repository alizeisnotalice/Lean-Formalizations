module
public import Gap.Recovery.ActualPhaseP31AccumulatedReadout
public import Gap.Recovery.ActualPhaseP31CommonAngleBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 2800000 in
theorem actual_P31_accumulated_angle_readout
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hf:Measurable f)(hF:∀x,|f x|≤1)
    {h:ℝ}(hh:0<h){a:ℝ}(ha:0<a)
    (hCut:∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t):
    let ν:=(logTime T).restrict (Ioi a)
    let U x:=∫t,P31rotatedNormal W h t x∂ν
    let q x:=∫t,P31rotatedScalar W h t x∂ν
    mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X (f^2))=
      ENNReal.ofReal (∫x,X.weight x*ρ x*angle A U q x∂round n):=by
  intro ν U q
  let μ:=round n
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  have hMe:=actual_P31_rotated_fields_measurable W h
  obtain ⟨M,hM,hBound⟩:=actual_P31_rotated_fields_late_bound W hh ha
  let J:=tensorCoordinatesCLM n
  let E(t:ℝ)(x:Amb n):=W₀ x*ρ x*angle A (P31rotatedNormal W h t) (P31rotatedScalar W h t) x
  let P₀(z:Amb n×ℝ):=P31rotatedNormal W h z.2 z.1
  let q₀(z:Amb n×ℝ):=P31rotatedScalar W h z.2 z.1
  have hPL:MemLp (fun z=>J (P₀ z)) 2 (μ.prod ν):=MemLp.of_bound
    ((J.continuous.measurable.comp hMe.1).comp measurable_swap).aestronglyMeasurable M (hBound.mono fun _ hx=>hx.1)
  have hP:MemLp P₀ 2 (μ.prod ν):=hPL.norm.mono' (hMe.1.comp measurable_swap).aestronglyMeasurable
    (ae_of_all _ fun _=>le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _))
  have hq:MemLp q₀ 2 (μ.prod ν):=MemLp.of_bound (hMe.2.1.comp measurable_swap).aestronglyMeasurable M (hBound.mono fun _ hx=>hx.2.1)
  obtain ⟨R,hR⟩:=norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  obtain ⟨B₀,hB₀⟩:=hW₀.bdd
  have hE:Integrable (fun z:Amb n×ℝ=>E z.2 z.1) (μ.prod ν):=by
    have hθ:Measurable (fun z:ℝ×Amb n=>angle A (P31rotatedNormal W h z.1) (P31rotatedScalar W h z.1) z.2):=
      hMe.2.1.sub ((J.continuous.measurable.comp ((continuous_complement pair.2.1.continuous).measurable.comp measurable_snd)).inner
        (J.continuous.measurable.comp hMe.1))
    have hm:Measurable (fun z:Amb n×ℝ=>E z.2 z.1):=
      (((hW₀.meas.comp measurable_snd).mul (pair.1.continuous.measurable.comp measurable_snd)).mul hθ).comp measurable_swap
    apply Integrable.of_bound hm.aestronglyMeasurable (max B₀ 0*max R 0*(2*M))
    filter_upwards [hBound,Measure.quasiMeasurePreserving_fst.ae hR,Measure.quasiMeasurePreserving_fst.ae (round_support n)] with z hz hr hx
    have hU:‖J (complement A z.1)‖≤1:=by
      apply le_of_sq_le_sq _ (by norm_num)
      exact (complement_hsSq_le_one hn hx (pair.2.2.2 z.1 hx).2.1).trans_eq (by norm_num)
    have hθB:‖angle A (P31rotatedNormal W h z.2) (P31rotatedScalar W h z.2) z.1‖≤2*M:=by
      unfold angle
      refine (norm_sub_le _ _).trans ?_
      have hN:‖⟪J (complement A z.1),J (P₀ z)⟫_ℝ‖≤M:=
        (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU).trans hz.1)
      exact (add_le_add hz.2.1 hN).trans_eq (by ring)
    unfold E
    rw [norm_mul,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul ((hB₀ _ hx).trans (le_max_left _ _)) (hr.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      hθB (norm_nonneg _) (by positivity)
  have hN:∀t∈Ioc 0 T,∀ᵐx∂μ,0≤E t x:=by
    intro t ht
    filter_upwards [actual_heat_angle_nonneg hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val)
      (W.weak t ht).1 (ae_of_all _ fun x=>(W.bounded t x).1),round_support n] with x hx hr
    exact mul_nonneg (mul_nonneg (hW₀.pos x hr) (pair.2.2.2 x hr).1.le) hx
  have hRow (t:ℝ)(ht:t∈Ioc 0 T):
      (∫x,E t x∂μ)=RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n):=by
    rw [←actual_common_P31_angle_cost_at B hf hF W W₀ hW₀ hW ht hh]
    apply integral_congr_ae
    filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hW] with x hx
    change W₀ x*ρ x*angle A _ _ x=X.weight x*ρ x*angle A _ _ x
    rw [hx]
    rfl
  unfold mixedTime
  rw [P31_lintegral_late_eq (a:=a) (F:=fun t=>ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n)
      ((W₀*commonScaleFactor X (f^2) t)∘radial n))) (by
    filter_upwards [ae_time T] with t ht hta
    rw [←hRow t ht]
    have : (∫x,E t x∂μ)=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [actual_P31_rotated_fields_early_zero W (h:=h) hCut ht hta] with x hx
      unfold E angle
      rw [hx.1,hx.2.1]
      simp
    rw [this,ENNReal.ofReal_zero])]
  rw [lintegral_congr_ae (by filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht;rw [←hRow t ht]),
    ←ofReal_integral_eq_lintegral_ofReal hE.integral_prod_right
      (by filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht;exact integral_nonneg_of_ae (hN t ht))]
  congr 1
  rw [←integral_prod_symm _ hE,integral_prod _ hE]
  apply integral_congr_ae
  have hPI:∀ᵐx∂μ,Integrable (fun t=>P₀ (x,t)) ν:=(hP.integrable (by norm_num)).prod_right_ae
  have hqI:∀ᵐx∂μ,Integrable (fun t=>q₀ (x,t)) ν:=(hq.integrable (by norm_num)).prod_right_ae
  filter_upwards [hPI,hqI,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hW] with x hp hq hw
  change (∫t,W₀ x*ρ x*(q₀ (x,t)-⟪J (complement A x),J (P₀ (x,t))⟫_ℝ)∂ν)=X.weight x*ρ x*angle A U q x
  rw [integral_const_mul,integral_sub hq ((J.integrable_comp hp).const_inner _),integral_inner (J.integrable_comp hp)]
  rw [J.integral_comp_comm hp,hw]
  rfl
end YauGap.Recovery
