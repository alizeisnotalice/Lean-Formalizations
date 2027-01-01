module
public import Gap.Recovery.ActualPhaseP31RemainderProduct
public import Gap.Recovery.ActualPhaseP31LateIntegral
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem P31_common_graph_early_zero (W:ActualP31CommonJet B f) {a:ℝ}
    (hCut:∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t)
    (h:ℝ){t:ℝ}(ht:t∈Ioc 0 T)(hta:t≤a):
    actualP31CommonGraph W h t=0:=by
  have hG:actualP31CommonChargeLp W t=0:=by
    apply Lp.ext
    filter_upwards [round_support n,(actualP31CommonCharge_memLp W t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with x hx he hz
    change actualP31CommonChargeLp W t x=actualP31CommonCharge W t x at he
    rw [he,hz,actualP31CommonCharge,if_pos ht,(W.support t ht x (hCut t ht hta x hx)).1,mul_zero]
    rfl
  simp [actualP31CommonGraph,hG]

set_option maxHeartbeats 3300000 in
theorem actual_P31_accumulated_remainder
    (W:ActualP31CommonJet B f){h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    {a:ℝ}(ha:0<a)
    (hCut:∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t):
    let ν:=(logTime T).restrict (Ioi a)
    let L:=∫t,actualP31CommonGraph W h t∂logTime T
    let w x:=∫t,W.val t x∂ν
    let U x:=∫t,P31rotatedNormal W h t x∂ν
    (∫x,‖Geometry.tensorCoordinates (s • roundH2Hess L x+(ρ x*w x) • complement A x-U x)‖^2∂round n)≤‖Z.total‖^2 :=by
  intro ν L w U
  let μ:=round n
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let J:=tensorCoordinatesCLM n
  obtain ⟨d,H,hd,hH,hde,hHe⟩:=actual_P31_common_graph_borel_jets W h
  let F(z:Amb n×ℝ):=J (s • H z.2 z.1+normalChargeTensor ρ A (W.val z.2) z.1-P31rotatedNormal W h z.2 z.1)
  obtain ⟨hFL,hRep⟩:=actual_P31_remainder_product W hh hT Z hH hHe
  have hFL':MemLp F 2 (μ.prod ν):=hFL.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hRep':∀ᵐt∂ν,⇑(localSymProjection n (Z.tensor t))=ᵐ[μ]fun x=>F (x,t):=ae_restrict_of_ae hRep
  let N(z:Amb n×ℝ):=J (normalChargeTensor ρ A (W.val z.2) z.1)
  let U₀(z:Amb n×ℝ):=J (P31rotatedNormal W h z.2 z.1)
  have hNm:Measurable N:=J.continuous.measurable.comp
    (((pair.1.continuous.measurable.comp measurable_fst).mul (W.measurable_val.comp measurable_swap)).smul
        ((continuous_complement pair.2.1.continuous).measurable.comp measurable_fst))
  have hUm:Measurable U₀:=J.continuous.measurable.comp ((actual_P31_rotated_fields_measurable W h).1.comp measurable_swap)
  obtain ⟨M,hM,hBound⟩:=actual_P31_rotated_fields_late_bound W hh.1 ha
  have hUL:MemLp U₀ 2 (μ.prod ν):=MemLp.of_bound hUm.aestronglyMeasurable M (hBound.mono fun _ hx=>hx.1)
  have hρ:0<p.upper:=by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hNL:MemLp N 2 (μ.prod ν):=by
    apply MemLp.of_bound hNm.aestronglyMeasurable (2*p.upper)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (round_support n)] with z hz
    have hComp:‖J (complement A z.1)‖≤1:=by
      apply le_of_sq_le_sq _ (by norm_num)
      exact (complement_hsSq_le_one hn hz (pair.2.2.2 z.1 hz).2.1).trans_eq (by norm_num)
    change ‖J ((ρ z.1*W.val z.2 z.1) • complement A z.1)‖≤_
    rw [map_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg (pair.2.2.2 z.1 hz).1.le (W.bounded _ _).1)]
    refine (mul_le_of_le_one_right (mul_nonneg (pair.2.2.2 z.1 hz).1.le (W.bounded _ _).1) hComp).trans ?_
    exact (mul_le_mul (p.le_upper z.1 hz) (W.bounded _ _).2 (W.bounded _ _).1 hρ.le).trans_eq (mul_comm _ _)
  let H₀(z:Amb n×ℝ):=J (H z.2 z.1)
  have hHL:MemLp H₀ 2 (μ.prod ν):=by
    apply ((((hFL'.sub hNL).add hUL).const_smul s⁻¹)).ae_eq
    exact ae_of_all _ fun z=>by
      change s⁻¹ • (J (s • H z.2 z.1+normalChargeTensor ρ A (W.val z.2) z.1-P31rotatedNormal W h z.2 z.1)-
        J (normalChargeTensor ρ A (W.val z.2) z.1)+J (P31rotatedNormal W h z.2 z.1))=J (H z.2 z.1)
      rw [map_sub,map_add,map_smul]
      have he:s • J (H z.2 z.1)+J (normalChargeTensor ρ A (W.val z.2) z.1)-J (P31rotatedNormal W h z.2 z.1)-J (normalChargeTensor ρ A (W.val z.2) z.1)+J (P31rotatedNormal W h z.2 z.1)=s • J (H z.2 z.1):=by abel
      rw [he,smul_smul,inv_mul_cancel₀ B.hs.ne',one_smul]
  have hGraphEq:L=∫t,actualP31CommonGraph W h t∂ν:=by
    unfold L
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_time T] with t ht
    by_cases he:t∈Ioi a
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he,P31_common_graph_early_zero W hCut h ht (le_of_not_gt he)]
  have hGraphI:Integrable (actualP31CommonGraph W h) ν:=(actual_P31_common_graph_log_integrable B W hh hT).integrableOn
  let q t:=roundHessCoordinateLp n (actualP31CommonGraph W h t)
  have hqI:Integrable q ν:=(roundHessCoordinateLp n).integrable_comp hGraphI
  have hqRep:∀ᵐt∂ν,⇑(q t)=ᵐ[μ]fun x=>H₀ (x,t):=ae_of_all _ fun t=>by
    filter_upwards [roundHessCoordinateLp_ae (actualP31CommonGraph W h t),hHe t] with x hx hy
    change q t x=J (H t x)
    rw [show q t x=Geometry.tensorCoordinates (roundH2Hess (actualP31CommonGraph W h t) x) from hx,hy]
    rfl
  have hHInt:=P31_finite_bochner_L2_ae hHL q hqRep hqI
  have hGE:(roundHessCoordinateLp n) L=∫t,q t∂ν:=by
    rw [hGraphEq]
    exact ((roundHessCoordinateLp n).integral_comp_comm hGraphI).symm
  have hHRead:∀ᵐx∂μ,J (roundH2Hess L x)=∫t,H₀ (x,t)∂ν:=by
    rw [←hGE] at hHInt
    filter_upwards [hHInt,roundHessCoordinateLp_ae L] with x hx he
    exact he.symm.trans hx
  have hZE:∀ᵐt∂logTime T,t≤a→localSymProjection n (Z.tensor t)=0:=by
    filter_upwards [ae_time T] with t ht hta
    have hz:=P31_common_graph_early_zero W hCut h ht hta
    have hv:=actual_P31_remainder_projection_at W hh hT Z ht
    apply Lp.ext
    filter_upwards [hv,actual_P31_rotated_fields_early_zero W (h:=h) hCut ht hta,round_support n,
      Lp.coeFn_zero (TensorCoordinates n) 2 μ] with x hx hy hSphere hZero
    rw [hx,hZero,hz,map_zero]
    have hW:W.val t x=0:=(W.support t ht x (hCut t ht hta x hSphere)).1
    simp [hW,hy.1]
  have hTest:∀V:SmoothSymTangentTensorFields n,⟪Z.total,smoothSymTangentToLp V⟫_ℝ=
      ∫t,⟪Z.tensor t,smoothSymTangentToLp V⟫_ℝ∂ν:=by
    intro V
    rw [(Z.accumulated V).2,←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hZE] with t ht
    by_cases he:t∈Ioi a
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he,←localSymProjection_pair (Z.tensor t) V,ht (le_of_not_gt he),inner_zero_left]
  have hTotal:=P31_finite_tensor_integral_projection Z.total hFL' hRep' hTest
  have hNI:∀ᵐx∂μ,Integrable (fun t=>N (x,t)) ν:=(hNL.integrable (by norm_num)).prod_right_ae
  have hUI:∀ᵐx∂μ,Integrable (fun t=>U₀ (x,t)) ν:=(hUL.integrable (by norm_num)).prod_right_ae
  have hHI:∀ᵐx∂μ,Integrable (fun t=>H₀ (x,t)) ν:=(hHL.integrable (by norm_num)).prod_right_ae
  have hUm':MemLp (fun z:Amb n×ℝ=>P31rotatedNormal W h z.2 z.1) 2 (μ.prod ν):=by
    apply hUL.norm.mono' ((actual_P31_rotated_fields_measurable W h).1.comp measurable_swap).aestronglyMeasurable
    exact ae_of_all _ fun z=>le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)
  have hUI':∀ᵐx∂μ,Integrable (fun t=>P31rotatedNormal W h t x) ν:=(hUm'.integrable (by norm_num)).prod_right_ae
  have hWm:MemLp (fun z:Amb n×ℝ=>W.val z.2 z.1) 2 (μ.prod ν):=MemLp.of_bound (W.measurable_val.comp measurable_swap).aestronglyMeasurable 2
    (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (W.bounded _ _).1];exact (W.bounded _ _).2)
  have hWi:∀ᵐx∂μ,Integrable (fun t=>W.val t x) ν:=(hWm.integrable (by norm_num)).prod_right_ae
  have hEq:⇑(localSymProjection n Z.total)=ᵐ[μ]fun x=>J (s • roundH2Hess L x+(ρ x*w x) • complement A x-U x):=by
    filter_upwards [hTotal,hNI,hUI,hHI,hUI',hWi,hHRead] with x hx hN₁ hU₁ hH₁ hU₂ hW₁ hH₂
    rw [hx]
    unfold F
    have hExpand:(fun t=>J (s • H t x+normalChargeTensor ρ A (W.val t) x-P31rotatedNormal W h t x))=
        fun t=>s • H₀ (x,t)+N (x,t)-U₀ (x,t):=by
      funext t
      rw [map_sub,map_add,map_smul]
    have hIs:Integrable (fun t=>s • H₀ (x,t)) ν:=Integrable.smul s hH₁
    have hSub:(∫t,s • H₀ (x,t)+N (x,t)-U₀ (x,t)∂ν)=
        (∫t,s • H₀ (x,t)+N (x,t)∂ν)-(∫t,U₀ (x,t)∂ν):=integral_sub (hIs.add hN₁) hU₁
    have hAdd:=integral_add hIs hN₁
    rw [hExpand,hSub,hAdd,integral_smul,←hH₂]
    rw [map_sub,map_add,map_smul,map_smul]
    change s • J (roundH2Hess L x)+(∫t,N (x,t)∂ν)-(∫t,U₀ (x,t)∂ν)=
      s • J (roundH2Hess L x)+(ρ x*w x) • J (complement A x)-J (U x)
    have hn:(∫t,N (x,t)∂ν)=(ρ x*w x) • J (complement A x):=by
      unfold N normalChargeTensor w
      simp_rw [map_smul]
      rw [integral_smul_const,integral_const_mul]
    have hu:(∫t,U₀ (x,t)∂ν)=J (U x):=J.integral_comp_comm hU₂
    rw [hn,hu]
  have hNorm:(∫x,‖J (s • roundH2Hess L x+(ρ x*w x) • complement A x-U x)‖^2∂μ)=‖localSymProjection n Z.total‖^2:=by
    rw [hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx]
  change (∫x,‖J (s • roundH2Hess L x+(ρ x*w x) • complement A x-U x)‖^2∂μ)≤_
  rw [hNorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (localSymProjection_norm _) 2
end YauGap.Recovery
