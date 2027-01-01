module
public import Gap.Recovery.Section10.ActualPhaseBivectorKernel
public import Gap.Recovery.Section10.ActualPhaseWeakBivectorAngle
public import Gap.Angular.CommonShortNormalTimeBound

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Comparison Interval Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n:ℕ}

set_option maxHeartbeats 2300000 in
/-- The real physical two-point exterior-angle annulus is evaluated
with Borel weights and a legitimate time/space Fubini exchange. -/
theorem actual_mixed_angle_time_kernel (hn:0<n){ρ V W:Amb n→ℝ}{A:Amb n→End n}
    (h:SmoothPair ρ A)(hV:Measurable V)(hW:Measurable W){l M:ℝ}(hl:0<l)(hM:0≤M)
    (hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc 0 M)(hWB:∀x,‖x‖=Real.sqrt n→W x∈Icc 0 M):
    let τ:=weighted ρ
    let B t x:=∫y,kernel n t x y*W y*roundNormalTraceAngle n A x y∂τ
    Integrable (fun x=>V x*(∫t in l/2..l,B t x)) τ ∧
      (∫x,V x*(∫t in l/2..l,B t x)∂τ)=
        ∫t in l/2..l,RoundNormal.angularIHat n hn ρ A t (V∘radial n) (W∘radial n):=by
  intro τ B
  let ν:=volume.restrict (Ioc (l/2) l)
  let _ : IsProbabilityMeasure τ:=h.2.2.1.1
  let _ : IsFiniteMeasure ν:=Real.isFiniteMeasure_restrict_Ioc _ _
  let a:=l/2
  let S:=sphere (0:Amb n) (Real.sqrt n)
  let E:=Icc a l ×ˢ (S×ˢ S)
  let K (q:ℝ×Amb n×Amb n):=kernel n (max a q.1) q.2.1 q.2.2
  let R (q:ℝ×Amb n×Amb n):=roundNormalTraceAngle n A q.2.1 q.2.2
  have ha:0<a:=half_pos hl
  have hK:Continuous K:=by
    unfold K
    exact eval_series_continuous hn 0 ha continuous_fst ((coord_pair_smooth n).continuous.comp continuous_snd)
  have hR:Continuous R:=(roundNormalTraceAngle_continuous h.2.1.continuous).comp continuous_snd
  have hS:IsCompact S:=isCompact_sphere _ _
  have hE:IsCompact E:=isCompact_Icc.prod (hS.prod hS)
  obtain ⟨D,hD⟩:=hE.exists_bound_of_continuousOn (hK.mul hR).continuousOn
  let F (q:(ℝ×Amb n)×Amb n):=V q.1.2*(K (q.1.1,q.1.2,q.2)*W q.2*R (q.1.1,q.1.2,q.2))
  have hRe:Continuous (fun q:(ℝ×Amb n)×Amb n => (q.1.1,q.1.2,q.2)):=continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hFm:Measurable F:=(hV.comp measurable_fst.snd).mul
    (((hK.comp hRe).measurable.mul (hW.comp measurable_snd)).mul (hR.comp hRe).measurable)
  have hν : ∀ᵐt∂ν,t∈Icc a l:=(ae_restrict_mem measurableSet_Ioc).mono fun _ ht=>⟨ht.1.le,ht.2⟩
  have hτ : ∀ᵐx∂τ,x∈S:=h.2.2.1.2.1.mono fun x hx=>mem_sphere_zero_iff_norm.mpr hx
  have hFi:Integrable F ((ν.prod τ).prod τ):=by
    apply Integrable.of_bound hFm.aestronglyMeasurable (M*(D*M))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hν),
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hτ),
      Measure.quasiMeasurePreserving_snd.ae hτ] with q ht hx hy
    have hq:(q.1.1,q.1.2,q.2)∈E:=⟨ht,hx,hy⟩
    have hx':‖q.1.2‖=Real.sqrt n:=mem_sphere_zero_iff_norm.mp hx
    have hy':‖q.2‖=Real.sqrt n:=mem_sphere_zero_iff_norm.mp hy
    have hBx:|V q.1.2|≤M:=(abs_of_nonneg (hVB _ hx').1).le.trans (hVB _ hx').2
    have hBy:|W q.2|≤M:=(abs_of_nonneg (hWB _ hy').1).le.trans (hWB _ hy').2
    unfold F
    rw [show K (q.1.1,q.1.2,q.2)*W q.2*R (q.1.1,q.1.2,q.2)=
      (K (q.1.1,q.1.2,q.2)*R (q.1.1,q.1.2,q.2))*W q.2 by ring,norm_mul,norm_mul]
    exact mul_le_mul hBx (mul_le_mul (hD _ hq) hBy (abs_nonneg _) ((norm_nonneg _).trans (hD _ hq)))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hM
  let G (q:ℝ×Amb n):=V q.2*B q.1 q.2
  have hGe: (fun q=>∫y,F (q,y)∂τ)=ᵐ[ν.prod τ] G:=by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν] with q hq
    unfold G B
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    unfold F K R
    simp only [max_eq_right hq.1]
  have hGi:Integrable G (ν.prod τ):=hFi.integral_prod_left.congr hGe
  have hInt:Integrable (fun x=>∫t,G (t,x)∂ν) τ:=hGi.integral_prod_right
  have hGInt:(fun x=>∫t,G (t,x)∂ν)= (fun x=>V x*(∫t in l/2..l,B t x)):=by
    funext x
    change (∫t,V x*B t x∂ν)=_
    rw [intervalIntegral.integral_of_le (by linarith only [hl]),integral_const_mul]
  refine ⟨hGInt ▸ hInt,?_⟩
  rw [←hGInt,←integral_integral_swap hGi,intervalIntegral.integral_of_le (by linarith only [hl])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact round_normal_trace_angle_kernel_eq_angularIHat_borel hn h ((half_pos hl).trans ht.1) hV hW
    (fun x hx=>(abs_of_nonneg (hVB x hx).1).le.trans (hVB x hx).2)
    (fun x hx=>(abs_of_nonneg (hWB x hx).1).le.trans (hWB x hx).2)

end YauGap.Recovery
