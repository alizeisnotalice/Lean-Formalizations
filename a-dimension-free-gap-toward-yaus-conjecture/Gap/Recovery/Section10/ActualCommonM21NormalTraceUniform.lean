module
public import Gap.Recovery.Section10.ActualCommonM21NormalLineUniform
public import Gap.Recovery.Section10.ActualPhaseAnnulusTraceUniform
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 2500000 in
theorem actual_common_M21_normal_trace_uniform {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0, ∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s){t:ℝ}(ht:0<t)(htU:2*t≤Q.U)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1)
      {b:ℝ}(hb:b∈Ioc 0 1){x:Amb n}(hx:‖x‖=Real.sqrt n)
      (z:ℤ)(hz:x∈dyadicBand s Q.scale z t)
      {g:Amb n→ℝ}(hgm:AEStronglyMeasurable g (weighted ρ))
      (hg:∀ᵐy∂weighted ρ,0≤g y∧g y≤(centralBand c C s Q.scale t).indicator Q.weight y),
      roundBivectorStressQuad n A x (∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A g l x)≤
        D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*
          ((∫l in b*t/2..b*t,∫y,kernel n l x y*g y*roundNormalTraceAngle n A x y∂weighted ρ)/(b*t)):=by
  obtain ⟨D,hD,hLine⟩:=actual_common_M21_normal_line_uniform hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s p pair ι Q hs t ht htU hSmall b hb x hx z hz g hgm hg
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let l:=b*t
  have hl:0<l:=mul_pos hb.1 ht
  have hle:l/2≤l:=by linarith
  let μ:=volume.restrict (Ioc (l/2) l)
  let X:{x:Amb n//‖x‖=Real.sqrt n}:=⟨x,hx⟩
  obtain ⟨p₀,ν,_,hS⟩:=smoothPair_normal_sampling hn pair
  obtain ⟨hp,hMass,hν,hMom⟩:=hS X
  let e (a:Fin (n+2)):=sphereBivector n x (ν X a)
  have he (a:Fin (n+2)):‖e a‖=1:=norm_sphereBivector hn hx (hν a).1 (hν a).2
  let P:=∑ i∈Q.indices,Q.c i*(Q.component i).M^4
  have hgB:∀ᵐy∂τ,|g y|≤P:=by
    filter_upwards [hg,(Q.weight_bounded hs.le).2.2] with y hy hw
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans ((Set.indicator_le_self' (fun _ _=>(Q.weight_bounded hs.le).1 _) _).trans hw)
  have hg₂:MemLp g 2 τ:=MemLp.of_bound hgm P (hgB.mono fun y hy=>by simpa only [Real.norm_eq_abs] using hy)
  let N:=∫u in l/2..l,normalScoreVector n τ A g u x
  let d (a:Fin (n+2)) (u:ℝ):=∫y,kernel n u x y*g y*projectedLineGap n A (e a) y∂τ
  obtain ⟨_,_,hNC⟩:=weak_score_time_continuous hn pair (L:=l) (half_pos hl) hx hg₂ (e 0)
  have hNi:Integrable (fun u=>normalScoreVector n τ A g u x) μ:=
    (hNC.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDi (a:Fin (n+2)):IntervalIntegrable (d a) volume (l/2) l:=
    actual_phase_angle_integrable_time hn pair (half_pos hl) hle hg₂
  let F:=D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)
  have hLine' (a:Fin (n+2)):‖lineComplement (e a) N‖^2≤F*((∫u in l/2..l,d a u)/l):=by
    have hR:=hLine hn Q hs ht htU hSmall hb hx z hz hgm hg (he a)
    rw [intervalIntegral.integral_of_le hle] at hR
    rw [show lineComplement (e a) N=∫u in Ioc (l/2) l,lineComplement (e a) (normalScoreVector n τ A g u x) from by
      unfold N;rw [intervalIntegral.integral_of_le hle,←(lineComplement (e a)).integral_comp_comm hNi] ]
    exact hR
  have hAvg (u:ℝ)(hu:u∈Ioc (l/2) l):
      (∑a,p₀ X a*d a u)=∫y,kernel n u x y*g y*roundNormalTraceAngle n A x y∂τ:=by
    have hInt (a:Fin (n+2)):Integrable (fun y=>kernel n u x y*g y*projectedLineGap n A (e a) y) τ:=by
      have hK:Continuous (kernel n u x):=(kernel_slice hn ((half_pos hl).trans hu.1) x).continuous
      have hG:=continuous_projectedLineGap pair.2.1.continuous (e a)
      obtain ⟨D',hD'⟩:=(isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn (hK.mul hG).continuousOn
      have hm:AEStronglyMeasurable (fun y=>kernel n u x y*g y*projectedLineGap n A (e a) y) τ:=
        (hK.measurable.aestronglyMeasurable.mul hgm).mul hG.measurable.aestronglyMeasurable
      apply Integrable.of_bound hm (D'*P)
      filter_upwards [pair.2.2.1.2.1,hgB] with y hy hyB
      rw [show kernel n u x y*g y*projectedLineGap n A (e a) y=
        (kernel n u x y*projectedLineGap n A (e a) y)*g y by ring,norm_mul,Real.norm_eq_abs (g y)]
      exact mul_le_mul (hD' y (by rw [Metric.mem_sphere,dist_zero_right];exact hy)) hyB (abs_nonneg _) (by
        have hy':0≤‖kernel n u x y*projectedLineGap n A (e a) y‖:=norm_nonneg _
        exact hy'.trans (hD' y (by rw [Metric.mem_sphere,dist_zero_right];exact hy)))
    simp only [d,←integral_const_mul]
    rw [←integral_finsetSum _ (fun a _=>(hInt a).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      change (∑a,p₀ X a*(kernel n u x y*g y*projectedLineGap n A (e a) y))=
        kernel n u x y*g y*roundNormalTraceAngle n A x y
      have eq : roundNormalTraceAngle n A x y = ∑a,p₀ X a*projectedLineGap n A (e a) y :=
        Comparison.exterior_avg (p₀ X) (ν X) hMass hMom y
      rw [eq,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a ha;ring
  change roundBivectorStressQuad n A x N≤F*((∫u in l/2..l,∫y,kernel n u x y*g y*roundNormalTraceAngle n A x y∂τ)/l)
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p₀ X) (ν X) hν hMass hMom]
  calc
    _≤∑a,p₀ X a*(F*((∫u in l/2..l,d a u)/l)):=Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hLine' a) (hp a)
    _=F*((∫u in l/2..l,∑a,p₀ X a*d a u)/l):=by
      rw [intervalIntegral.integral_finsetSum (fun a _=>(hDi a).const_mul _)]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a ha;ring
    _=_:=by
      congr 2
      rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hAvg)
end YauGap.Recovery
