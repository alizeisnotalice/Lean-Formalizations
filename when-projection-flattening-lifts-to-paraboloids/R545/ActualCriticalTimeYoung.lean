module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_holder_three_weights {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f g h:X→ℝ≥0∞)(hf:Measurable f)(hg:Measurable g)(hh:Measurable h)
    {a b c:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hs:a+b+c=1):
    (∫⁻x,f x^a*g x^b*h x^c∂μ)≤
      (∫⁻x,f x∂μ)^a*(∫⁻x,g x∂μ)^b*(∫⁻x,h x∂μ)^c:=by
  let u:=b+c
  have hu:0<u:=by dsimp[u];positivity
  have h1:(1/a).HolderConjugate (1/u):=by
    rw[Real.holderConjugate_iff]
    constructor
    · exact (one_lt_div ha).2 (by dsimp[u] at hu;linarith)
    · rw[one_div,one_div,inv_inv,inv_inv]
      dsimp[u];linarith
  have h2:(u/b).HolderConjugate (u/c):=by
    rw[Real.holderConjugate_iff]
    constructor
    · exact (one_lt_div hb).2 (by dsimp[u];linarith)
    · rw[inv_div,inv_div,←add_div]
      dsimp[u];exact div_self (by linarith)
  have H1:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ h1
    (hf.pow_const a).aemeasurable ((hg.pow_const b).mul (hh.pow_const c)).aemeasurable
  have H2:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2
    (hg.pow_const (b/u)).aemeasurable (hh.pow_const (c/u)).aemeasurable
  have hA:a*(1/a)=1:=by field_simp
  have hB:b*(1/u)=b/u:=by ring
  have hC:c*(1/u)=c/u:=by ring
  simp only [Pi.mul_apply,←ENNReal.rpow_mul,ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/u),
    hA,ENNReal.rpow_one,hB,hC,one_div,inv_inv] at H1
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hu.le),←ENNReal.rpow_mul,
    mul_inv_cancel₀ ha.ne',ENNReal.rpow_one,←div_eq_mul_inv] at H1
  have hB2:(b/u)*(u/b)=1:=by field_simp
  have hC2:(c/u)*(u/c)=1:=by field_simp
  simp only[Pi.mul_apply,←ENNReal.rpow_mul,hB2,hC2,ENNReal.rpow_one,one_div,inv_div] at H2
  have hB3:b/u*u=b:=by field_simp
  have hC3:c/u*u=c:=by field_simp
  calc
    _≤(∫⁻x,f x∂μ)^a*(∫⁻x,g x^(b/u)*h x^(c/u)∂μ)^u:=by simpa only[mul_assoc] using H1
    _≤(∫⁻x,f x∂μ)^a*((∫⁻x,g x∂μ)^(b/u)*(∫⁻x,h x∂μ)^(c/u))^u:=
      mul_le_mul_right (ENNReal.rpow_le_rpow H2 hu.le) _
    _=_:=by rw[ENNReal.mul_rpow_of_nonneg _ _ hu.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,hB3,hC3,mul_assoc]

/-- Exact positive time convolution pairing at the critical conjugate
exponents. It is derived directly by two Hölder applications and product
Haar translation, so no assumption of Young or interpolation is needed. -/
theorem actual_critical_time_Young (f k:ℝ→ℝ≥0∞)(hf:Measurable f)(hk:Measurable k)
    {q:ℝ}(hq:2<q):
    (∫⁻p:ℝ×ℝ,f p.1*f p.2*k (p.1-p.2)∂(volume.prod volume))≤
      (∫⁻t,f t^(q/(q-1)))^(2*(q-1)/q)*(∫⁻t,k t^(q/2))^(2/q):=by
  letI : (volume : Measure ℝ).IsNegInvariant := ⟨by
    change Measure.map (fun x:ℝ=>-x) volume=volume
    simpa using Real.map_volume_mul_left (show (-1:ℝ)≠0 by norm_num)⟩
  let r:=q/(q-1)
  let s:=q/2
  let a:=1-2/q
  let b:=1/q
  let F:=fun t=>f t^r
  let K:=fun t=>k t^s
  have hq0:0<q:=by linarith
  have ha:0<a:=by dsimp[a];exact sub_pos.mpr ((div_lt_iff₀ hq0).2 (by linarith))
  have hb:0<b:=by dsimp[b];positivity
  have hsum:a+b+b=1:=by dsimp[a,b];ring
  have hF:Measurable F:=hf.pow_const _
  have hK:Measurable K:=hk.pow_const _
  let U:=fun p:ℝ×ℝ=>F p.1*F p.2
  let V:=fun p:ℝ×ℝ=>F p.1*K (p.1-p.2)
  let W:=fun p:ℝ×ℝ=>F p.2*K (p.1-p.2)
  have hU:Measurable U:=(hF.comp measurable_fst).mul (hF.comp measurable_snd)
  have hV:Measurable V:=(hF.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))
  have hW:Measurable W:=(hF.comp measurable_snd).mul (hK.comp (measurable_fst.sub measurable_snd))
  have hR:r*(a+b)=1:=by dsimp[r,a,b];field_simp[show q-1≠0 by linarith];ring
  have hS:s*(b+b)=1:=by dsimp[s,b];field_simp <;> ring
  have hPoint(p:ℝ×ℝ):f p.1*f p.2*k (p.1-p.2)=U p^a*V p^b*W p^b:=by
    dsimp[U,V,W]
    simp only[ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le]
    rw[show (F p.1^a*F p.2^a)*(F p.1^b*K (p.1-p.2)^b)*(F p.2^b*K (p.1-p.2)^b)=
      (F p.1^a*F p.1^b)*(F p.2^a*F p.2^b)*(K (p.1-p.2)^b*K (p.1-p.2)^b) by ac_rfl,
      ←ENNReal.rpow_add_of_nonneg a b ha.le hb.le,←ENNReal.rpow_add_of_nonneg a b ha.le hb.le,
      ←ENNReal.rpow_add_of_nonneg b b hb.le hb.le]
    dsimp[F,K]
    rw[←ENNReal.rpow_mul,hR,ENNReal.rpow_one,←ENNReal.rpow_mul,hR,ENNReal.rpow_one,
      ←ENNReal.rpow_mul,hS,ENNReal.rpow_one]
  have hIU:(∫⁻p,U p∂(volume.prod volume))=(∫⁻t,F t)*(∫⁻t,F t):=
    lintegral_prod_mul hF.aemeasurable hF.aemeasurable
  have hIV:(∫⁻p,V p∂(volume.prod volume))=(∫⁻t,F t)*(∫⁻t,K t):=by
    rw[lintegral_prod _ hV.aemeasurable]
    have hInner(t:ℝ):(∫⁻u,V (t,u))=F t*(∫⁻u,K u):=by
      change (∫⁻u,F t*K (t-u))=_
      have hm:AEMeasurable (fun u:ℝ=>K (t-u)) volume:=(hK.comp (measurable_const.sub measurable_id)).aemeasurable
      rw[lintegral_const_mul'' _ hm,lintegral_sub_left_eq_self K t]
    simp_rw [hInner]
    exact lintegral_mul_const'' _ hF.aemeasurable
  have hIW:(∫⁻p,W p∂(volume.prod volume))=(∫⁻t,F t)*(∫⁻t,K t):=by
    rw[lintegral_prod_symm' _ hW]
    have hInner(t:ℝ):(∫⁻u,W (u,t))=F t*(∫⁻u,K u):=by
      change (∫⁻u,F t*K (u-t))=_
      have hm:AEMeasurable (fun u:ℝ=>K (u-t)) volume:=(hK.comp (measurable_id.sub measurable_const)).aemeasurable
      rw[lintegral_const_mul'' _ hm,lintegral_sub_right_eq_self K t]
    simp_rw [hInner]
    exact lintegral_mul_const'' _ hF.aemeasurable
  simp_rw[hPoint]
  refine (actual_holder_three_weights (volume.prod volume) U V W hU hV hW ha hb hb hsum).trans_eq ?_
  rw[hIU,hIV,hIW]
  let A:=∫⁻t,F t
  let B:=∫⁻t,K t
  change (A*A)^a*(A*B)^b*(A*B)^b=A^(2*(q-1)/q)*B^(2/q)
  simp_rw[ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le]
  rw[show (A^a*A^a)*(A^b*B^b)*(A^b*B^b)=(A^a*A^b)*(A^a*A^b)*(B^b*B^b) by ac_rfl]
  simp only [←ENNReal.rpow_add_of_nonneg a b ha.le hb.le,
    ←ENNReal.rpow_add_of_nonneg b b hb.le hb.le,
    ←ENNReal.rpow_add_of_nonneg (a+b) (a+b) (by positivity) (by positivity)]
  congr 2 <;> dsimp[a,b] <;> field_simp [hq0.ne'] <;> ring

end
end R545.Actual
