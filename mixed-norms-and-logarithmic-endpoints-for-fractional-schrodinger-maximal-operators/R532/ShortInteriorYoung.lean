module
public import R532.ShortInteriorYoungAux
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorConvolution (K f:ℝ→ℝ≥0∞)(x:ℝ):ℝ≥0∞:=∫⁻y,K (x-y)*f y

theorem shortInteriorConvolution_measurable {K f:ℝ→ℝ≥0∞}(hK:Measurable K)(hf:Measurable f):
    Measurable (shortInteriorConvolution K f):=
  Measurable.lintegral_prod_right' (ν:=volume) ((hK.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul (hf.comp measurable_snd))

theorem shortInteriorConvolution_point {K f:ℝ→ℝ≥0∞}(hK:Measurable K)(hf:Measurable f)
    {p q r:ℝ}(hp:0<p)(hq:1<q)(hr:0<r)(hpq:p≤q)(hrq:r≤q)
    (hs:1/p+1/r=1+1/q)(x:ℝ):
    (shortInteriorConvolution K f x)^q≤
      (∫⁻y,f y^p)^(q/p-1)*(∫⁻y,K y^r)^(q/r-1)*
        (∫⁻y,(f y)^p*(K (x-y))^r):=by
  have hq0:0<q:=by linarith
  let a:=1/p-1/q
  let b:=1/r-1/q
  let c:=1/q
  have ha:0≤a:=sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  have hb:0≤b:=sub_nonneg.mpr (one_div_le_one_div_of_le hr hrq)
  have hc:0≤c:=by unfold c;positivity
  have hAb:0<a+b:=by
    have H:1/q<1:=(div_lt_one hq0).2 hq
    unfold a b;linarith only [hs,H]
  have hSum:a+b+c=1:=by unfold a b c;linarith only [hs]
  let F:=fun y:ℝ=>(f y)^p
  let G:=fun y:ℝ=>(K (x-y))^r
  have hF:Measurable F:=hf.pow_const _
  have hG:Measurable G:=(hK.comp (by fun_prop)).pow_const _
  have H:=shortInterior_holder_three volume hF hG (hF.mul hG) ha hb hc hAb hSum
  have hE:∀y:ℝ,F y^a*G y^b*(F y*G y)^c=K (x-y)*f y:=by
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc]
    calc
      _=(F y^a*F y^c)*(G y^b*G y^c):=by ac_rfl
      _=F y^(a+c)*G y^(b+c):=by rw [ENNReal.rpow_add_of_nonneg _ _ ha hc,ENNReal.rpow_add_of_nonneg _ _ hb hc]
      _=K (x-y)*f y:=by
        unfold F G a b c
        rw [sub_add_cancel,sub_add_cancel,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
          show p*(1/p)=1 by field_simp,show r*(1/r)=1 by field_simp,ENNReal.rpow_one,ENNReal.rpow_one,mul_comm]
  change (∫⁻y,F y^a*G y^b*(F y*G y)^c)≤_ at H
  simp_rw [hE] at H
  have HH:=ENNReal.rpow_le_rpow H hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul] at HH
  have h1:a*q=q/p-1:=by unfold a;field_simp <;> ring
  have h2:b*q=q/r-1:=by unfold b;field_simp <;> ring
  have h3:c*q=1:=by unfold c;field_simp
  rw [h1,h2,h3,ENNReal.rpow_one] at HH
  have hTrans:(∫⁻y,G y)=∫⁻y,K y^r:=((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp (hK.pow_const _)
  rw [hTrans] at HH
  exact HH

theorem shortInteriorConvolution_young {K f:ℝ→ℝ≥0∞}(hK:Measurable K)(hf:Measurable f)
    {p q r:ℝ}(hp:0<p)(hq:1<q)(hr:0<r)(hpq:p≤q)(hrq:r≤q)
    (hs:1/p+1/r=1+1/q):
    (∫⁻x,shortInteriorConvolution K f x ^ q)≤
      (∫⁻x,f x^p)^(q/p)*(∫⁻x,K x^r)^(q/r):=by
  let A:=∫⁻y,f y^p
  let B:=∫⁻y,K y^r
  let H:=fun z:ℝ×ℝ=>f z.2^p*(K (z.1-z.2))^r
  have hH:Measurable H:=((hf.comp measurable_snd).pow_const _).mul ((hK.comp (by fun_prop)).pow_const _)
  have hInner:Measurable (fun x:ℝ=>∫⁻y,H (x,y)):=Measurable.lintegral_prod_right' hH
  have hIntegral:(∫⁻x,∫⁻y,H (x,y))=A*B:=by
    rw [lintegral_lintegral_swap hH.aemeasurable]
    have hRow:∀y:ℝ,(∫⁻x,H (x,y))=f y^p*B:=by
      intro y
      change (∫⁻x,f y^p*K (x-y)^r)=_
      have hm:Measurable (fun x:ℝ=>K (x-y)^r):=(hK.comp (by fun_prop:Measurable (fun x:ℝ=>x-y))).pow_const r
      rw [lintegral_const_mul _ hm]
      have ht:MeasurePreserving (fun x:ℝ=>x-y) volume volume:=by
        simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-y)
      rw [ht.lintegral_comp (hK.pow_const _)]
    simp_rw [hRow]
    exact lintegral_mul_const B (hf.pow_const p)
  calc
    _≤∫⁻x,A^(q/p-1)*B^(q/r-1)*(∫⁻y,H (x,y)):=lintegral_mono (shortInteriorConvolution_point hK hf hp hq hr hpq hrq hs)
    _=A^(q/p-1)*B^(q/r-1)*(A*B):=by rw [lintegral_const_mul _ hInner,hIntegral]
    _=(A^(q/p-1)*A)*(B^(q/r-1)*B):=by ac_rfl
    _=A^(q/p)*B^(q/r):=by
      have hA:0≤q/p-1:=by rw [sub_nonneg,le_div_iff₀ hp];simpa using hpq
      have hB:0≤q/r-1:=by rw [sub_nonneg,le_div_iff₀ hr];simpa using hrq
      nth_rw 2 [←ENNReal.rpow_one A]
      nth_rw 2 [←ENNReal.rpow_one B]
      rw [←ENNReal.rpow_add_of_nonneg _ _ hA (by norm_num),←ENNReal.rpow_add_of_nonneg _ _ hB (by norm_num),sub_add_cancel,sub_add_cancel]

end
end R532
