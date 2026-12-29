module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- Actual quadratic Schur estimate for arbitrary L² tests (not just
bounded tests), with separately established row and column bounds. -/
theorem annular_schur_lintegral {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[SFinite μ](K:X×X→ℝ≥0∞)(hK:Measurable K)
    (v:X→ℝ≥0∞)(hv:Measurable v)(B:ℝ≥0∞)
    (hr:∀x,∫⁻y,K (x,y)∂μ≤B)(hc:∀y,∫⁻x,K (x,y)∂μ≤B):
    ∫⁻p,K p*v p.1*v p.2∂(μ.prod μ)≤B*∫⁻x,v x^2∂μ:=by
  have hPoint:∀p:X×X,K p*v p.1*v p.2≤
      (K p*v p.1^2+K p*v p.2^2)/2:=by
    intro p
    have h: v p.1*v p.2+v p.1*v p.2≤v p.1^2+v p.2^2:=by
      by_cases hp:v p.1=⊤
      · rw[hp,pow_two];simp
      by_cases hq:v p.2=⊤
      · rw[hq,pow_two];simp
      apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hp hq,ENNReal.mul_ne_top hp hq⟩)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hp,ENNReal.pow_ne_top hq⟩)).mp
      rw[ENNReal.toReal_add (ENNReal.mul_ne_top hp hq) (ENNReal.mul_ne_top hp hq),ENNReal.toReal_mul,
        ENNReal.toReal_add (ENNReal.pow_ne_top hp) (ENNReal.pow_ne_top hq),ENNReal.toReal_pow,ENNReal.toReal_pow]
      nlinarith [sq_nonneg ((v p.1).toReal-(v p.2).toReal)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2:ℝ≥0∞)≠0)) (Or.inl (by norm_num : (2:ℝ≥0∞)≠⊤))).mpr
    rw[←one_add_one_eq_two,mul_add,mul_one]
    simp_rw[mul_assoc]
    rw[←mul_add]
    simpa only [mul_add] using mul_le_mul_right h (K p)
  have hF:Measurable (fun p:X×X=>K p*v p.1^2):=hK.mul ((hv.comp measurable_fst).pow_const _)
  have hG:Measurable (fun p:X×X=>K p*v p.2^2):=hK.mul ((hv.comp measurable_snd).pow_const _)
  have h1:∫⁻p,K p*v p.1^2∂(μ.prod μ)≤B*∫⁻x,v x^2∂μ:=by
    rw[lintegral_prod _ hF.aemeasurable]
    calc
      _≤∫⁻x,B*v x^2∂μ:=by
        apply lintegral_mono
        intro x
        change (∫⁻y,K (x,y)*v x^2∂μ)≤B*v x^2
        have hm:Measurable (fun y=>K (x,y)):=hK.comp (measurable_const.prodMk measurable_id)
        rw[lintegral_mul_const'' _ hm.aemeasurable]
        exact mul_le_mul_left (hr x) _
      _=_:=by rw[lintegral_const_mul'' _ (hv.pow_const _).aemeasurable]
  have h2:∫⁻p,K p*v p.2^2∂(μ.prod μ)≤B*∫⁻x,v x^2∂μ:=by
    rw[lintegral_prod_symm _ hG.aemeasurable]
    calc
      _≤∫⁻x,B*v x^2∂μ:=by
        apply lintegral_mono
        intro x
        change (∫⁻y,K (y,x)*v x^2∂μ)≤B*v x^2
        have hm:Measurable (fun y=>K (y,x)):=hK.comp (measurable_id.prodMk measurable_const)
        rw[lintegral_mul_const'' _ hm.aemeasurable]
        exact mul_le_mul_left (hc x) _
      _=_:=by rw[lintegral_const_mul'' _ (hv.pow_const _).aemeasurable]
  calc
    _≤∫⁻p,(K p*v p.1^2+K p*v p.2^2)/2∂(μ.prod μ):=lintegral_mono hPoint
    _=((∫⁻p,K p*v p.1^2∂(μ.prod μ))+(∫⁻p,K p*v p.2^2∂(μ.prod μ)))/2:=by
      simp_rw[div_eq_mul_inv]
      have hFG:Measurable (fun p:X×X=>K p*v p.1^2+K p*v p.2^2):=hF.add hG
      rw[lintegral_mul_const'' _ hFG.aemeasurable,lintegral_add_left hF]
    _≤_:=by
      apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num : (2:ℝ≥0∞)≠0)) (Or.inl (by norm_num : (2:ℝ≥0∞)≠⊤))).mpr
      rw[mul_two]
      exact add_le_add h1 h2

end
end R532
