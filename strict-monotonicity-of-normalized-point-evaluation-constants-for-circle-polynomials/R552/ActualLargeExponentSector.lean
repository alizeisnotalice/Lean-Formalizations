module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal

def FourthCone (z : ℂ) : Prop := 0≤z.re ∧ z.im≤0 ∧ -z.im≤z.re
def StrictFourthCone (z : ℂ) : Prop := 0<z.re ∧ z.im≤0 ∧ -z.im<z.re

theorem fourthCone_add {a b : ℂ} (ha : FourthCone a) (hb : FourthCone b) :
    FourthCone (a+b) := by
  unfold FourthCone at *
  simp only [Complex.add_re,Complex.add_im]
  constructor
  · linarith [ha.1,hb.1]
  · constructor <;> linarith [ha.2.1,hb.2.1,ha.2.2,hb.2.2]

theorem fourthCone_pos_real_add {a : ℂ} (ha : FourthCone a) {b : ℝ} (hb : 0<b) :
    StrictFourthCone ((b:ℂ)+a) := by
  unfold StrictFourthCone FourthCone at *
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
  exact ⟨by linarith [ha.1],ha.2.1,by linarith [ha.2.2]⟩

theorem fourthCone_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X→ℂ)
    (hf : Integrable f μ) (hc : ∀ᵐ x ∂μ,FourthCone (f x)) : FourthCone (∫ x,f x ∂μ) := by
  unfold FourthCone
  change 0≤RCLike.re (∫ x,f x ∂μ) ∧ RCLike.im (∫ x,f x ∂μ)≤0 ∧ -RCLike.im (∫ x,f x ∂μ)≤RCLike.re (∫ x,f x ∂μ)
  rw [←integral_re hf,←integral_im hf]
  refine ⟨integral_nonneg_of_ae (hc.mono fun x hx => hx.1),
    integral_nonpos_of_ae (hc.mono fun x hx => hx.2.1),?_⟩
  rw [←integral_neg]
  exact integral_mono_ae hf.im.neg hf.re (hc.mono fun x hx => hx.2.2)

theorem strictFourthCone_product {a b : ℂ} (ha : StrictFourthCone a) (hb : StrictFourthCone b) :
    0<(a*b).re ∧ (a*b).im≤0 := by
  unfold StrictFourthCone at *
  rw [Complex.mul_re,Complex.mul_im]
  have hh : (-a.im)*(-b.im)<a.re*b.re := by
    exact (mul_le_mul_of_nonneg_right ha.2.2.le (neg_nonneg.mpr hb.2.1)).trans_lt
      (mul_lt_mul_of_pos_left hb.2.2 ha.1)
  exact ⟨by nlinarith,add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.1.le hb.2.1)
      (mul_nonpos_of_nonpos_of_nonneg ha.2.1 hb.1.le)⟩

theorem strictFourthCone_ratio_real_positive {a c d : ℂ}
    (ha : StrictFourthCone a) (hc : StrictFourthCone c) (hd : StrictFourthCone d) :
    0<(a*c/d^2).re := by
  have hprod := strictFourthCone_product ha hc
  have hdprod := strictFourthCone_product hd hd
  have hnum : 0<((a*c)*conj (d^2)).re := by
    rw [pow_two,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    exact sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg hprod.2 (neg_nonneg.mpr hdprod.2))
      (mul_pos hprod.1 hdprod.1))
  have hdn : d^2≠0 := pow_ne_zero _ (fun h => by have H:=hd.1; rw [h,Complex.zero_re] at H; exact lt_irrefl _ H)
  have H : a*c/d^2=((a*c)*conj (d^2))/((Complex.normSq (d^2):ℝ):ℂ) := by
    rw [←Complex.mul_conj]
    have hconj : conj (d^2)≠0 := fun h => hdn (by simpa using congrArg conj h)
    rw [←div_mul_div_comm,div_self hconj,mul_one]
  rw [H,Complex.div_ofReal_re]
  exact div_pos hnum (Complex.normSq_pos.mpr hdn)

theorem positive_real_over_upper_cone {x : ℝ} (hx : 0<x) {z : ℂ}
    (hzr : 0<z.re) (hzi : 0≤z.im) (hzi' : z.im<z.re) :
    StrictFourthCone ((x:ℂ)/z) := by
  have hz0 : z≠0 := fun h => by simp [h] at hzr
  have hpos : 0<Complex.normSq z := Complex.normSq_pos.mpr hz0
  unfold StrictFourthCone
  rw [Complex.div_re,Complex.div_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,zero_sub]
  refine ⟨div_pos (mul_pos hx hzr) hpos,
    neg_nonpos.mpr (div_nonneg (mul_nonneg hx.le hzi) hpos.le),?_⟩
  rw [neg_neg]
  exact (div_lt_div_iff_of_pos_right hpos).mpr (mul_lt_mul_of_pos_left hzi' hx)

/-- Algebraic last step of the large-p comparison, after actual kernel mixture
and actual inverse-square sine sector have been established. -/
theorem actual_large_exponent_sector_receiver {lam R : ℝ} (hlam : 0<lam) (hR : R<1)
    {W C : ℂ} (hW : FourthCone W) (hC : StrictFourthCone C) :
    0<((((lam*(1-R):ℝ):ℂ)+W)*C/(((lam:ℂ)+W)^2)).re := by
  exact strictFourthCone_ratio_real_positive
    (fourthCone_pos_real_add hW (mul_pos hlam (sub_pos.mpr hR)))
    hC (fourthCone_pos_real_add hW hlam)

end R552
