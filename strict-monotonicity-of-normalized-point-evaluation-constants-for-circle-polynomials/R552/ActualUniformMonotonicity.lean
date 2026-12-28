module
public import R552.ActualUniformModel
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

theorem uniformRadiusR_exponent_strict {p q ρ : ℝ} (hp : 0<p) (hpq : p<q)
    (hρ0 : 0<ρ) (hρ1 : ρ<1) : uniformRadiusR q ρ<uniformRadiusR p ρ := by
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  let h := uniformWeight p
  let f := uniformWeight (q-p)
  let g := uniformPoisson ρ
  have hfpos : 0<q-p := sub_pos.mpr hpq
  have hh : Continuous h := uniformWeight_continuous hp
  have hf : Continuous f := uniformWeight_continuous hfpos
  have hg : Continuous g := uniformPoisson_continuous hρ0 hρ1
  have h0 (x : CirclePoint) : 0≤h x := Real.rpow_nonneg (uniformChord_nonnegative _) _
  have hopp (x y : CirclePoint) : (f x-f y)*(g x-g y)≤0 := by
    rcases le_total (uniformChord x) (uniformChord y) with hxy|hyx
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) hxy hfpos.le))
        (sub_nonneg.mpr (uniformPoisson_antitone_chord hρ0 hρ1 hxy))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) hyx hfpos.le))
        (sub_nonpos.mpr (uniformPoisson_antitone_chord hρ0 hρ1 hyx))
  let x : CirclePoint := ↑(Real.pi/3)
  let y : CirclePoint := ↑Real.pi
  have hxy : uniformChord x<uniformChord y := by rw [uniformChord_half,uniformChord_one]; norm_num
  have hstrict : ∃ x y,0<h x ∧ 0<h y ∧ (f x-f y)*(g x-g y)<0 := by
    refine ⟨x,y,?_,?_,mul_neg_of_neg_of_pos
      (sub_neg.mpr (Real.rpow_lt_rpow (uniformChord_nonnegative _) hxy hfpos))
      (sub_pos.mpr (uniformPoisson_strict_antitone_chord hρ0 hρ1 hxy))⟩
    · unfold h uniformWeight
      rw [uniformChord_half]
      positivity
    · unfold h uniformWeight
      rw [uniformChord_one,Real.one_rpow]
      positivity
  have H := actual_weighted_covariance_strict_negative (μ:=circleProbability) h f g hh hf hg h0 hopp hstrict
  have he (x : CirclePoint) : h x*f x=uniformWeight q x := by
    rw [←uniformWeight_mul hp hfpos]
    congr 1
    ring
  simp_rw [←mul_assoc,he] at H
  unfold uniformRadiusR
  exact (div_lt_div_iff₀ (uniformMoment_positive (hp.trans hpq)) (uniformMoment_positive hp)).mpr (by
    unfold uniformMoment
    simpa [h,g,mul_comm] using H)

theorem uniformPoisson_ratio_chord_strict {ρ σ : ℝ} (hσ : 0<σ) (hsρ : σ<ρ) (hρ : ρ<1)
    {x y : CirclePoint} (hxy : uniformChord x<uniformChord y) :
    uniformPoisson σ x/uniformPoisson ρ x < uniformPoisson σ y/uniformPoisson ρ y := by
  have hρ0 := hσ.trans hsρ
  have hs1 := hsρ.trans hρ
  let a := uniformChord x
  let b := uniformChord y
  have hA : a^2<b^2 := by
    exact (sq_lt_sq' (show -uniformChord y<uniformChord x by linarith [uniformChord_nonnegative x,uniformChord_nonnegative y])
      hxy)
  have hden (t : ℝ) (ht0 : 0<t) (ht1 : t<1) (c : ℝ) : 0<(1-t)^2+4*t*c^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  rw [uniformPoisson_formula hσ,uniformPoisson_formula hρ0,uniformPoisson_formula hσ,uniformPoisson_formula hρ0]
  have hbase : (ρ-σ)*(1-ρ*σ)>0 := mul_pos (sub_pos.mpr hsρ) (by nlinarith)
  have hprod := mul_pos (sub_pos.mpr hA) hbase
  have he : ((1-ρ)^2+4*ρ*a^2)*((1-σ)^2+4*σ*b^2)<
      ((1-ρ)^2+4*ρ*b^2)*((1-σ)^2+4*σ*a^2) := by
    nlinarith
  have hcommon : 0<(1-σ^2)/(1-ρ^2) := div_pos (by nlinarith) (by nlinarith)
  change ((1-σ^2)/((1-σ)^2+4*σ*a^2))/((1-ρ^2)/((1-ρ)^2+4*ρ*a^2))<
    ((1-σ^2)/((1-σ)^2+4*σ*b^2))/((1-ρ^2)/((1-ρ)^2+4*ρ*b^2))
  have heq (c : ℝ) : ((1-σ^2)/((1-σ)^2+4*σ*c^2))/((1-ρ^2)/((1-ρ)^2+4*ρ*c^2))=
      ((1-σ^2)/(1-ρ^2))*(((1-ρ)^2+4*ρ*c^2)/((1-σ)^2+4*σ*c^2)) := by
    field_simp [(hden σ hσ hs1 c).ne',(hden ρ hρ0 hρ c).ne',show (1-ρ^2:ℝ)≠0 by nlinarith]
  rw [heq,heq]
  exact mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (hden σ hσ hs1 _) (hden σ hσ hs1 _)).mpr he) hcommon

theorem uniformPoisson_ratio_chord_mono {ρ σ : ℝ} (hσ : 0<σ) (hsρ : σ<ρ) (hρ : ρ<1)
    {x y : CirclePoint} (hxy : uniformChord x≤uniformChord y) :
    uniformPoisson σ x/uniformPoisson ρ x ≤ uniformPoisson σ y/uniformPoisson ρ y := by
  rcases lt_or_eq_of_le hxy with hlt|he
  · exact (uniformPoisson_ratio_chord_strict hσ hsρ hρ hlt).le
  · rw [uniformPoisson_formula hσ,uniformPoisson_formula (hσ.trans hsρ),
      uniformPoisson_formula hσ,uniformPoisson_formula (hσ.trans hsρ),he]

theorem uniformRadiusR_radius_strict {p ρ σ : ℝ} (hp : 0<p)
    (hσ : 0<σ) (hsρ : σ<ρ) (hρ : ρ<1) : uniformRadiusR p ρ<uniformRadiusR p σ := by
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hρ0 := hσ.trans hsρ
  have hs1 := hsρ.trans hρ
  let h := uniformPoisson ρ
  let f := uniformWeight p
  let g (x : CirclePoint) := uniformPoisson σ x/uniformPoisson ρ x
  have hh : Continuous h := uniformPoisson_continuous hρ0 hρ
  have hf : Continuous f := uniformWeight_continuous hp
  have hg : Continuous g := (uniformPoisson_continuous hσ hs1).div hh fun x => (uniformPoisson_positive hρ0 hρ x).ne'
  have h0 (x : CirclePoint) : 0≤h x := (uniformPoisson_positive hρ0 hρ x).le
  have hco (x y : CirclePoint) : 0≤(f x-f y)*(g x-g y) := by
    rcases le_total (uniformChord x) (uniformChord y) with hxy|hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) hxy hp.le))
        (sub_nonpos.mpr (uniformPoisson_ratio_chord_mono hσ hsρ hρ hxy))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (uniformChord_nonnegative _) hyx hp.le))
        (sub_nonneg.mpr (uniformPoisson_ratio_chord_mono hσ hsρ hρ hyx))
  let x : CirclePoint := ↑(Real.pi/3)
  let y : CirclePoint := ↑Real.pi
  have hxy : uniformChord x<uniformChord y := by rw [uniformChord_half,uniformChord_one]; norm_num
  have hstrict : ∃ x y,0<h x ∧ 0<h y ∧ 0<(f x-f y)*(g x-g y) :=
    ⟨x,y,uniformPoisson_positive hρ0 hρ x,uniformPoisson_positive hρ0 hρ y,
      mul_pos_of_neg_of_neg
        (sub_neg.mpr (Real.rpow_lt_rpow (uniformChord_nonnegative _) hxy hp))
        (sub_neg.mpr (uniformPoisson_ratio_chord_strict hσ hsρ hρ hxy))⟩
  have H := actual_weighted_covariance_strict_positive (μ:=circleProbability) h f g hh hf hg h0 hco hstrict
  have he (x : CirclePoint) : h x*g x=uniformPoisson σ x := by
    unfold h g
    field_simp [(uniformPoisson_positive hρ0 hρ x).ne']
  have he' (x : CirclePoint) : h x*(f x*g x)=f x*uniformPoisson σ x := by rw [←he]; ring
  simp_rw [he,he'] at H
  rw [show (∫ x,h x ∂circleProbability)=1 from uniformPoisson_integral_one hρ0 hρ,
      uniformPoisson_integral_one hσ hs1,mul_one,one_mul] at H
  unfold uniformRadiusR
  exact div_lt_div_of_pos_right (by simpa [h,f,mul_comm] using H) (uniformMoment_positive hp)

theorem uniformHeightR_height_strict {p x y : ℝ} (hp : 0<p) (hx : 0<x) (hxy : x<y) :
    uniformHeightR p x<uniformHeightR p y := by
  unfold uniformHeightR
  apply uniformRadiusR_radius_strict hp (Real.exp_pos _)
  · apply Real.exp_lt_exp.mpr
    nlinarith [Real.pi_pos]
  · rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

end R552
