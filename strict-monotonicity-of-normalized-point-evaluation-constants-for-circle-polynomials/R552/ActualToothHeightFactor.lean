module
public import R552.ActualNormalizedToothMap
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem nonnegative_finset_prod_rpow {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    (ha : ∀ t∈S,0≤a t) (p : ℝ) : (∏ t∈S,a t)^p=∏ t∈S,a t^p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.prod_insert ht,Finset.prod_insert ht,Real.mul_rpow (ha t (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg fun u hu => ha u (Finset.mem_insert_of_mem hu)),ih (fun u hu => ha u (Finset.mem_insert_of_mem hu))]

theorem actual_norm_rootFactor {w s : ℂ} (hs : ‖s‖=1) : ‖1-w/s‖=‖w-s‖ := by
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hs; norm_num at hs
  rw [show 1-w/s=(s-w)/s by field_simp, norm_div,hs,div_one,norm_sub_rev]

theorem actual_extremal_product_norm {n : ℕ} (p : StrictExponent) (w : ℂ) :
    (∏ s∈(extremalPolynomial n p).roots.toFinset,‖1-w/s‖^(p:ℝ))=
      ‖(extremalPolynomial n p).eval w‖^(p:ℝ)*toothDenominatorProduct n p := by
  let S := (extremalPolynomial n p).roots.toFinset
  have he (s : ℂ) (hs : s∈S) : ‖1-w/s‖=‖w-s‖ := actual_norm_rootFactor
    (actual_extremal_root_property p (by simpa [S] using hs)).1
  have h := congrArg norm (actual_extremal_root_product n p w)
  rw [norm_prod] at h
  have h' : ‖(extremalPolynomial n p).eval w‖=(∏ s∈S,‖w-s‖)/(∏ s∈S,‖1-s‖) := by
    simp only [norm_div] at h
    rw [Finset.prod_div_distrib] at h
    exact h
  have hden : (∏ s∈S,‖1-s‖)≠0 := Finset.prod_ne_zero_iff.mpr fun s hs =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (actual_extremal_root_property p (by simpa [S] using hs)).2.symm)
  have hnormprod : ‖(extremalPolynomial n p).eval w‖*(∏ s∈S,‖1-s‖)=∏ s∈S,‖w-s‖ := (eq_div_iff hden).mp h'
  change (∏ s∈S,‖1-w/s‖^(p:ℝ))=‖(extremalPolynomial n p).eval w‖^(p:ℝ)*∏ s∈S,‖1-s‖^(p:ℝ)
  rw [Finset.prod_congr rfl (fun s hs => congrArg (fun t : ℝ => t^(p:ℝ)) (he s hs)),
    ←nonnegative_finset_prod_rpow S (fun s => ‖w-s‖) (fun _ _ => norm_nonneg _) _,
    ←hnormprod,Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _),
    nonnegative_finset_prod_rpow S (fun s => ‖1-s‖) (fun _ _ => norm_nonneg _) _]

def toothHeightRatio (n : ℕ) (p : StrictExponent) (w : ℂ) : ℝ :=
  ‖1-w‖^2*‖(extremalPolynomial n p).eval w‖^(p:ℝ)/(2*circleMinimum n p*‖diskToothHerglotz n p w‖)

theorem actual_toothHeightRatio_eq {n : ℕ} (p : StrictExponent) (w : ℂ) :
    toothEffectiveMagnitude n p w/toothNormalization n p=toothHeightRatio n p w := by
  unfold toothEffectiveMagnitude toothNormalization toothHeightRatio
  rw [actual_extremal_product_norm p w]
  have hden := (toothDenominatorProduct_pos n p).ne'
  by_cases hH : ‖diskToothHerglotz n p w‖=0
  · simp [hH]
  · have hM : circleMinimum n p≠0 := (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).ne'
    field_simp [hden,hH,hM]

theorem actual_toothHeightRatio_pos {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    0<toothHeightRatio n p w := by
  rw [←actual_toothHeightRatio_eq]
  exact div_pos (toothEffectiveMagnitude_pos p hw) (toothNormalization_pos n p)

theorem actualToothMap_im' {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    (actualToothMap n p z).im=(1+(n:ℝ)*p/2)*z.im+Real.log (toothHeightRatio n p (periodicExp z)) := by
  rw [actualToothMap_im p hz,actual_toothHeightRatio_eq]

end R552
