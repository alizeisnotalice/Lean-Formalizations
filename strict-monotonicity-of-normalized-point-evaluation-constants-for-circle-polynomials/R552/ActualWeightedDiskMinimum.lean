module
public import R552.ActualWeightedDiskChange
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskWeightedMinimum (n : ℕ) (p r : ℝ) : ℝ :=
  ((1-r^2)*pointEvaluation n p (r:ℂ))⁻¹

theorem mobiusPolynomial_inverse_normalized {n : ℕ} {r : ℝ} (hr0 : 0<r) (hr1 : r<1)
    {A : Polynomial ℂ} (hA : A.natDegree≤n) (hA0 : A.eval 0=1) :
    ∃ P : Polynomial ℂ,P.natDegree≤n ∧ P.eval (r:ℂ)=1 ∧
      ∀ z : ℂ,‖z‖≤1→(mobiusPolynomial n r P).eval z=A.eval z := by
  let P := C ((1-(r:ℂ)^2)^n)⁻¹ * mobiusPolynomial n r A
  have hd : (1-(r:ℂ)^2)≠0 := by exact_mod_cast (show (1-r^2:ℝ)≠0 by nlinarith)
  have hP : P.natDegree≤n := by
    have hC : (C ((1-(r:ℂ)^2)^n)⁻¹).natDegree≤0 := by rw [natDegree_C]
    have H:=natDegree_mul_le_of_le hC (mobiusPolynomial_degree n r A)
    simpa only [P,zero_add] using H
  have hPr : P.eval (r:ℂ)=1 := by
    unfold P
    rw [eval_mul,eval_C,mobiusPolynomial_eval hA]
    · have he : diskMobius r (r:ℂ)=0 := by simp [diskMobius]
      rw [he,hA0,mul_one,←pow_two,inv_mul_cancel₀ (pow_ne_zero _ hd)]
    · convert hd using 1 <;> ring
  refine ⟨P,hP,hPr,fun z hz => ?_⟩
  have hden := diskMobius_den_ne hr0 hr1 hz
  have hden' := diskMobius_den_ne hr0 hr1 (diskMobius_norm_le hr0 hr1 hz)
  rw [mobiusPolynomial_eval hP hden]
  unfold P
  rw [eval_mul,eval_C,mobiusPolynomial_eval hA hden',diskMobius_involution hr0 hr1 hz,
    diskMobius_den_identity hr0 hr1 hz,div_pow]
  field_simp [hden,hd]

theorem diskWeightedMinimum_actual_attained {n : ℕ} {p r : ℝ} (hp : 0<p)
    (hr0 : 0<r) (hr1 : r<1) :
    ∃ A : Polynomial ℂ,A.natDegree≤n ∧ A.eval 0=1 ∧
      diskWeightedObjective n p r A=diskWeightedMinimum n p r ∧
      ∀ B : Polynomial ℂ,B.natDegree≤n→B.eval 0=1→diskWeightedObjective n p r A≤diskWeightedObjective n p r B := by
  obtain ⟨a,ha,hm,hmin⟩ := pointMinimum_attained (n:=n) hp (r:ℂ)
  let P := coeffPolynomial a
  let A := mobiusPolynomial n r P
  have hP : P.natDegree≤n := coeffPolynomial_degree a
  have hPr : P.eval (r:ℂ)=1 := (coeffPolynomial_eval _ _).trans ha
  have hA : diskWeightedObjective n p r A=diskWeightedMinimum n p r := by
    rw [weightedObjective_mobius hp hr0 hr1 P hP,←coeffMoment_eq_boundaryMoment,hm]
    simp [pointMinimum,diskWeightedMinimum,div_eq_mul_inv,mul_inv_rev,mul_comm]
  refine ⟨A,mobiusPolynomial_degree n r P,(mobiusPolynomial_zero hP r).trans hPr,hA,?_⟩
  intro B hBd hB0
  obtain ⟨Q,hQ,hQr,hQB⟩ := mobiusPolynomial_inverse_normalized hr0 hr1 hBd hB0
  let b : CircleCoeff n := fun i => Q.coeff i
  have hQb : coeffPolynomial b=Q := coeffPolynomial_recover Q hQ
  have hb : coeffEval b (r:ℂ)=1 := by rw [←coeffPolynomial_eval,hQb,hQr]
  have hM := hmin b hb
  have he : diskWeightedObjective n p r B=diskWeightedObjective n p r (mobiusPolynomial n r Q) := by
    unfold diskWeightedObjective
    apply integral_congr_ae
    filter_upwards with t
    rw [hQB _ (Circle.norm_coe _).le]
  rw [he,weightedObjective_mobius hp hr0 hr1 Q hQ,weightedObjective_mobius hp hr0 hr1 P hP]
  rw [←hQb,←coeffMoment_eq_boundaryMoment,←coeffMoment_eq_boundaryMoment]
  exact div_le_div_of_nonneg_right hM (by nlinarith)

end R552
