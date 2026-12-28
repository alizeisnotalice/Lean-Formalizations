module
public import R552.ActualStationaritySign
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem reverseConjCoeff_eval_nonzero {n : ℕ} (a : CircleCoeff n) {z : ℂ} (hz : z≠0) :
    coeffEval (reverseConjCoeff a) z=z^n*conj (coeffEval a ((conj z)⁻¹)) := by
  unfold coeffEval reverseConjCoeff
  rw [map_sum,Finset.mul_sum,←(Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => conj (a i.rev)*z^(i:ℕ)))]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.revPerm_apply,Fin.rev_rev,map_mul,map_pow,map_inv₀,starRingEnd_self_apply]
  have hi' : (i.rev:ℕ)+(i:ℕ)=n := by simp [Fin.val_rev]; omega
  have hp : z^n=z^(i.rev:ℕ)*z^(i:ℕ) := by rw [←pow_add,hi']
  rw [hp,inv_pow]
  field_simp

theorem normalizedExtremizer_reverseConj (n : ℕ) (p : StrictExponent) :
    reverseConjCoeff (normalizedExtremizer n p)=normalizedExtremizer n p := by
  obtain ⟨hc,hr⟩ := actual_extremizer_real_palindromic n p
  funext i
  simp only [reverseConjCoeff,hr i,hc i]

theorem actual_extremizer_reciprocal_root {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : z≠0) (hroot : (coeffPolynomial (normalizedExtremizer n p)).IsRoot z) :
    (coeffPolynomial (normalizedExtremizer n p)).IsRoot ((conj z)⁻¹) := by
  unfold Polynomial.IsRoot at *
  rw [coeffPolynomial_eval] at *
  have he := reverseConjCoeff_eval_nonzero (normalizedExtremizer n p) hz
  rw [normalizedExtremizer_reverseConj,hroot] at he
  have h' : conj (coeffEval (normalizedExtremizer n p) ((conj z)⁻¹))=0 :=
    (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hz)
  simpa using congrArg conj h'

theorem actual_extremizer_zero_eval_of_degree_lt {n : ℕ} (p : StrictExponent)
    (hl : (coeffPolynomial (normalizedExtremizer n p)).natDegree<n) :
    (coeffPolynomial (normalizedExtremizer n p)).eval 0=0 := by
  let a := normalizedExtremizer n p
  have htop : a (Fin.last n)=0 := by
    rw [←coeffPolynomial_coeff a (Fin.last n)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hl
  have hr := (actual_extremizer_real_palindromic n p).2 (0:Fin (n+1))
  have hn0 : (0:Fin (n+1)).rev=Fin.last n := by ext; simp [Fin.val_rev]
  change a (0:Fin (n+1)).rev=a 0 at hr
  rw [hn0,htop] at hr
  rw [←Polynomial.coeff_zero_eq_eval_zero,←show ((0:Fin (n+1)):ℕ)=0 by rfl,coeffPolynomial_coeff]
  exact hr.symm

theorem two_distinct_root_factor {P : Polynomial ℂ} {z w : ℂ} (hzw : z≠w)
    (hz : P.IsRoot z) (hw : P.IsRoot w) : ∃ Q,P=(X-C z)*(X-C w)*Q := by
  obtain ⟨R,hR⟩ := (Polynomial.dvd_iff_isRoot).mpr hz
  have hR' : R.IsRoot w := by
    unfold Polynomial.IsRoot at *
    rw [hR,eval_mul,eval_sub,eval_X,eval_C] at hw
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hzw.symm)
  obtain ⟨Q,hQ⟩ := (Polynomial.dvd_iff_isRoot).mpr hR'
  exact ⟨Q,by rw [hR,hQ,mul_assoc]⟩

theorem reciprocal_distinct_of_nonunit {z : ℂ} (hz : z≠0) (h : ‖z‖≠1) :
    z≠(conj z)⁻¹ := by
  intro he
  have hh := congrArg norm he
  rw [norm_inv,Complex.norm_conj] at hh
  have H : ‖z‖*‖z‖=1 := by
    calc ‖z‖*‖z‖=‖z‖⁻¹*‖z‖ := congrArg (fun x : ℝ=>x*‖z‖) hh
      _=1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  apply h
  nlinarith [norm_nonneg z]

end R552
