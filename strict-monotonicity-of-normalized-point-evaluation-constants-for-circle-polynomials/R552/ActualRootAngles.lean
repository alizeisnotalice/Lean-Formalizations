module
public import R552.ActualToothEndpointHeight
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def rootAngle (s : ℂ) : ℝ := if s.arg<0 then s.arg+2*Real.pi else s.arg

theorem rootAngle_arg_ne_zero {s : ℂ} (hs : ‖s‖=1) (h1 : s≠1) : s.arg≠0 := by
  intro h
  have H := Complex.norm_mul_exp_arg_mul_I s
  rw [hs,Complex.ofReal_one,one_mul,h,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at H
  exact h1 H.symm

theorem actual_rootAngle_bounds {s : ℂ} (hs : ‖s‖=1) (h1 : s≠1) : 0<rootAngle s ∧ rootAngle s<2*Real.pi := by
  unfold rootAngle
  by_cases h : s.arg<0
  · rw [if_pos h]; constructor <;> linarith [Complex.neg_pi_lt_arg s,Real.pi_pos]
  · rw [if_neg h]; constructor
    · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (rootAngle_arg_ne_zero hs h1))
    · linarith [Complex.arg_le_pi s,Real.pi_pos]

theorem actual_rootAngle_exp {s : ℂ} (hs : ‖s‖=1) : periodicExp (rootAngle s:ℂ)=s := by
  have H := Complex.norm_mul_exp_arg_mul_I s
  rw [hs,Complex.ofReal_one,one_mul] at H
  change periodicExp ((s.arg:ℝ):ℂ)=s at H
  unfold rootAngle
  by_cases h : s.arg<0
  · rw [if_pos h,Complex.ofReal_add,periodicExp_period,H]
  · rw [if_neg h,H]

theorem actual_rootAngle_conj {s : ℂ} (hs : ‖s‖=1) (h1 : s≠1) :
    rootAngle (conj s)+rootAngle s=2*Real.pi := by
  have h0 := rootAngle_arg_ne_zero hs h1
  unfold rootAngle
  rw [Complex.arg_conj]
  by_cases hπ : s.arg=Real.pi
  · simp [hπ,show ¬Real.pi<0 by linarith [Real.pi_pos]]; ring
  · rw [if_neg hπ]
    by_cases h : s.arg<0
    · simp [h,show ¬0<s.arg by linarith]
    · have hp : 0<s.arg := lt_of_le_of_ne (le_of_not_gt h) h0.symm
      simp [h,neg_neg_of_pos hp]

theorem actual_root_conj_mem {n : ℕ} (p : StrictExponent) {s : ℂ}
    (h : s∈(extremalPolynomial n p).roots.toFinset) : conj s∈(extremalPolynomial n p).roots.toFinset := by
  let a := normalizedExtremizer n p
  have ha : conjCoeff a=a := by funext i; exact (actual_extremizer_real_palindromic n p).1 i
  have hroot := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp (by simpa using h)
  have he : coeffEval a s=0 := by rw [←coeffPolynomial_eval]; exact hroot
  have hh := conjCoeff_eval a s
  rw [ha,he] at hh
  have hg : coeffEval a (conj s)=0 := by
    have H := congrArg conj hh
    simpa using H.symm
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr
  change (coeffPolynomial a).eval (conj s)=0
  rw [coeffPolynomial_eval,hg]

theorem actual_rootAngles_sum {n : ℕ} (p : StrictExponent) :
    (∑ s∈(extremalPolynomial n p).roots.toFinset,rootAngle s)=(n:ℝ)*Real.pi := by
  classical
  let S := (extremalPolynomial n p).roots.toFinset
  have hcard : S.card=n := by
    rw [show S=(extremalPolynomial n p).roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  have hconj (s : ℂ) (hs : s∈S) : conj s∈S := actual_root_conj_mem p hs
  have he : (∑ s∈S,rootAngle (conj s))=∑ s∈S,rootAngle s := by
    apply Finset.sum_bij (fun s _ => conj s) hconj
    · intro a ha b hb h
      simpa using congrArg conj h
    · intro t ht
      exact ⟨conj t,hconj t ht,Complex.conj_conj _⟩
    · intro s hs; rfl
  have hsum : (∑ s∈S,(rootAngle (conj s)+rootAngle s))=(∑ _s∈S,(2*Real.pi)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have H := actual_extremal_root_property p (by simpa [S] using hs)
    exact actual_rootAngle_conj H.1 H.2
  rw [Finset.sum_add_distrib,he,Finset.sum_const,hcard,nsmul_eq_mul] at hsum
  change (∑ s∈S,rootAngle s)=(n:ℝ)*Real.pi
  linarith

end R552
