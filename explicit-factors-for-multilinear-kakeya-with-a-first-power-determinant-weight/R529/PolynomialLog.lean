module

public import R529.LogInterval
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.BigOperators.Ring.Multiset

@[expose] public section
namespace R529
open Set MeasureTheory Filter Polynomial intervalIntegral
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

def rootPoly (a:ℂ) (l:Multiset ℂ):ℂ[X] := C a*(l.map (fun z=>X-C z)).prod

lemma rootPoly_zero (a:ℂ):rootPoly a 0=C a:=by simp [rootPoly]

lemma rootPoly_cons (a z:ℂ)(l:Multiset ℂ):
    rootPoly a (z::ₘl)=rootPoly a l*(X-C z):=by
  simp [rootPoly,mul_left_comm,mul_comm,mul_assoc]

/-- Every polynomial coefficient is bounded by the actual product of root
sizes, proved without a coefficient estimate axiom. -/
lemma rootPoly_coeff_bound (a:ℂ)(l:Multiset ℂ)(j:ℕ):
    ‖(rootPoly a l).coeff j‖≤‖a‖*(l.map (fun z=>1+‖z‖)).prod:=by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
      rw [rootPoly_zero]
      by_cases hj:j=0
      · subst j
        simp
      · simp [Polynomial.coeff_C,hj]
  | cons z l ih =>
      rw [rootPoly_cons,Multiset.map_cons,Multiset.prod_cons]
      have hnon:0≤‖a‖*(l.map (fun z=>1+‖z‖)).prod:=by
        apply mul_nonneg (norm_nonneg _)
        exact Multiset.prod_nonneg (by intro u hu;obtain ⟨w,hw,rfl⟩:=Multiset.mem_map.mp hu;positivity)
      cases j with
      | zero =>
          rw [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub,norm_neg,norm_mul]
          calc
            _≤(‖a‖*(l.map (fun z=>1+‖z‖)).prod)*‖z‖:=mul_le_mul_of_nonneg_right (ih 0) (norm_nonneg _)
            _≤‖a‖*((1+‖z‖)*(l.map (fun z=>1+‖z‖)).prod):=by nlinarith
      | succ j =>
          rw [coeff_mul_X_sub_C]
          calc
            _≤‖(rootPoly a l).coeff j‖+‖(rootPoly a l).coeff (j+1)*z‖:=norm_sub_le _ _
            _≤‖a‖*(l.map (fun z=>1+‖z‖)).prod+(‖a‖*(l.map (fun z=>1+‖z‖)).prod)*‖z‖:=by
              rw [norm_mul]
              exact add_le_add (ih _) (mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _))
            _=‖a‖*((1+‖z‖)*(l.map (fun z=>1+‖z‖)).prod):=by ring

lemma rootPoly_eval_ae_nonzero {a:ℂ}(ha:a≠0)(l:Multiset ℂ):
    ∀ᵐ t:ℝ ∂volume, (rootPoly a l).eval (t:ℂ)≠0:=by
  induction l using Multiset.induction_on with
  | empty => simp [rootPoly_zero,ha]
  | cons z l ih =>
      filter_upwards [ih,Measure.ae_ne (volume:Measure ℝ) z.re] with t ht hz
      rw [rootPoly_cons,eval_mul]
      simp only [eval_sub,eval_X,eval_C]
      apply mul_ne_zero ht
      apply sub_ne_zero.mpr
      intro he
      exact hz (by simpa using congrArg Complex.re he)

lemma rootPoly_log_mul_ae {a:ℂ}(ha:a≠0)(l:Multiset ℂ)(z:ℂ):
    (fun t:ℝ=>Real.log ‖(rootPoly a (z::ₘl)).eval (t:ℂ)‖) =ᵐ[volume]
      (fun t=>Real.log ‖(rootPoly a l).eval (t:ℂ)‖+Real.log ‖(t:ℂ)-z‖):=by
  filter_upwards [rootPoly_eval_ae_nonzero ha l,Measure.ae_ne (volume:Measure ℝ) z.re] with t ht hz
  rw [rootPoly_cons,eval_mul,eval_sub,eval_X,eval_C,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ht)]
  apply norm_ne_zero_iff.mpr
  intro he
  exact hz (by simpa using congrArg Complex.re (sub_eq_zero.mp he))

lemma rootPoly_log_integrable {a:ℂ}(ha:a≠0)(l:Multiset ℂ)(u v:ℝ):
    IntervalIntegrable (fun t:ℝ=>Real.log ‖(rootPoly a l).eval (t:ℂ)‖) volume u v:=by
  induction l using Multiset.induction_on with
  | empty => simp [rootPoly_zero,intervalIntegrable_const]
  | cons z l ih =>
      apply (intervalIntegrable_congr_ae (ae_restrict_of_ae (rootPoly_log_mul_ae ha l z))).mpr
      exact ih.add (complex_root_log_integrable u v z)

lemma rootPoly_log_integral {a:ℂ}(ha:a≠0)(l:Multiset ℂ)(u s:ℝ):
    (∫t in u..u+s,Real.log ‖(rootPoly a l).eval (t:ℂ)‖)=
      s*Real.log ‖a‖+(l.map (fun z=>∫t in u..u+s,Real.log ‖(t:ℂ)-z‖)).sum:=by
  induction l using Multiset.induction_on with
  | empty => simp [rootPoly_zero,intervalIntegral.integral_const]
  | cons z l ih =>
      have h:=rootPoly_log_mul_ae ha l z
      rw [intervalIntegral.integral_congr_ae (h.mono fun _ ht _=>ht)]
      rw [intervalIntegral.integral_add (rootPoly_log_integrable ha l u _) (complex_root_log_integrable u _ z),ih]
      simp only [Multiset.map_cons,Multiset.sum_cons]
      ring

lemma rootPoly_log_product_bound (a:ℂ)(ha:a≠0)(l:Multiset ℂ)(j:ℕ)
    (hj:(rootPoly a l).coeff j≠0):
    Real.log ‖(rootPoly a l).coeff j‖≤Real.log ‖a‖+(l.map (fun z=>Real.log (1+‖z‖))).sum:=by
  have H:=rootPoly_coeff_bound a l j
  have hlog:=Real.log_le_log (norm_pos_iff.mpr hj) H
  have he (l':Multiset ℂ):(l'.map (fun z=>1+‖z‖)).prod>0:=by
    induction l' using Multiset.induction_on with
    | empty => simp
    | cons z l ih => simp only [Multiset.map_cons,Multiset.prod_cons]; positivity
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) (he _).ne'] at hlog
  have hsum (l':Multiset ℂ):Real.log ((l'.map (fun z=>1+‖z‖)).prod)=(l'.map (fun z=>Real.log (1+‖z‖))).sum:=by
    induction l' using Multiset.induction_on with
    | empty => simp
    | cons z l ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
      rw [Real.log_mul (by positivity) (he _).ne',ih]
  rwa [hsum] at hlog

/-- Actual degree and coefficient-sensitive integral lower bound. -/
theorem complex_polynomial_log_bound (p:ℂ[X]) (j d:ℕ)(hp:p.coeff j≠0)(hd:p.natDegree≤d)
    {u s R:ℝ}(hs:0<s)(hR:0≤R)(hu:-R≤u)(hv:u+s≤R):
    IntervalIntegrable (fun t:ℝ=>Real.log ‖p.eval (t:ℂ)‖) volume u (u+s) ∧
    s*(Real.log ‖p.coeff j‖-(d:ℝ)*Real.log (6*Real.exp 2*(1+R+s)/s))≤
      ∫t in u..u+s,Real.log ‖p.eval (t:ℂ)‖:=by
  have hp0:p≠0:=fun h=>hp (by simp [h])
  have ha:p.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hp0
  have hsplit:=IsAlgClosed.splits p
  have he:p=rootPoly p.leadingCoeff p.roots:=hsplit.eq_prod_roots
  have hj:(rootPoly p.leadingCoeff p.roots).coeff j≠0:=by rw [←he];exact hp
  have hcoef:=rootPoly_log_product_bound p.leadingCoeff ha p.roots j hj
  rw [←he] at hcoef
  let K:=Real.log (6*Real.exp 2*(1+R+s)/s)
  have hK:0≤K:=by
    apply Real.log_nonneg
    apply (le_div_iff₀ hs).mpr
    have hE:1≤Real.exp 2:=Real.one_le_exp (by norm_num)
    nlinarith
  have hSum (l:Multiset ℂ):
      s*((l.map (fun z=>Real.log (1+‖z‖))).sum-(l.card:ℝ)*K)≤
        (l.map (fun z=>∫t in u..u+s,Real.log ‖(t:ℂ)-z‖)).sum:=by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons z l ih =>
      have hz:=complex_root_log_coeff hs hR hu hv z
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      change s*(Real.log (1+‖z‖)-K)≤_ at hz
      linarith
  have hCard:(p.roots.card:ℝ)≤d:=by exact_mod_cast hsplit.natDegree_eq_card_roots ▸ hd
  have hm := rootPoly_log_integral ha p.roots u s
  rw [←he] at hm
  refine ⟨?_,?_⟩
  · rw [he]
    exact rootPoly_log_integrable ha p.roots u _
  · rw [hm]
    change s*(Real.log ‖p.coeff j‖-(d:ℝ)*K)≤_
    have hb:=hSum p.roots
    nlinarith [mul_le_mul_of_nonneg_left hcoef hs.le,mul_le_mul_of_nonneg_right hCard hK,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCard hK) hs.le]

end
end R529
