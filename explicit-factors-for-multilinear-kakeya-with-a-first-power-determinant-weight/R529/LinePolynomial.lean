module

public import R529.RadialGeometry
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
namespace R529
open Set Filter Finset Polynomial Matrix
open scoped Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {n d:ℕ}

def lineCoordinatePoly (x v:Space n)(i:Fin n):ℝ[X]:=C (x i)+C (v i)*Polynomial.X

lemma lineCoordinatePoly_degree (x v:Space n)(i:Fin n):(lineCoordinatePoly x v i).natDegree≤1:=by
  unfold lineCoordinatePoly
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (v i) 1

lemma lineCoordinatePoly_eval (x v:Space n)(i:Fin n)(t:ℝ):
    (lineCoordinatePoly x v i).eval t=(x+t•v) i:=by
  simp only [lineCoordinatePoly,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def lineCoeffPoly (c:CoeffSpace n d)(x v:Space n):ℝ[X]:=
  ∑a:Mono n d,C (c a)*(∏ i:Fin n,(lineCoordinatePoly x v i)^monoExponent a i)

lemma lineCoeffPoly_degree (c:CoeffSpace n d)(x v:Space n):(lineCoeffPoly c x v).natDegree≤d:=by
  unfold lineCoeffPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply (Finset.sum_le_sum (g:=fun i:Fin n=>monoExponent a i) (fun i hi=>?_)).trans (monoExponent_sum_le a)
  exact (Polynomial.natDegree_pow_le_of_le _ (lineCoordinatePoly_degree x v i)).trans_eq (mul_one _)

lemma lineCoeffPoly_eval (c:CoeffSpace n d)(x v:Space n)(t:ℝ):
    (lineCoeffPoly c x v).eval t=inner ℝ c (evalVector n d (x+t•v)):=by
  unfold lineCoeffPoly
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    Polynomial.eval_pow,lineCoordinatePoly_eval,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    star_trivial,evalVector_apply,monomialValue]
  apply Finset.sum_congr rfl
  intro a ha
  ring

def signedLinePoly (A:RadialMatrix n d)(z:CoeffSpace n d)(x v:Space n):ℝ[X]:=
  lineCoeffPoly ((R450.matCLM A).adjoint z) x v

lemma signedLinePoly_degree (A:RadialMatrix n d)(z:CoeffSpace n d)(x v:Space n):
    (signedLinePoly A z x v).natDegree≤d:=lineCoeffPoly_degree _ _ _

lemma signedLinePoly_eval (A:RadialMatrix n d)(z:CoeffSpace n d)(x v:Space n)(t:ℝ):
    (signedLinePoly A z x v).eval t=inner ℝ z (transformedEval A (x+t•v)):=by
  rw [signedLinePoly,lineCoeffPoly_eval,ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma signedLinePoly_sign (A:RadialMatrix n d)(hA:IsUnit A)(z:CoeffSpace n d)(x v:Space n)(s t:ℝ):
    (signedLinePoly A z x v).eval s*(signedLinePoly A z x v).eval t<0 ↔
      inner ℝ z (radialEval A (x+s•v))*inner ℝ z (radialEval A (x+t•v))<0:=by
  simp only [signedLinePoly_eval,radialEval,real_inner_smul_right]
  have hS:0<‖transformedEval A (x+s•v)‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr (transformedEval_ne A hA _))
  have hT:0<‖transformedEval A (x+t•v)‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr (transformedEval_ne A hA _))
  rw [show (‖transformedEval A (x+s•v)‖⁻¹*inner ℝ z (transformedEval A (x+s•v)))*
    (‖transformedEval A (x+t•v)‖⁻¹*inner ℝ z (transformedEval A (x+t•v)))=
      (‖transformedEval A (x+s•v)‖⁻¹*‖transformedEval A (x+t•v)‖⁻¹)*
      (inner ℝ z (transformedEval A (x+s•v))*inner ℝ z (transformedEval A (x+t•v))) by ring]
  constructor
  · exact fun h=>mul_neg_of_pos_of_neg (mul_pos hS hT) h
  · intro h
    by_contra hn
    exact (not_lt_of_ge (mul_nonneg (mul_pos hS hT).le (le_of_not_gt hn))) h

def signChanges {N:ℕ}(p:ℝ[X])(t:Fin (N+1)→ℝ):Finset (Fin N):=
  Finset.univ.filter (fun i=>p.eval (t i.castSucc)*p.eval (t i.succ)<0)

lemma signChange_has_root (p:ℝ[X]){a b:ℝ}(hab:a<b)(h:p.eval a*p.eval b<0):
    ∃r∈Ioo a b,p.eval r=0:=by
  have hc:Continuous (fun x=>p.eval x):=p.continuous
  have hne1:p.eval a≠0:=fun he=>by rw [he,zero_mul] at h;exact (lt_irrefl _ h)
  have hne2:p.eval b≠0:=fun he=>by rw [he,mul_zero] at h;exact (lt_irrefl _ h)
  rcases mul_neg_iff.mp h with h1|h2
  · obtain ⟨r,hr,hval⟩:=intermediate_value_Icc' hab.le hc.continuousOn (show 0∈Icc (p.eval b) (p.eval a) from ⟨h1.2.le,h1.1.le⟩)
    refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,hval⟩
    · intro he;exact hne1 (he ▸ hval)
    · intro he;exact hne2 (he ▸ hval)
  · obtain ⟨r,hr,hval⟩:=intermediate_value_Icc hab.le hc.continuousOn (show 0∈Icc (p.eval a) (p.eval b) from ⟨h2.1.le,h2.2.le⟩)
    refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,hval⟩
    · intro he;exact hne1 (he ▸ hval)
    · intro he;exact hne2 (he ▸ hval)

/-- Distinct sign changes charge genuinely distinct roots on disjoint open
sample intervals. No exceptional sign convention is needed when an endpoint
evaluation vanishes, since the strict sign-change event excludes it. -/
theorem signChanges_card_le_degree {N:ℕ}(p:ℝ[X])(t:Fin (N+1)→ℝ)(ht:StrictMono t):
    (signChanges p t).card≤p.natDegree:=by
  classical
  by_cases hp:p=0
  · subst p;simp [signChanges]
  let S:=signChanges p t
  have hh(i:S):∃r∈Ioo (t i.val.castSucc) (t i.val.succ),p.eval r=0:=by
    apply signChange_has_root p (ht i.val.castSucc_lt_succ)
    exact (Finset.mem_filter.mp i.property).2
  choose r hr hzero using hh
  let f:S→↥p.roots.toFinset:=fun i=>⟨r i,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hzero i))⟩
  have hInj:Function.Injective f:=by
    intro i j he
    have hR:r i=r j:=congrArg Subtype.val he
    by_contra hne
    have hIJ:i.val≠j.val:=fun h=>hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hIJ with hij|hji
    · have hT:t i.val.succ≤t j.val.castSucc:=ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      linarith [(hr i).2,(hr j).1]
    · have hT:t j.val.succ≤t i.val.castSucc:=ht.monotone (Fin.succ_le_castSucc_iff.mpr hji)
      linarith [(hr j).2,(hr i).1]
  have H:=Fintype.card_le_of_injective f hInj
  simp only [Fintype.card_coe] at H
  exact H.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

end
end R529
