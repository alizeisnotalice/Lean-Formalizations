module
public import R587.ActualGroupAlgebraRepresentation
public import R587.ActualGroupBall
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ComplexOrder
open Set
variable {Γ Λ:Type*}[Group Γ][Group Λ][DecidableEq Γ][DecidableEq Λ]

theorem deltaIdentity_norm : ‖(deltaIdentity:GroupHilbert Γ)‖=1:=by
  simp [deltaIdentity]

theorem groupVectorTrace_add (A B:GroupOp Γ):
    groupVectorTrace (A+B)=groupVectorTrace A+groupVectorTrace B:=by
  simp [groupVectorTrace,inner_add_right]

theorem groupVectorTrace_sub (A B:GroupOp Γ):
    groupVectorTrace (A-B)=groupVectorTrace A-groupVectorTrace B:=by
  simp [groupVectorTrace,inner_sub_right]

theorem groupVectorTrace_real_smul (c:ℝ)(A:GroupOp Γ):
    groupVectorTrace (c•A)=(c:ℂ)*groupVectorTrace A:=by
  unfold groupVectorTrace
  rw [_root_.smul_apply]
  change ⟪(deltaIdentity:GroupHilbert Γ),(c:ℂ)•A deltaIdentity⟫_ℂ=_
  rw [inner_smul_right]

theorem groupVectorTrace_norm_le (A:GroupOp Γ):‖groupVectorTrace A‖≤‖A‖:=by
  unfold groupVectorTrace
  calc
    _≤‖(deltaIdentity:GroupHilbert Γ)‖*‖A deltaIdentity‖:=norm_inner_le_norm _ _
    _≤_:=by rw [deltaIdentity_norm,one_mul];simpa [deltaIdentity_norm] using A.le_opNorm deltaIdentity

theorem trace_polynomial_of_moments (A:GroupOp Γ)(B:GroupOp Λ)
    (hm:∀m:ℕ,groupVectorTrace (A^m)=groupVectorTrace (B^m))(P:Polynomial ℝ):
    groupVectorTrace (Polynomial.aeval A P)=groupVectorTrace (Polynomial.aeval B P):=by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>rw [map_add,map_add,groupVectorTrace_add,groupVectorTrace_add,hp,hq]
  | monomial m c=>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,←Algebra.smul_def,←Algebra.smul_def,
      groupVectorTrace_real_smul,groupVectorTrace_real_smul,hm]

/-- Two genuine compact selfadjoint spectral laws agree on every
continuous scalar function when all their real-polynomial moments
agree. The proof uses actual CFC uniform norm bounds and Weierstrass. -/
theorem trace_cfc_of_moments (A:GroupOp Γ)(B:GroupOp Λ)
    (hA:IsSelfAdjoint A)(hB:IsSelfAdjoint B)
    (hm:∀m:ℕ,groupVectorTrace (A^m)=groupVectorTrace (B^m))
    (f:ℝ→ℝ)(hf:Continuous f):
    groupVectorTrace (cfc f A)=groupVectorTrace (cfc f B):=by
  let R:= max ‖A‖ ‖B‖+1
  have ha:∀x∈spectrum ℝ A,x∈Icc (-R) R:=by
    intro x hx
    have H:=spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at H
    have H':‖A‖≤R:=by dsimp [R];linarith [le_max_left ‖A‖ ‖B‖]
    exact ⟨by linarith [H.1],H.2.trans H'⟩
  have hb:∀x∈spectrum ℝ B,x∈Icc (-R) R:=by
    intro x hx
    have H:=spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at H
    have H':‖B‖≤R:=by dsimp [R];linarith [le_max_right ‖A‖ ‖B‖]
    exact ⟨by linarith [H.1],H.2.trans H'⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP⟩:=exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn
    (ε/2) (by positivity)
  have ha' : ‖cfc P.eval A-cfc f A‖≤ε/2:=by
    rw [←cfc_sub P.eval f A P.continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le (by positivity)
    intro x hx
    simpa [Real.norm_eq_abs] using (hP x (ha x hx)).le
  have hb' : ‖cfc P.eval B-cfc f B‖≤ε/2:=by
    rw [←cfc_sub P.eval f B P.continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le (by positivity)
    intro x hx
    simpa [Real.norm_eq_abs] using (hP x (hb x hx)).le
  have he : groupVectorTrace (cfc P.eval A)=groupVectorTrace (cfc P.eval B):=by
    rw [cfc_polynomial P A hA,cfc_polynomial P B hB]
    exact trace_polynomial_of_moments A B hm P
  have h₁:‖groupVectorTrace (cfc P.eval A)-groupVectorTrace (cfc f A)‖≤ε/2:=by
    rw [←groupVectorTrace_sub]
    exact (groupVectorTrace_norm_le _).trans ha'
  have h₂:‖groupVectorTrace (cfc P.eval B)-groupVectorTrace (cfc f B)‖≤ε/2:=by
    rw [←groupVectorTrace_sub]
    exact (groupVectorTrace_norm_le _).trans hb'
  rw [he] at h₁
  have h₃:=norm_sub_le_norm_sub_add_norm_sub (groupVectorTrace (cfc f A)) (groupVectorTrace (cfc P.eval B))
    (groupVectorTrace (cfc f B))
  rw [norm_sub_rev] at h₁
  linarith

/-- Actual finite group-algebra tracial p-norm preserved by arbitrary
injective group homomorphism, every positive real p. No norm or moment
transfer premise is used. -/
theorem algebraPush_Lp (j:Γ→*Λ)(hj:Function.Injective j)
    (f:MonoidAlgebra ℂ Γ)(p:ℝ)(hp:0<p):
    groupTracialLp p (groupAlgebraRepresentation Λ (algebraPush j f))=
      groupTracialLp p (groupAlgebraRepresentation Γ f):=by
  unfold groupTracialLp
  have hA:IsSelfAdjoint (star (groupAlgebraRepresentation Λ (algebraPush j f))*
      groupAlgebraRepresentation Λ (algebraPush j f)):=by unfold IsSelfAdjoint; simp
  have hB:IsSelfAdjoint (star (groupAlgebraRepresentation Γ f)*
      groupAlgebraRepresentation Γ f):=by unfold IsSelfAdjoint; simp
  have he:=trace_cfc_of_moments _ _ hA hB (algebraPush_positive_moment j hj f)
    (fun x:ℝ=>Real.rpow x (p/2)) (Real.continuous_rpow_const (by positivity))
  rw [he]

end R587
