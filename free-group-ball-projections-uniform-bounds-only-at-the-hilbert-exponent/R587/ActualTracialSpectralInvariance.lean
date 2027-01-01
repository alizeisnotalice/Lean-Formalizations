module
public import R587.ActualTracialOne
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem tracial_polynomial_of_moments (τ:ComplexTracialState A)(D E:A)
    (h:∀m:ℕ,τ.complexTrace (D^m)=τ.complexTrace (E^m))(P:Polynomial ℝ):
    τ.complexTrace (Polynomial.aeval D P)=τ.complexTrace (Polynomial.aeval E P):=by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial m c=>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,←Algebra.smul_def,←Algebra.smul_def]
    change τ.complexTrace ((c:ℂ)•D^m)=τ.complexTrace ((c:ℂ)•E^m)
    rw [map_smul,map_smul,h]

theorem tracial_cfc_of_moments (τ:ComplexTracialState A)(D E:A)
    (hD:IsSelfAdjoint D)(hE:IsSelfAdjoint E)
    (h:∀m:ℕ,τ.complexTrace (D^m)=τ.complexTrace (E^m))(f:ℝ→ℝ)(hf:Continuous f):
    τ.complexTrace (cfc f D)=τ.complexTrace (cfc f E):=by
  let R:=max ‖D‖ ‖E‖+1
  have hs:∀X:A,‖X‖≤R→∀x∈spectrum ℝ X,x∈Icc (-R) R:=by
    intro X hX x hx
    have H:=spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at H
    exact ⟨by linarith [H.1],H.2.trans hX⟩
  have hD' :=hs D (by dsimp [R];linarith [le_max_left ‖D‖ ‖E‖])
  have hE' :=hs E (by dsimp [R];linarith [le_max_right ‖D‖ ‖E‖])
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η:=ε/(2*(‖τ.complexTrace‖+1))
  have hη:0<η:=by unfold η;positivity
  obtain ⟨P,hP⟩:=exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn η hη
  have hApprox:∀X:A,IsSelfAdjoint X→(∀x∈spectrum ℝ X,x∈Icc (-R) R)→‖cfc P.eval X-cfc f X‖≤η:=by
    intro X hX hX'
    rw [←cfc_sub P.eval f X P.continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le hη.le
    intro x hx
    simpa [Real.norm_eq_abs] using (hP x (hX' x hx)).le
  have he:τ.complexTrace (cfc P.eval D)=τ.complexTrace (cfc P.eval E):=by
    rw [cfc_polynomial P D hD,cfc_polynomial P E hE]
    exact tracial_polynomial_of_moments τ D E h P
  have h₁:‖τ.complexTrace (cfc P.eval D)-τ.complexTrace (cfc f D)‖≤‖τ.complexTrace‖*η:=by
    rw [←map_sub]
    exact (τ.complexTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hApprox D hD hD') (norm_nonneg _))
  have h₂:‖τ.complexTrace (cfc P.eval E)-τ.complexTrace (cfc f E)‖≤‖τ.complexTrace‖*η:=by
    rw [←map_sub]
    exact (τ.complexTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hApprox E hE hE') (norm_nonneg _))
  rw [he,norm_sub_rev] at h₁
  have H:=norm_sub_le_norm_sub_add_norm_sub (τ.complexTrace (cfc f D)) (τ.complexTrace (cfc P.eval E)) (τ.complexTrace (cfc f E))
  have hTot:2*‖τ.complexTrace‖*η≤ε:=by
    unfold η
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by positivity:0<2*(‖τ.complexTrace‖+1))).mpr (by nlinarith [mul_nonneg hε.le (norm_nonneg τ.complexTrace)])
  linarith

theorem tracial_cfc_star_mul (τ:ComplexTracialState A)(X:A)(f:ℝ→ℝ)(hf:Continuous f):
    τ.complexTrace (cfc f (star X*X))=τ.complexTrace (cfc f (X*star X)):=by
  apply tracial_cfc_of_moments τ _ _ (IsSelfAdjoint.star_mul_self X) (IsSelfAdjoint.mul_star_self X) _ f hf
  intro m
  cases m with
  | zero=>simp
  | succ m=>
    have he:∀j:ℕ,X*(star X*X)^j=(X*star X)^j*X:=by
      intro j;induction j with
      | zero=>simp
      | succ j ih=>rw [pow_succ,pow_succ,←mul_assoc,ih];noncomm_ring
    rw [pow_succ,pow_succ,←mul_assoc _ (star X),τ.tracial _ X]
    rw [←mul_assoc,he,mul_assoc]

theorem freeTracialNorm_star (τ:ComplexTracialState A)(X:A){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace (star X) p=freeTracialNorm τ.realTrace X p:=by
  unfold freeTracialNorm freeMoment
  simp only [star_star,←τ.re_eq]
  rw [tracial_cfc_star_mul τ X (fun t:ℝ=>t^(p/2)) (Real.continuous_rpow_const (by positivity))]

theorem tracialNorm_mul_unitary (τ:ComplexTracialState A)(X:A)(u:unitary A){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace (X*(u:A)) p=freeTracialNorm τ.realTrace X p:=by
  unfold freeTracialNorm freeMoment
  simp only [←τ.re_eq]
  rw [tracial_cfc_star_mul τ (X*(u:A)) (fun t:ℝ=>t^(p/2)) (Real.continuous_rpow_const (by positivity))]
  rw [star_mul,mul_assoc X,←mul_assoc (u:A),show (u:A)*star (u:A)=1 from u.property.2,one_mul]
  rw [←tracial_cfc_star_mul τ X (fun t:ℝ=>t^(p/2)) (Real.continuous_rpow_const (by positivity))]

theorem tracialNorm_unitary_mul (τ:ComplexTracialState A)(X:A)(u:unitary A){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace ((u:A)*X) p=freeTracialNorm τ.realTrace X p:=by
  unfold freeTracialNorm freeMoment
  rw [star_mul,mul_assoc (star X),←mul_assoc (star (u:A)),show star (u:A)*(u:A)=1 from u.property.1,one_mul]

end R587
