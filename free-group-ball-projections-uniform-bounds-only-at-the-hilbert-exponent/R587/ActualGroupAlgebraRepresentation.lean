module
public import R587.ActualGroupTrace
public import Mathlib.Algebra.MonoidAlgebra.Basic
@[expose] public section
noncomputable section
namespace R587
open scoped BigOperators ComplexOrder
open MonoidAlgebra
variable {Γ Λ:Type*}[Group Γ][Group Λ]

/-- Actual regular representation as a multiplicative linear map on
Mathlib's finite complex group algebra (not the pointwise Finsupp ring). -/
def leftRegularHom (Γ:Type*)[Group Γ]:Γ→*GroupOp Γ where
  toFun:=leftRegular
  map_one':=leftRegular_one
  map_mul':=leftRegular_mul

def groupAlgebraRepresentation (Γ:Type*)[Group Γ]:
    MonoidAlgebra ℂ Γ→ₐ[ℂ] GroupOp Γ:=
  MonoidAlgebra.lift ℂ (GroupOp Γ) Γ (leftRegularHom Γ)

theorem groupAlgebraRepresentation_eq (f:MonoidAlgebra ℂ Γ):
    groupAlgebraRepresentation Γ f=groupAlgebraOp f.coeff:=by
  rw [groupAlgebraRepresentation,MonoidAlgebra.lift_apply]
  rfl

theorem groupAlgebraRepresentation_mem (f:MonoidAlgebra ℂ Γ):
    groupAlgebraRepresentation Γ f∈groupVN Γ:=by
  rw [groupAlgebraRepresentation_eq]
  exact groupAlgebraOp_mem_groupVN _

theorem groupAlgebraRepresentation_injective [DecidableEq Γ]:
    Function.Injective (groupAlgebraRepresentation Γ):=by
  intro f g h
  rw [groupAlgebraRepresentation_eq,groupAlgebraRepresentation_eq] at h
  exact MonoidAlgebra.coeff_injective (groupAlgebraOp_injective h)

theorem groupAlgebraRepresentation_single (g:Γ)(c:ℂ):
    groupAlgebraRepresentation Γ (MonoidAlgebra.single g c)=c•leftRegular g:=by
  rw [groupAlgebraRepresentation,MonoidAlgebra.lift_single]
  rfl

/-- Explicit involution: inverse each group index and conjugate its
actual complex coefficient. -/
def algebraCoeffStar (f:MonoidAlgebra ℂ Γ):MonoidAlgebra ℂ Γ:=
  MonoidAlgebra.mapDomain (fun g=>g⁻¹) (MonoidAlgebra.map (starAddEquiv (R:=ℂ)).toAddMonoidHom f)

theorem algebraCoeffStar_single (g:Γ)(c:ℂ):
    algebraCoeffStar (MonoidAlgebra.single g c)=MonoidAlgebra.single g⁻¹ (star c):=by
  simp [algebraCoeffStar]

theorem algebraCoeffStar_add (f g:MonoidAlgebra ℂ Γ):
    algebraCoeffStar (f+g)=algebraCoeffStar f+algebraCoeffStar g:=by
  unfold algebraCoeffStar
  rw [MonoidAlgebra.map_add,MonoidAlgebra.mapDomain_add]

theorem algebraCoeffStar_smul (c:ℂ)(f:MonoidAlgebra ℂ Γ):
    algebraCoeffStar (c•f)=star c•algebraCoeffStar f:=by
  unfold algebraCoeffStar
  apply MonoidAlgebra.coeff_injective
  ext x
  simp only [MonoidAlgebra.coeff_mapDomain,MonoidAlgebra.coeff_map,MonoidAlgebra.coeff_smul]
  rw [←inv_inv x]
  rw [Finsupp.smul_apply,Finsupp.mapDomain_apply_of_injective (f:=fun g:Γ=>g⁻¹) inv_injective,
    Finsupp.mapDomain_apply_of_injective (f:=fun g:Γ=>g⁻¹) inv_injective]
  simp [star_smul]

theorem groupAlgebraRepresentation_star (f:MonoidAlgebra ℂ Γ):
    groupAlgebraRepresentation Γ (algebraCoeffStar f)=star (groupAlgebraRepresentation Γ f):=by
  induction f using MonoidAlgebra.induction_on with
  | of g=>
    change groupAlgebraRepresentation Γ (algebraCoeffStar (MonoidAlgebra.single g 1))=star (groupAlgebraRepresentation Γ (MonoidAlgebra.single g 1))
    rw [algebraCoeffStar_single,groupAlgebraRepresentation_single,
      groupAlgebraRepresentation_single,star_smul,leftRegular_star]
  | add f g hf hg=>rw [algebraCoeffStar_add,map_add,map_add,star_add,hf,hg]
  | smul c f hf=>rw [algebraCoeffStar_smul,map_smul,map_smul,star_smul,hf]

theorem groupAlgebraRepresentation_trace [DecidableEq Γ](f:MonoidAlgebra ℂ Γ):
    groupVectorTrace (groupAlgebraRepresentation Γ f)=f.coeff 1:=by
  rw [groupAlgebraRepresentation_eq,groupVectorTrace_groupAlgebra]

/-- True inclusion along an arbitrary group homomorphism on finite
Fourier support. -/
def algebraPush (j:Γ→*Λ):MonoidAlgebra ℂ Γ→ₐ[ℂ] MonoidAlgebra ℂ Λ:=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ j

theorem algebraPush_single (j:Γ→*Λ)(g:Γ)(c:ℂ):
    algebraPush j (MonoidAlgebra.single g c)=MonoidAlgebra.single (j g) c:=by
  simp [algebraPush]

theorem algebraPush_star (j:Γ→*Λ)(f:MonoidAlgebra ℂ Γ):
    algebraPush j (algebraCoeffStar f)=algebraCoeffStar (algebraPush j f):=by
  induction f using MonoidAlgebra.induction_on with
  | of g=>simp [MonoidAlgebra.of,algebraCoeffStar_single,algebraPush_single]
  | add f g hf hg=>rw [algebraCoeffStar_add,map_add,map_add,algebraCoeffStar_add,hf,hg]
  | smul c f hf=>rw [algebraCoeffStar_smul,map_smul,map_smul,algebraCoeffStar_smul,hf]

theorem algebraPush_trace [DecidableEq Γ][DecidableEq Λ] (j:Γ→*Λ)
    (hj:Function.Injective j)(f:MonoidAlgebra ℂ Γ):
    groupVectorTrace (groupAlgebraRepresentation Λ (algebraPush j f))=
      groupVectorTrace (groupAlgebraRepresentation Γ f):=by
  rw [groupAlgebraRepresentation_trace,groupAlgebraRepresentation_trace]
  change (Finsupp.mapDomain j f.coeff) 1=f.coeff 1
  rw [←map_one j,Finsupp.mapDomain_apply_of_injective hj]

/-- Every positive integer-power trace agrees, by the exact physical
representation and subgroup inclusion, even if the words change length. -/
theorem algebraPush_positive_moment [DecidableEq Γ][DecidableEq Λ]
    (j:Γ→*Λ)(hj:Function.Injective j)(f:MonoidAlgebra ℂ Γ)(m:ℕ):
    groupVectorTrace ((star (groupAlgebraRepresentation Λ (algebraPush j f))*
       groupAlgebraRepresentation Λ (algebraPush j f))^m)=
    groupVectorTrace ((star (groupAlgebraRepresentation Γ f)*groupAlgebraRepresentation Γ f)^m):=by
  simpa only [map_pow,map_mul,algebraPush_star,groupAlgebraRepresentation_star] using
    algebraPush_trace j hj ((algebraCoeffStar f*f)^m)

end R587
