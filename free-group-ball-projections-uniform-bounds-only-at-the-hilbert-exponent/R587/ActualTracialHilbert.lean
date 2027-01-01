module
public import R587.ActualTracialNormCore
public import Mathlib.Analysis.InnerProductSpace.Completion
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder ComplexInnerProductSpace
open UniformSpace Completion
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
local instance : Fact (1<(2:ℝ)):=⟨by norm_num⟩

/-- The canonical tracial L² scalar product on precisely the completed
p=2 norm, with the actual faithful normalized trace. -/
instance tracialHilbertCore (τ:ComplexTracialState A):
    InnerProductSpace ℂ (TracialNormedCore τ 2) where
  inner X Y:=τ.complexTrace (star (show A from X)*(show A from Y))
  norm_sq_eq_re_inner X:=by
    change (freeTracialNorm τ.realTrace (show A from X) 2)^2=(τ.complexTrace (star (show A from X)*(show A from X))).re
    rw [←Real.rpow_natCast,show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,freeTracialNorm_pos_power τ _ (by norm_num)]
    unfold freeMoment
    norm_num
    let x:A:=X
    change τ.realTrace (cfc (fun t:ℝ=>t) (star x*x))=(τ.complexTrace (star x*x)).re
    rw [cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self x),τ.re_eq]
  conj_inner_symm X Y:=by
    change star (τ.complexTrace (star (show A from Y)*(show A from X)))=τ.complexTrace (star (show A from X)*(show A from Y))
    rw [←τ.star_eq,star_mul,star_star]
  add_left X Y Z:=by
    change τ.complexTrace (star ((show A from X)+(show A from Y))*(show A from Z))=_
    rw [star_add,add_mul,map_add]
  smul_left X Y r:=by
    change τ.complexTrace (star (r•(show A from X))*(show A from Y))=_
    rw [star_smul,smul_mul_assoc,map_smul,smul_eq_mul]
    rfl

def ActualTracialHilbert (τ:ComplexTracialState A):Type _:=Completion (TracialNormedCore τ 2)

theorem tracialHilbert_inner_coe (τ:ComplexTracialState A)(X Y:A):
    ⟪ (show Completion (TracialNormedCore τ 2) from (show TracialNormedCore τ 2 from X)), 
        (show Completion (TracialNormedCore τ 2) from (show TracialNormedCore τ 2 from Y)) ⟫ =
       τ.complexTrace (star X*Y):=by
  let X' : TracialNormedCore τ 2 := X
  let Y' : TracialNormedCore τ 2 := Y
  change ⟪(X':Completion (TracialNormedCore τ 2)),(Y':Completion (TracialNormedCore τ 2))⟫=_
  rw [Completion.inner_coe]
  rfl

end R587
