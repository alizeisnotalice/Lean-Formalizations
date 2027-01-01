module
public import R587.OriginalScopeVNBasics
public import R587.OriginalScopeProbabilityVocabulary
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
section Concrete
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
def NormalTracialState (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M)):Prop:=
  ∀C:ℝ,Continuous (fun a:{a:H →WOT[ℂ] H//a.toCLM∈M ∧ ‖a.toCLM‖≤C}=>
    τ.complexTrace ⟨a.val.toCLM,a.property.1⟩)

end Concrete
section Orthogonal
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}
def orthogonalCircleField (X:ι→H)(r:ι→ℤ)(z:Circle):H:=∑'i,circleMode (r i) z•X i

end Orthogonal
-- These named proof-only facts are shared by both independent declarations.
def originalScopeFactTwo : Fact (1≤(2:ℝ)):=⟨by norm_num⟩
def originalScopeFactTwoENNReal : Fact (1≤ENNReal.ofReal (2:ℝ)):=⟨by norm_num⟩
def originalScopeFactTwoENNRealLiteral : Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩
section Core
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
abbrev Core2 (τ:ComplexTracialState A):=TracialDataCore τ 2
theorem core2_square (τ:ComplexTracialState A)(X:A):
    ‖(show Core2 τ from X)‖^2=τ.realTrace (star X*X):=by
  change (freeTracialNorm τ.realTrace X 2)^2=_
  unfold freeTracialNorm freeMoment
  norm_num
  rw [cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self X)]
  rw [←Real.rpow_natCast,←Real.rpow_mul (τ.realTrace.nonneg (star_mul_self_nonneg X))]
  norm_num

/-- Real shared low-level constructor conditional on the norm core;
it never proves or assumes the actualTracialDataCore target itself. -/
def originalScopeCore2InnerFrom (τ:ComplexTracialState A)
    (hcore:NormedSpace.Core ℂ (Core2 τ)):
    letI : NormedAddCommGroup (Core2 τ):=NormedAddCommGroup.ofCore hcore
    InnerProductSpace ℂ (Core2 τ):=by
  letI : NormedAddCommGroup (Core2 τ):=NormedAddCommGroup.ofCore hcore
  letI : NormedSpace ℂ (Core2 τ):=NormedSpace.ofCore hcore
  exact
    { inner:=fun X Y=>τ.complexTrace (star (show A from X)*(show A from Y))
      norm_sq_eq_re_inner:=fun X=>by
        let x:A:=X
        change ‖(show Core2 τ from x)‖^2=(τ.complexTrace (star x*x)).re
        exact (core2_square τ x).trans (τ.re_eq _).symm
      conj_inner_symm:=fun X Y=>by
        change star (τ.complexTrace (star (show A from Y)*(show A from X)))=
          τ.complexTrace (star (show A from X)*(show A from Y))
        rw [←τ.star_eq,star_mul,star_star]
      add_left:=fun X Y Z=>by
        change τ.complexTrace (star ((show A from X)+(show A from Y))*(show A from Z))=_
        rw [star_add,add_mul,map_add]
      smul_left:=fun X Y r=>by
        change τ.complexTrace (star (r•(show A from X))*(show A from Y))=_
        rw [star_smul,smul_mul_assoc,map_smul,smul_eq_mul]
        rfl }
end Core
end R587
