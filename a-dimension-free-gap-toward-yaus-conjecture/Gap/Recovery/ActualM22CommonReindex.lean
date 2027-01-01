module
public import Gap.Recovery.ActualM22CapProfile
public import Gap.Geometry.CommonGradientLawM6
public import Gap.Endpoint.CommonPhysicalM18
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Function
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}(X:CommonPhysicalSources hn p pair s ι)

abbrev CommonLabel := ℕ×(ℕ×Bool)

/-- Every original finite component family is relabeled injectively; all
physical component functions, weights, and the nonlinear moving scale are
literally unchanged after the finite sum reindexing. -/
structure CommonM22Reindex where
  embedding : {i//i∈X.indices} ↪ CommonLabel
  source : CommonPhysicalSources hn p pair s CommonLabel
  index_eq : source.indices=X.indices.attach.map embedding
  c_eq : ∀ i:{i//i∈X.indices},source.c (embedding i)=X.c i.val
  component_eq : ∀ i:{i//i∈X.indices},source.component (embedding i)=X.component i.val
  U_eq : source.U=X.U

theorem exists_common_M22_reindex : Nonempty (CommonM22Reindex X):=by
  classical
  obtain ⟨i,hi,hni⟩:=X.nontrivial
  letI : Nonempty {j//j∈X.indices}:=⟨⟨i,hi⟩⟩
  let E: {j//j∈X.indices} ≃ Fin (Fintype.card {j//j∈X.indices}):=Fintype.equivFin _
  let e : {j//j∈X.indices} ↪ CommonLabel :=
    ⟨fun j=>((E j).val,(0,false)),fun j k h=>E.injective (Fin.ext (congrArg Prod.fst h))⟩
  let inv : CommonLabel → {j//j∈X.indices}:=Function.invFun e
  have hi':LeftInverse inv e:=Function.leftInverse_invFun e.injective
  let Y:CommonPhysicalSources hn p pair s CommonLabel:={
    indices:=X.indices.attach.map e
    c:=fun j=>X.c (inv j).val
    positive:=by
      intro j hj
      obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp hj
      rw [hi' k]
      exact X.positive k.val k.property
    component:=fun j=>X.component (inv j).val
    U:=X.U
    U_pos:=X.U_pos
    within_times:=by
      intro j hj
      obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp hj
      rw [hi' k]
      exact X.within_times k.val k.property
    nontrivial:=by
      refine ⟨e ⟨i,hi⟩,Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
      rw [hi']
      exact hni
  }
  refine ⟨⟨e,Y,rfl,?_,?_,rfl⟩⟩
  · intro j; change X.c (inv (e j)).val=X.c j.val;rw [hi']
  · intro j; change X.component (inv (e j)).val=X.component j.val;rw [hi']

namespace CommonM22Reindex
variable {X}(R:CommonM22Reindex X)

theorem sum_eq {E:Type*}[AddCommMonoid E] (F:ℝ→CommonObstacle hn p pair s→E):
    (∑ j∈R.source.indices,F (R.source.c j) (R.source.component j))=
    ∑ j∈X.indices,F (X.c j) (X.component j):=by
  rw [R.index_eq,Finset.sum_map,←Finset.sum_attach X.indices (fun j=>F (X.c j) (X.component j))]
  apply Finset.sum_congr rfl
  intro j hj;rw [R.c_eq,R.component_eq]

theorem weight_eq : R.source.weight=X.weight:=by
  funext x
  exact R.sum_eq (fun c O=>c*O.weight x)

theorem density_eq : R.source.density=X.density:=by
  funext t x
  unfold CommonPhysicalSources.density
  rw [R.U_eq]
  split
  · exact R.sum_eq (fun c O=>c*O.density t x)
  · rfl

theorem scale_eq : R.source.scale=X.scale:=by
  unfold CommonPhysicalSources.scale
  rw [R.U_eq,R.density_eq]

theorem law_eq : R.source.law=X.law:=by
  unfold CommonPhysicalSources.law
  rw [R.weight_eq]

theorem factor_eq (f:ℝ→ℝ) : commonScaleFactor R.source f=commonScaleFactor X f:=by
  unfold commonScaleFactor
  rw [R.scale_eq]

theorem range {c C T:ℝ}(B:Transport.Range X c C T):Transport.Range R.source c C T:=
  ⟨B.hs,B.hc,B.hcc,B.hT,R.U_eq.symm ▸ B.hU,B.small⟩
theorem gradient_budget_eq {c C T:ℝ}(B:Transport.Range X c C T):
    commonScaleGradientBudget (R.range B)=commonScaleGradientBudget B:=by
  rw [common_scale_gradient_budget_law,common_scale_gradient_budget_law]
  simp only [commonNormalizedScaleStressEnergy,R.scale_eq,R.law_eq]

/-- The preceding actual corrected tensor statement can be transferred
from any component labels without changing the density or heat fields. -/
theorem tensor_of_actual {T h:ℝ}{f:ℝ→ℝ}
    (g:ℝ→Amb n→ℝ)(Z:ℝ→Lp (TensorCoordinates n) 2 (round n))
    (Zsum:Lp (TensorCoordinates n) 2 (round n))
    (hg:∀t∈Ioc 0 T,g t=ᵐ[weighted ρ]fun x=>X.weight x*(f (X.scale t x/s))^2)
    (hZi:Integrable (fun t=>‖Z t‖^2) (logTime T))
    (hZp:∀t∈Ioc 0 T,tensorVolumeTrace n (Z t)=0 ∧ ∀W:SmoothSymTangentTensorFields n,
      ⟪Z t,smoothSymTangentToLp W⟫_ℝ=∫x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x∂round n)
    (hZs:∀W:SmoothSymTangentTensorFields n, Integrable (fun t=>⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
      ⟪Zsum,smoothSymTangentToLp W⟫_ℝ=∫t,⟪Z t,smoothSymTangentToLp W⟫_ℝ∂logTime T):
    ∃ D:CommonOrderSquareTensorData (T:=T) (h:=h) R.source f,D.total=Zsum:=by
  refine ⟨⟨g,Z,Zsum,?_,hZi,hZp,hZs⟩,rfl⟩
  intro t ht
  rw [R.weight_eq,R.scale_eq]
  exact hg t ht
end CommonM22Reindex
end YauGap.Recovery
