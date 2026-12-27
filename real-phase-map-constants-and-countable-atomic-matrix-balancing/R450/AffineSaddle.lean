module

public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section
namespace R450
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- A direct specialized application of Mathlib's actual Sion compact-convex
saddle point theorem. The two affine identities are explicit; no saddle
point assertion is supplied as a hypothesis. -/
theorem actual_affine_saddle {E F:Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X:Set E} {Y:Set F} (hXne:X.Nonempty) (hXc:IsCompact X) (hXcv:Convex ℝ X)
    (hYne:Y.Nonempty) (hYc:IsCompact Y) (hYcv:Convex ℝ Y)
    (f:E→F→ℝ)
    (hc1:∀y,Continuous (fun x=>f x y))
    (hc2:∀x,Continuous (f x))
    (ha1:∀x x' y (a b:ℝ),f (a • x+b • x') y=a*f x y+b*f x' y)
    (ha2:∀x y y' (a b:ℝ),f x (a • y+b • y')=a*f x y+b*f x y') :
    ∃ x∈X,∃ y∈Y,∀x'∈X,∀y'∈Y,f x y'≤f x' y := by
  have hfy:∀y∈Y,LowerSemicontinuousOn (fun x=>f x y) X:=fun y _=>
    (hc1 y).continuousOn.lowerSemicontinuousOn
  have hfx:∀x∈X,UpperSemicontinuousOn (f x) Y:=fun x _=>
    (hc2 x).continuousOn.upperSemicontinuousOn
  have hfy':∀y∈Y,QuasiconvexOn ℝ X (fun x=>f x y):=by
    intro y _
    apply ConvexOn.quasiconvexOn
    refine ⟨hXcv,?_⟩
    intro A _ B _ a b _ _ _
    exact le_of_eq (ha1 A B y a b)
  have hfx':∀x∈X,QuasiconcaveOn ℝ Y (f x):=by
    intro x _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hYcv,?_⟩
    intro A _ B _ a b _ _ _
    exact le_of_eq (ha2 x A B a b).symm
  exact Sion.exists_isSaddlePointOn' (X:=X) (Y:=Y) (f:=f) (ne_X:=hXne) (kX:=hXc) (hfy:=hfy) (hfy':=hfy') (cY:=hYcv) (hfx:=hfx) (hfx':=hfx') (cX:=hXcv) (ne_Y:=hYne) (kY:=hYc)

end
end R450
