module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualVNWeakCompactBall
public import R587.ActualToeplitzL2Physical
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
@[expose] public section
noncomputable section
namespace R587
open Set Filter UniformSpace Completion
open scoped Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/- Normal trace, expressed intrinsically as weak-operator continuity on
each norm-bounded ball of the actual concrete von Neumann algebra.
This is the bounded WOT formulation of normality, rather than a
tracial-vector representation premise. -/
-- Shared genuine normality definition.

theorem normalTrace_weak_limit (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))
    (hN:NormalTracialState M τ){α:Type*}{l:Filter α}
    (a:α→VNAlgebraType M)(b:VNAlgebraType M){C:ℝ}
    (ha:∀i,‖a i‖≤C)(hb:‖b‖≤C)
    (h:∀x y:H,Tendsto (fun i=>⟪(a i).val x,y⟫) l (𝓝 ⟪b.val x,y⟫)):
    Tendsto (fun i=>τ.complexTrace (a i)) l (𝓝 (τ.complexTrace b)):=by
  let f:=fun i:α=>(⟨ContinuousLinearMapWOT.ofCLM (a i).val,(a i).property,ha i⟩:
    {a:H →WOT[ℂ] H//a.toCLM∈M ∧ ‖a.toCLM‖≤C})
  let z:={a:H →WOT[ℂ] H//a.toCLM∈M ∧ ‖a.toCLM‖≤C}
  let B:z:=⟨ContinuousLinearMapWOT.ofCLM b.val,b.property,hb⟩
  have hf:Tendsto f l (𝓝 B):=by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    have ht: Tendsto (fun i=>star (⟪(a i).val x,y⟫:ℂ)) l (𝓝 (star (⟪b.val x,y⟫:ℂ))):=
      (continuous_star.tendsto _).comp (h x y)
    change Tendsto (fun i=>⟪y,(a i).val x⟫) l (𝓝 ⟪y,b.val x⟫)
    simpa only [RCLike.star_def,inner_conj_symm] using ht
  exact ((hN C).tendsto B).comp hf

attribute [local instance] originalScopeFactTwo

/-- The actual tracial L² core, with its tracial scalar product. -/
instance tracialDataCore2Inner {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A):InnerProductSpace ℂ (Core2 τ):=
  originalScopeCore2InnerFrom τ (actualTracialDataCore τ 2 originalScopeFactTwo.out)

theorem tracialDataCore2_inner_coe {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A)(a b:A):
    ⟪((show Core2 τ from a):Complete2 τ),((show Core2 τ from b):Complete2 τ)⟫=
      τ.complexTrace (star a*b):=by
  let a' : Core2 τ := a
  let b' : Core2 τ := b
  change ⟪(a':Complete2 τ),(b':Complete2 τ)⟫=_
  rw [Completion.inner_coe]
  rfl

def tracialBoundedBall {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A)(C:ℝ):Set (Complete2 τ):=
  {v|∃a:A,‖a‖≤C ∧ ((show Core2 τ from a):Complete2 τ)=v}

/-- Actual bounded ball closure in the canonical tracial L² completion
of the original concrete VN under a faithful normal trace. There is
no tracial vector in the original representation and no normal-GNS
representation theorem taken as a hypothesis. -/
theorem normalTracialBall_closed (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))
    (hN:NormalTracialState M τ){C:ℝ}(hC:0≤C):
    IsClosed (tracialBoundedBall τ C):=by
  apply closure_subset_iff_isClosed.mp
  intro v hv
  obtain ⟨s,hs,hlim⟩:=mem_closure_iff_seq_limit.mp hv
  choose a ha hsa using hs
  have hA:∀n,‖(a n).val‖≤C:=ha
  obtain ⟨u,hu,B,hBM,hBB,hweak⟩:=exists_weak_operator_cluster M (fun n=>(a n).val) (fun n=>(a n).property) hC hA
  let b:VNAlgebraType M:=⟨B,hBM⟩
  have hInner (x:VNAlgebraType M):
      ⟪((show Core2 τ from x):Complete2 τ),v⟫=
      ⟪((show Core2 τ from x):Complete2 τ),((show Core2 τ from b):Complete2 τ)⟫:=by
    have hCol:Tendsto (fun n:ℕ=>((show Core2 τ from a n):Complete2 τ)) atTop (𝓝 v):=by
      simpa only [hsa] using hlim
    have hWeakProduct:∀y z:H,Tendsto (fun n=>⟪(star x*a n).val y,z⟫) (u:Filter ℕ)
        (𝓝 ⟪(star x*b).val y,z⟫):=by
      intro y z
      change Tendsto (fun n=>⟪star x.val ((a n).val y),z⟫) _ (𝓝 ⟪star x.val (B y),z⟫)
      change Tendsto (fun n=>⟪x.val.adjoint ((a n).val y),z⟫) _ (𝓝 ⟪x.val.adjoint (B y),z⟫)
      simp_rw [ContinuousLinearMap.adjoint_inner_left]
      exact hweak y (x.val z)
    have hLimit:=normalTrace_weak_limit M τ hN (fun n=>star x*a n) (star x*b)
      (fun n=>(norm_mul_le _ _).trans (by rw [norm_star];exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (by rw [norm_star];exact mul_le_mul_of_nonneg_left hBB (norm_nonneg _)))
      hWeakProduct
    have hHi: Tendsto (fun n=>⟪((show Core2 τ from x):Complete2 τ),((show Core2 τ from a n):Complete2 τ)⟫)
        (u:Filter ℕ) (𝓝 ⟪((show Core2 τ from x):Complete2 τ),v⟫):=
      ((innerSL ℂ ((show Core2 τ from x):Complete2 τ)).continuous.tendsto v).comp (hCol.mono_left hu)
    simp_rw [tracialDataCore2_inner_coe] at hHi
    rw [tracialDataCore2_inner_coe]
    exact tendsto_nhds_unique hHi hLimit
  have hAll:∀w:Complete2 τ,⟪w,v⟫=⟪w,((show Core2 τ from b):Complete2 τ)⟫:=by
    intro w
    induction w using Completion.induction_on with
    | hp=>apply isClosed_eq <;> fun_prop
    | ih x=>exact hInner x
  exact ⟨b,hBB,(ext_inner_left ℂ hAll).symm⟩

end R587
