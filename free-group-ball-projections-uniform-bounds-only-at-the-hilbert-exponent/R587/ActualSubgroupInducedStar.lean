module
public import R587.ActualSubgroupInducedOperator
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ENNReal
open Filter Set
variable {Γ Δ:Type*}[Group Γ][Group Δ][DecidableEq Γ][DecidableEq Δ]
variable (i:Γ→*Δ)(hi:Function.Injective i)
local instance (i:Γ→*Δ):DecidableEq (SubgroupRightCoset i):=Classical.decEq _

theorem subgroupFiber_inner (x y:GroupHilbert Δ):
    ⟪x,y⟫_ℂ=∑'c:SubgroupRightCoset i,⟪subgroupFiber i hi x c,subgroupFiber i hi y c⟫_ℂ:=by
  let E:=subgroupCosetEquiv i hi
  have H:Summable (fun cg:SubgroupRightCoset i×Γ=>⟪x (E.symm cg),y (E.symm cg)⟫_ℂ):=
    E.symm.summable_iff.mpr (lp.summable_inner x y)
  rw [lp.inner_eq_tsum,←E.symm.tsum_eq (fun g=>⟪x g,y g⟫_ℂ),H.tsum_prod]
  congr 1

theorem subgroupInduced_star (A:GroupOp Γ):
    subgroupInduced i hi (star A)=star (subgroupInduced i hi A):=by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,subgroupInduced i hi (star A) x⟫_ℂ=⟪y,ContinuousLinearMap.adjoint (subgroupInduced i hi A) x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,subgroupFiber_inner i hi y _,subgroupFiber_inner i hi _ x]
  apply tsum_congr
  intro c
  rw [subgroupInduced_fiber,subgroupInduced_fiber]
  exact ContinuousLinearMap.adjoint_inner_right A _ _

def subgroupFiberInjectValue (c:SubgroupRightCoset i)(x:GroupHilbert Γ):GroupHilbert Δ:=
  subgroupAssemble i hi (fun d=>if d=c then x else 0) (by
    classical
    apply summable_of_ne_finset_zero (s:={c})
    intro d hd
    simp [Finset.mem_singleton] at hd
    simp [hd])

theorem subgroupFiberInjectValue_fiber (c d:SubgroupRightCoset i)(x:GroupHilbert Γ):
    subgroupFiber i hi (subgroupFiberInjectValue i hi c x) d=if d=c then x else 0:=
  subgroupFiber_assemble i hi _ _ d

theorem subgroupFiberInjectValue_norm (c:SubgroupRightCoset i)(x:GroupHilbert Γ):
    ‖subgroupFiberInjectValue i hi c x‖=‖x‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [subgroupFiberInjectValue,subgroupAssemble_norm_sq]
  classical
  rw [tsum_eq_single c]
  · simp
  · intro d hd;simp [hd]

def subgroupFiberInject (c:SubgroupRightCoset i):GroupHilbert Γ→L[ℂ]GroupHilbert Δ:=
  LinearMap.mkContinuous
    {toFun:=subgroupFiberInjectValue i hi c
     map_add':=by
       intro x y
       apply subgroupFiber_ext i hi;intro d
       rw [subgroupFiberInjectValue_fiber]
       change _=subgroupFiberProjection i hi d (subgroupFiberInjectValue i hi c x+subgroupFiberInjectValue i hi c y)
       rw [map_add]
       change _=subgroupFiber i hi (subgroupFiberInjectValue i hi c x) d+subgroupFiber i hi (subgroupFiberInjectValue i hi c y) d
       rw [subgroupFiberInjectValue_fiber,subgroupFiberInjectValue_fiber]
       split_ifs <;> simp
     map_smul':=by
       intro a x
       apply subgroupFiber_ext i hi;intro d
       rw [subgroupFiberInjectValue_fiber]
       change _=subgroupFiberProjection i hi d (a•subgroupFiberInjectValue i hi c x)
       rw [map_smul]
       change _=a•subgroupFiber i hi (subgroupFiberInjectValue i hi c x) d
       rw [subgroupFiberInjectValue_fiber];split_ifs <;> simp}
    1 (fun x=>by
      change ‖subgroupFiberInjectValue i hi c x‖≤1*‖x‖
      rw [one_mul,subgroupFiberInjectValue_norm])

theorem subgroupFiberInject_fiber (c d:SubgroupRightCoset i)(x:GroupHilbert Γ):
    subgroupFiber i hi (subgroupFiberInject i hi c x) d=if d=c then x else 0:=
  subgroupFiberInjectValue_fiber i hi c d x

theorem subgroupInduced_inject (A:GroupOp Γ)(c:SubgroupRightCoset i)(x:GroupHilbert Γ):
    subgroupInduced i hi A (subgroupFiberInject i hi c x)=subgroupFiberInject i hi c (A x):=by
  apply subgroupFiber_ext i hi;intro d
  rw [subgroupInduced_fiber,subgroupFiberInject_fiber,subgroupFiberInject_fiber]
  split_ifs <;> simp

theorem subgroupInduced_norm (A:GroupOp Γ):‖subgroupInduced i hi A‖=‖A‖:=by
  apply le_antisymm (subgroupInduced_norm_le i hi A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let c:=subgroupCoset i 1
  have H:‖subgroupInduced i hi A (subgroupFiberInject i hi c x)‖≤‖subgroupInduced i hi A‖*‖subgroupFiberInject i hi c x‖:=
    (subgroupInduced i hi A).le_opNorm _
  rw [subgroupInduced_inject] at H
  simpa only [show ∀x:GroupHilbert Γ,‖subgroupFiberInject i hi c x‖=‖x‖ from subgroupFiberInjectValue_norm i hi c] using H

end R587
