module
public import R587.ActualSubgroupHilbertFibers
@[expose] public section
noncomputable section
namespace R587
open scoped ENNReal InnerProductSpace
open Filter Set
variable {Γ Δ:Type*}[Group Γ][Group Δ][DecidableEq Γ][DecidableEq Δ]
variable (i:Γ→*Δ)(hi:Function.Injective i)

theorem subgroupInduced_summable (A:GroupOp Γ)(x:GroupHilbert Δ):
    Summable (fun c=>‖A (subgroupFiber i hi x c)‖^2):=by
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ ((subgroupFiber_sum i hi x).summable.mul_left (‖A‖^2))
  intro c
  have H:=pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (subgroupFiber i hi x c)) 2
  rwa [mul_pow] at H

def subgroupInducedValue (A:GroupOp Γ)(x:GroupHilbert Δ):GroupHilbert Δ:=
  subgroupAssemble i hi (fun c=>A (subgroupFiber i hi x c)) (subgroupInduced_summable i hi A x)

theorem subgroupInducedValue_fiber (A:GroupOp Γ)(x:GroupHilbert Δ)(c:SubgroupRightCoset i):
    subgroupFiber i hi (subgroupInducedValue i hi A x) c=A (subgroupFiber i hi x c):=
  subgroupFiber_assemble i hi _ _ c

theorem subgroupInducedValue_norm (A:GroupOp Γ)(x:GroupHilbert Δ):
    ‖subgroupInducedValue i hi A x‖≤‖A‖*‖x‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [subgroupInducedValue,subgroupAssemble_norm_sq,mul_pow]
  have H:∀c:SubgroupRightCoset i,‖A (subgroupFiber i hi x c)‖^2≤‖A‖^2*‖subgroupFiber i hi x c‖^2:=by
    intro c
    have H:=pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (subgroupFiber i hi x c)) 2
    rwa [mul_pow] at H
  have H':=(subgroupInduced_summable i hi A x).tsum_le_tsum H ((subgroupFiber_sum i hi x).summable.mul_left _)
  rw [tsum_mul_left,(subgroupFiber_sum i hi x).tsum_eq] at H'
  exact H'

def subgroupInduced (A:GroupOp Γ):GroupOp Δ:=
  LinearMap.mkContinuous
    {toFun:=subgroupInducedValue i hi A
     map_add':=by
       intro x y
       apply subgroupFiber_ext i hi
       intro c
       rw [subgroupInducedValue_fiber]
       change A (subgroupFiberProjection i hi c (x+y))=subgroupFiberProjection i hi c (subgroupInducedValue i hi A x+subgroupInducedValue i hi A y)
       rw [map_add,map_add,map_add]
       change _=subgroupFiber i hi (subgroupInducedValue i hi A x) c+subgroupFiber i hi (subgroupInducedValue i hi A y) c
       rw [subgroupInducedValue_fiber,subgroupInducedValue_fiber]
       rfl
     map_smul':=by
       intro a x
       apply subgroupFiber_ext i hi
       intro c
       rw [subgroupInducedValue_fiber]
       change A (subgroupFiberProjection i hi c (a•x))=subgroupFiberProjection i hi c (a•subgroupInducedValue i hi A x)
       rw [map_smul,map_smul,map_smul]
       change _=a•subgroupFiber i hi (subgroupInducedValue i hi A x) c
       rw [subgroupInducedValue_fiber]
       rfl}
    ‖A‖ (subgroupInducedValue_norm i hi A)

theorem subgroupInduced_fiber (A:GroupOp Γ)(x:GroupHilbert Δ)(c:SubgroupRightCoset i):
    subgroupFiber i hi (subgroupInduced i hi A x) c=A (subgroupFiber i hi x c):=
  subgroupInducedValue_fiber i hi A x c

theorem subgroupInduced_norm_le (A:GroupOp Γ):
    ‖subgroupInduced i hi A‖≤‖A‖:=ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (subgroupInducedValue_norm i hi A)

theorem subgroupInduced_mul (A B:GroupOp Γ):
    subgroupInduced i hi (A*B)=subgroupInduced i hi A*subgroupInduced i hi B:=by
  apply ContinuousLinearMap.ext;intro x;apply subgroupFiber_ext i hi;intro c
  change subgroupFiber i hi (subgroupInduced i hi (A*B) x) c=subgroupFiber i hi (subgroupInduced i hi A (subgroupInduced i hi B x)) c
  rw [subgroupInduced_fiber,subgroupInduced_fiber,subgroupInduced_fiber]
  rfl

theorem subgroupInduced_one:subgroupInduced i hi (1:GroupOp Γ)=1:=by
  apply ContinuousLinearMap.ext;intro x;apply subgroupFiber_ext i hi;intro c
  rw [subgroupInduced_fiber];rfl

theorem subgroupInduced_add (A B:GroupOp Γ):
    subgroupInduced i hi (A+B)=subgroupInduced i hi A+subgroupInduced i hi B:=by
  apply ContinuousLinearMap.ext;intro x;apply subgroupFiber_ext i hi;intro c
  rw [subgroupInduced_fiber]
  change _=subgroupFiberProjection i hi c (subgroupInduced i hi A x+subgroupInduced i hi B x)
  rw [map_add]
  change _=subgroupFiber i hi (subgroupInduced i hi A x) c+subgroupFiber i hi (subgroupInduced i hi B x) c
  rw [subgroupInduced_fiber,subgroupInduced_fiber]
  rfl

theorem subgroupInduced_smul (z:ℂ)(A:GroupOp Γ):
    subgroupInduced i hi (z•A)=z•subgroupInduced i hi A:=by
  apply ContinuousLinearMap.ext;intro x;apply subgroupFiber_ext i hi;intro c
  rw [subgroupInduced_fiber]
  change _=subgroupFiberProjection i hi c (z•subgroupInduced i hi A x)
  rw [map_smul]
  change _=z•subgroupFiber i hi (subgroupInduced i hi A x) c
  rw [subgroupInduced_fiber];rfl

theorem subgroupInduced_leftRegular (g:Γ):
    subgroupInduced i hi (leftRegular g)=leftRegular (i g):=by
  apply ContinuousLinearMap.ext;intro x;apply subgroupFiber_ext i hi;intro c
  rw [subgroupInduced_fiber]
  apply lp.ext;funext b
  change x (i (g⁻¹*b)*subgroupRep i c)=x ((i g)⁻¹*(i b*subgroupRep i c))
  rw [i.map_mul,i.map_inv,mul_assoc]

end R587
