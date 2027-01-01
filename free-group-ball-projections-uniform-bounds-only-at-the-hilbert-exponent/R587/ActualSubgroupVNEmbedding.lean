module
public import R587.ActualSubgroupInducedStar
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ENNReal
open Filter Set
variable {Γ Δ:Type*}[Group Γ][Group Δ][DecidableEq Γ][DecidableEq Δ]
variable (i:Γ→*Δ)(hi:Function.Injective i)
local instance (i:Γ→*Δ):DecidableEq (SubgroupRightCoset i):=Classical.decEq _

def subgroupOperatorBlock (B:GroupOp Δ)(c d:SubgroupRightCoset i):GroupOp Γ:=
  (subgroupFiberProjection i hi c).comp (B.comp (subgroupFiberInject i hi d))

theorem subgroupOperatorBlock_commutes_left (B:GroupOp Δ)(hB:B∈Set.centralizer (Set.range (leftRegular (Γ:=Δ))))
    (c d:SubgroupRightCoset i)(g:Γ):leftRegular g*subgroupOperatorBlock i hi B c d=
      subgroupOperatorBlock i hi B c d*leftRegular g:=by
  have hComm:=Set.mem_centralizer_iff.mp hB _ ⟨i g,rfl⟩
  rw [←subgroupInduced_leftRegular i hi g] at hComm
  apply ContinuousLinearMap.ext
  intro x
  have H:=congrArg (fun Z:GroupOp Δ=>subgroupFiber i hi (Z (subgroupFiberInject i hi d x)) c) hComm
  change subgroupFiber i hi (subgroupInduced i hi (leftRegular g) (B (subgroupFiberInject i hi d x))) c=
    subgroupFiber i hi (B (subgroupInduced i hi (leftRegular g) (subgroupFiberInject i hi d x))) c at H
  rw [subgroupInduced_fiber,subgroupInduced_inject] at H
  exact H

theorem subgroupFiberInject_delta (x:Δ):
    subgroupFiberInject i hi (subgroupCoset i x) (deltaAt (subgroupCoordinate i x))=deltaAt x:=by
  apply subgroupFiber_ext i hi
  intro c
  rw [subgroupFiberInject_fiber]
  apply lp.ext;funext g
  have H: i g*subgroupRep i c=x ↔ c=subgroupCoset i x ∧ g=subgroupCoordinate i x:=by
    change (subgroupCosetEquiv i hi).symm (c,g)=x ↔ _
    rw [Equiv.symm_apply_eq]
    exact Prod.ext_iff
  change (if c=subgroupCoset i x then deltaAt (subgroupCoordinate i x) else 0) g=deltaAt x (i g*subgroupRep i c)
  by_cases hc:c=subgroupCoset i x
  · rw [if_pos hc]
    unfold deltaAt
    by_cases hg:g=subgroupCoordinate i x
    · have hX:=H.mpr ⟨hc,hg⟩
      rw [hX,hg,lp.single_apply_self,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hg,lp.single_apply_ne _ _ _ (fun e=>hg (H.mp e).2)]
  · rw [if_neg hc]
    change (0:ℂ)=_
    unfold deltaAt
    rw [lp.single_apply_ne _ _ _ (fun e=>hc (H.mp e).1)]

theorem subgroupInduced_mem (A:GroupVNType Γ):subgroupInduced i hi (A:GroupOp Γ)∈groupVN Δ:=by
  change subgroupInduced i hi (A:GroupOp Γ)∈(↑(groupVN Δ):Set (GroupOp Δ))
  rw [groupVN_carrier]
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  have hBlock (c d:SubgroupRightCoset i):subgroupOperatorBlock i hi B c d∈Set.centralizer (Set.range (leftRegular (Γ:=Γ))):=by
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    exact subgroupOperatorBlock_commutes_left i hi B hB c d g
  have hA:A.val∈Set.centralizer (Set.centralizer (Set.range (leftRegular (Γ:=Γ)))):=by
    have H:(A:GroupOp Γ)∈(↑(groupVN Γ):Set (GroupOp Γ)):=A.property
    rwa [groupVN_carrier] at H
  have hOn (d:SubgroupRightCoset i)(x:GroupHilbert Γ):
      (B*subgroupInduced i hi A.val) (subgroupFiberInject i hi d x)=
        (subgroupInduced i hi A.val*B) (subgroupFiberInject i hi d x):=by
    apply subgroupFiber_ext i hi
    intro c
    change subgroupFiber i hi (B (subgroupInduced i hi A.val (subgroupFiberInject i hi d x))) c=
      subgroupFiber i hi (subgroupInduced i hi A.val (B (subgroupFiberInject i hi d x))) c
    rw [subgroupInduced_inject,subgroupInduced_fiber]
    exact congrArg (fun Z:GroupOp Γ=>Z x) (Set.mem_centralizer_iff.mp hA _ (hBlock c d))
  have hδ (g:Δ):(B*subgroupInduced i hi A.val) (deltaAt g)=(subgroupInduced i hi A.val*B) (deltaAt g):=by
    rw [←subgroupFiberInject_delta i hi g]
    exact hOn _ _
  apply ContinuousLinearMap.ext
  intro x
  letI:Fact (1≤(2:ENNReal)):=⟨by norm_num⟩
  have H:=lp.hasSum_single (by norm_num: (2:ENNReal)≠⊤) x
  have hsingle (g:Δ):lp.single 2 g (x g)=(x g)•deltaAt g:=by
    apply lp.ext; funext a;by_cases h:a=g <;> simp [deltaAt,lp.single_apply,h]
  simp_rw [hsingle] at H
  have H₁:=H.mapL (B*subgroupInduced i hi A.val)
  have H₂:=H.mapL (subgroupInduced i hi A.val*B)
  simp_rw [map_smul,hδ] at H₁
  simp_rw [map_smul] at H₂
  exact H₁.unique H₂

def actualSubgroupVN (A:GroupVNType Γ):GroupVNType Δ:=
  ⟨subgroupInduced i hi (A:GroupOp Γ),subgroupInduced_mem i hi A⟩

def actualSubgroupVNStarHom : GroupVNType Γ→⋆ₐ[ℂ]GroupVNType Δ where
  toFun:=actualSubgroupVN i hi
  map_one':=Subtype.ext (subgroupInduced_one i hi)
  map_zero':=by
    apply Subtype.ext
    change subgroupInduced i hi (0:GroupOp Γ)=0
    have H:=subgroupInduced_smul i hi 0 (1:GroupOp Γ)
    simpa only [zero_smul] using H
  map_add' X Y:=Subtype.ext (subgroupInduced_add i hi _ _)
  map_mul' X Y:=Subtype.ext (subgroupInduced_mul i hi _ _)
  map_star' X:=Subtype.ext (subgroupInduced_star i hi _)
  commutes' z:=by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    change subgroupInduced i hi (z•(1:GroupOp Γ))=z•(1:GroupOp Δ)
    rw [subgroupInduced_smul,subgroupInduced_one]

theorem actualSubgroupVN_norm (A:GroupVNType Γ):
    ‖actualSubgroupVN i hi A‖=‖A‖:=subgroupInduced_norm i hi _

end R587
