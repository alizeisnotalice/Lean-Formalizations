module
public import R587.OriginalScopeVNBasics
public import R587.ActualWeakToeplitzCompression
public import R587.ActualTracialHilbert
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexInnerProductSpace CStarAlgebra ComplexOrder
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def vnCommutant (M:VonNeumannAlgebra H):StarSubalgebra ℂ (VNOp H):=
  StarSubalgebra.centralizer ℂ (M:Set (VNOp H))

theorem vnCommutant_carrier (M:VonNeumannAlgebra H):
    (vnCommutant M:Set (VNOp H))=Set.centralizer (M:Set (VNOp H)):=by
  rw [vnCommutant,StarSubalgebra.coe_centralizer,StarMemClass.star_coe_eq,union_self]

/-- Separating vectors are cyclic for the actual commutant.
This argument uses the genuine orthogonal projection onto the closure
of the commutant orbit and the bicommutant equality. -/
theorem commutant_cyclic_of_separating (M:VonNeumannAlgebra H)(ξ:H)
    (hsep:∀T:VNOp H,T∈M→T ξ=0→T=0):
    DenseRange (fun T:{T:VNOp H//T∈Set.centralizer (M:Set (VNOp H))}=>T.val ξ):=by
  let C:=vnCommutant M
  let L:Submodule ℂ H:=C.toSubalgebra.toSubmodule.map ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap)
  let K:=L.topologicalClosure
  have hK: IsClosed (K:Set H):=L.isClosed_topologicalClosure
  letI:CompleteSpace K:=hK.completeSpace_coe
  let P:=K.starProjection
  have hinv (T:VNOp H)(hT:T∈C):MapsTo T (K:Set H) K:=by
    have hL:MapsTo T (L:Set H) L:=by
      intro x hx
      obtain ⟨B,hB,rfl⟩:=Submodule.mem_map.mp hx
      apply Submodule.mem_map.mpr
      refine ⟨T*B,C.mul_mem hT hB,?_⟩
      rfl
    change MapsTo T (K:Set H) (K:Set H)
    rw [show (K:Set H)=closure (L:Set H) from L.topologicalClosure_coe]
    exact hL.closure T.continuous
  have hcomm (T:VNOp H)(hT:T∈C):T*P=P*T:=by
    apply ContinuousLinearMap.ext
    intro x
    change T (P x)=P (T x)
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hinv T hT (K.starProjection_apply_mem x)
    · intro w hw
      rw [←map_sub,←ContinuousLinearMap.adjoint_inner_right]
      exact Submodule.starProjection_inner_eq_zero x _ (hinv (star T) (star_mem hT) hw)
  have hP:P∈M:=by
    change P∈M.carrier
    rw [←M.centralizer_centralizer']
    apply Set.mem_centralizer_iff.mpr
    intro T hT
    apply hcomm
    change T∈(vnCommutant M:Set (VNOp H))
    rwa [vnCommutant_carrier]
  have hξL:ξ∈L:=by
    apply Submodule.mem_map.mpr
    exact ⟨1,C.one_mem,by rfl⟩
  have hξ:ξ∈K:=L.le_topologicalClosure hξL
  have hPξ:P ξ=ξ:=K.starProjection_mem_subspace_eq_self ⟨ξ,hξ⟩
  have hPI:P=1:=by
    exact sub_eq_zero.mp (hsep (P-1) (sub_mem hP (one_mem M)) (by simp [hPξ]))
  intro x
  have hmem: x∈K:=by
    have H:=K.starProjection_apply_mem x
    change P x∈K at H
    simpa [hPI] using H
  change x∈closure _
  have hL: (L:Set H)=Set.range (fun T:{T:VNOp H//T∈Set.centralizer (M:Set (VNOp H))}=>T.val ξ):=by
    ext y
    constructor
    · intro hy
      obtain ⟨T,hT,rfl⟩:=Submodule.mem_map.mp hy
      have hc:T∈Set.centralizer (M:Set (VNOp H)):=by
        change T∈(vnCommutant M:Set (VNOp H)) at hT
        rwa [vnCommutant_carrier] at hT
      exact ⟨⟨T,hc⟩,rfl⟩
    · rintro ⟨T,rfl⟩
      have hc:T.val∈C:=by
        change T.val∈(vnCommutant M:Set (VNOp H))
        rw [vnCommutant_carrier]
        exact T.property
      exact Submodule.mem_map.mpr ⟨T.val,hc,rfl⟩
  rw [←hL,←L.topologicalClosure_coe]
  exact hmem

-- Shared actual concrete VN carrier.
-- Shared concrete VN closedness.

/-- A normalized faithful trace in its actual vector realization.
In the canonical finite-tracial L² representation ξ is the identity
class and this relation is the tracial inner product. -/
theorem traceVector_separating (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))(ξ:H)
    (hτ:∀a:VNAlgebraType M,τ.complexTrace a=⟪ξ,a.val ξ⟫):
    ∀T:VNOp H,T∈M→T ξ=0→T=0:=by
  intro T hT h
  let a:VNAlgebraType M:=⟨T,hT⟩
  have hz:τ.realTrace (star a*a)=0:=by
    rw [←τ.re_eq,hτ]
    change (⟪ξ,(star T*T) ξ⟫:ℂ).re=0
    change (⟪ξ,star T (T ξ)⟫:ℂ).re=0
    rw [h,map_zero,inner_zero_right]
    rfl
  have h0:star a*a=0:=τ.realTrace.faithful _ (star_mul_self_nonneg _) hz
  have hn:=congrArg norm h0
  rw [CStarRing.norm_star_mul_self,norm_zero] at hn
  have ha:a=0:=norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id)
  exact congrArg Subtype.val ha

end R587
