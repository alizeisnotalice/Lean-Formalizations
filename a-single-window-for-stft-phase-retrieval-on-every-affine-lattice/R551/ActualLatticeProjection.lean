module
public import R551.ActualClosedSubgroupDual
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology
open scoped BigOperators

def projectionMap (d : ℕ) (c : ℝ) : AffineSpace d→ₗ[ℝ] Space d :=
  c • LinearMap.fst ℝ (Space d) (Space d)+LinearMap.snd ℝ (Space d) (Space d)

def projectedLattice {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d)
    (c : ℝ) (k : Fin (2*d)→ℤ) : Space d :=
  projectionMap d c (A (integerCoordinates (2*d) k)+b)

def projectedLatticeGroup {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (c : ℝ) :
    AddSubgroup (Space d) :=
  ((projectionMap d c).toAddMonoidHom.comp (A.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    (integerCoordinates (2*d)))).range

theorem projectedLatticeGroup_eq {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (c : ℝ) :
    (projectedLatticeGroup A c : Set (Space d))=range (projectedLattice A 0 c) := by
  ext x
  simp [projectedLatticeGroup,projectedLattice,AddMonoidHom.mem_range]

theorem projectedLattice_dense_translate {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (b : AffineSpace d) (c : ℝ) :
    DenseRange (projectedLattice A b c) ↔ DenseRange (projectedLattice A 0 c) := by
  let f := projectedLattice A 0 c
  let x := projectionMap d c b
  have he (k) : projectedLattice A b c k=f k+x := by simp [projectedLattice,f,x]
  have hs (y : Space d) : DenseRange (fun z : Space d=>z+y) :=
    (show Function.Surjective (fun z : Space d=>z+y) from fun t=>⟨t-y,by abel⟩).denseRange
  constructor
  · intro h
    have h' := (hs (-x)).comp h (continuous_id.add continuous_const)
    convert h' using 1
    funext k
    simp [Function.comp_def,he,f]
  · intro h
    have h' := (hs x).comp h (continuous_id.add continuous_const)
    convert h' using 1
    funext k
    exact he k

def primalBasis {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    Module.Basis (Fin (2*d)) ℝ (AffineSpace d) :=
  (Pi.basisFun ℝ (Fin (2*d))).map A.toLinearEquiv

def dualCoordinates {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    AffineCoords d ≃ₗ[ℝ] Module.Dual ℝ (AffineSpace d) :=
  (primalBasis A).dualBasis.equivFun.symm

theorem dualCoordinates_apply_basis {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (k : AffineCoords d) (i : Fin (2*d)) :
    dualCoordinates A k (primalBasis A i)=k i := by
  rw [←Module.Basis.dualBasis_equivFun,dualCoordinates,LinearEquiv.apply_symm_apply]

def dualCoordinateLeft {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    AffineCoords d→ₗ[ℝ]Module.Dual ℝ (Space d) where
  toFun k := (dualCoordinates A k).comp (LinearMap.inl ℝ (Space d) (Space d))
  map_add' k l := by ext x; simp
  map_smul' a k := by ext x; simp

def dualCoordinateRight {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    AffineCoords d→ₗ[ℝ]Module.Dual ℝ (Space d) where
  toFun k := (dualCoordinates A k).comp (LinearMap.inr ℝ (Space d) (Space d))
  map_add' k l := by ext x; simp
  map_smul' a k := by ext x; simp

theorem dualCoordinate_injective_pair {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (k : AffineCoords d) (h1 : dualCoordinateLeft A k=0) (h2 : dualCoordinateRight A k=0) :
    k=0 := by
  apply (dualCoordinates A).injective
  rw [map_zero]
  apply LinearMap.ext
  intro z
  have h : dualCoordinateLeft A k z.1=0 :=  DFunLike.congr_fun h1 z.1
  have h' : dualCoordinateRight A k z.2=0 := DFunLike.congr_fun h2 z.2
  change dualCoordinates A k (z.1,0)=0 at h
  change dualCoordinates A k (0,z.2)=0 at h'
  have he : z=(z.1,0)+(0,z.2) := by ext <;> simp
  rw [he,map_add,h,h',add_zero]; rfl

theorem dualCoordinateLeft_surjective {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    Function.Surjective (dualCoordinateLeft A) := by
  intro f
  let l := f.comp (LinearMap.fst ℝ (Space d) (Space d))
  refine ⟨(dualCoordinates A).symm l,?_⟩
  ext x
  change dualCoordinates A ((dualCoordinates A).symm l) (x,0)=f x
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem non_dense_proj_dual_coordinate {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (b : AffineSpace d) (c : ℝ) (h : ¬DenseRange (projectedLattice A b c)) :
    ∃ k : Fin (2*d)→ℤ, k≠0 ∧ dualCoordinateLeft A (integerCoordinates (2*d) k)=
      c • dualCoordinateRight A (integerCoordinates (2*d) k) := by
  classical
  let G := projectedLatticeGroup A c
  let H := G.topologicalClosure
  have hproper : (H:Set (Space d))≠univ := by
    intro e
    apply h ((projectedLattice_dense_translate A b c).mpr ?_)
    rw [DenseRange,←projectedLatticeGroup_eq, dense_iff_closure_eq]
    exact e
  obtain ⟨f,hfn,hf⟩ := closed_subgroup_integer_functional H G.isClosed_topologicalClosure hproper
  let l := f.comp (projectionMap d c)
  have hki (i : Fin (2*d)) : ∃ z : ℤ,l (primalBasis A i)=z := by
    let k : Fin (2*d)→ℤ := Pi.single i 1
    have hk : integerCoordinates (2*d) k=Pi.single i 1 := by
      ext j
      change (k j:ℝ)=_
      by_cases h:j=i <;> simp [k,Pi.single_apply,h]
    have hb : primalBasis A i=A (integerCoordinates (2*d) k) := by
      rw [hk]
      simp [primalBasis,Pi.basisFun_apply]
    apply hf
    apply G.le_topologicalClosure
    change _ ∈ (projectedLatticeGroup A c : Set (Space d))
    rw [projectedLatticeGroup_eq]
    exact ⟨k,by simp [projectedLattice,hb]⟩
  choose k hk using hki
  have hL : dualCoordinates A (integerCoordinates (2*d) k)=l := by
    apply (primalBasis A).ext
    intro i
    rw [dualCoordinates_apply_basis]
    exact (hk i).symm
  have hkn : k≠0 := by
    intro hz
    rw [hz,map_zero,map_zero] at hL
    apply hfn
    ext x
    have hh := DFunLike.congr_fun hL (0,x)
    have h' : l (0,x)=f x := by simp [l,projectionMap]
    simpa [h'] using hh.symm
  refine ⟨k,hkn,?_⟩
  ext x
  change dualCoordinates A (integerCoordinates (2*d) k) (x,0)=c*dualCoordinates A (integerCoordinates (2*d) k) (0,x)
  rw [hL]
  simp [l,projectionMap]

end R551
