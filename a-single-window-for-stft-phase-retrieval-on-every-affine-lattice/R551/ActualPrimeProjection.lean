module
public import R551.ActualLatticeProjection
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology
open scoped BigOperators

def projectionRowMap {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    ProjectionRows d→ₗ[ℝ]Module.Dual ℝ (Space d) where
  toFun v := dualCoordinateLeft A (v ∘ Sum.inl)+dualCoordinateRight A (v ∘ Sum.inr)
  map_add' v w := by
    change dualCoordinateLeft A ((v+w) ∘ Sum.inl)+dualCoordinateRight A ((v+w) ∘ Sum.inr)=_
    rw [show (v+w) ∘ Sum.inl=v ∘ Sum.inl+w ∘ Sum.inl from rfl,
      show (v+w) ∘ Sum.inr=v ∘ Sum.inr+w ∘ Sum.inr from rfl,map_add,map_add]
    abel
  map_smul' c v := by
    change dualCoordinateLeft A ((c • v) ∘ Sum.inl)+dualCoordinateRight A ((c • v) ∘ Sum.inr)=_
    rw [show (c • v) ∘ Sum.inl=c • (v ∘ Sum.inl) from rfl,
      show (c • v) ∘ Sum.inr=c • (v ∘ Sum.inr) from rfl,map_smul,map_smul,←smul_add]
    rfl

theorem projectionRowMap_left {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (k : AffineCoords d) : projectionRowMap A (projectionLeft k)=dualCoordinateLeft A k := by
  change dualCoordinateLeft A k+dualCoordinateRight A 0=_
  simp

theorem projectionRowMap_right {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d)
    (k : AffineCoords d) : projectionRowMap A (projectionRight k)=dualCoordinateRight A k := by
  change dualCoordinateLeft A 0+dualCoordinateRight A k=_
  simp

theorem projectionRowMap_surj {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    Function.Surjective (projectionRowMap A) := by
  intro f
  obtain ⟨k,hk⟩ := dualCoordinateLeft_surjective A f
  exact ⟨projectionLeft k,(projectionRowMap_left A k).trans hk⟩

theorem projectionRowMap_ker_dim {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) :
    Module.finrank ℝ (projectionRowMap A).ker=3*d := by
  have h := (projectionRowMap A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (projectionRowMap_surj A),finrank_top,
    Subspace.dual_finrank_eq,finrank_euclideanSpace_fin] at h
  have hd : Module.finrank ℝ (ProjectionRows d)=4*d := by
    simp [ProjectionRows,Module.finrank_pi]; omega
  omega

theorem literal_prime_projection_guarantee {d : ℕ} (p : Fin (3*d)→ℕ)
    (hp : ∀ i,Nat.Prime (p i)) (hpinj : Function.Injective p)
    (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d) :
    ∃ j : Option (Fin (3*d)), DenseRange (projectedLattice A b (projectionSlope p j)) := by
  classical
  by_contra! h
  choose k hkn hk using fun j=>non_dense_proj_dual_coordinate A b (projectionSlope p j) (h j)
  apply actual_prime_projection_rank p hp hpinj (projectionRowMap A) (projectionRowMap_ker_dim A).le
    (fun k h1 h2=>dualCoordinate_injective_pair A k ((projectionRowMap_left A k).symm.trans h1)
      ((projectionRowMap_right A k).symm.trans h2)) k hkn
  intro j
  rw [projectionRow,map_add,map_smul,projectionRowMap_left,projectionRowMap_right,map_neg,hk j,smul_neg,add_neg_cancel]

end R551
