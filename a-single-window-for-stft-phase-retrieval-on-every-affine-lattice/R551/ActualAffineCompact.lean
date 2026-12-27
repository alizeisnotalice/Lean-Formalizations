module
public import R551.ActualWeakCompact
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology Metric
open scoped NNReal

abbrev AffineCoords (d : ℕ) := Fin (2*d)→ℝ
abbrev AffineSpace (d : ℕ) := Space d×Space d
abbrev AffineData (d : ℕ) := (AffineCoords d→L[ℝ]AffineSpace d) ×
  ((AffineSpace d→L[ℝ]AffineCoords d) × AffineSpace d)

def invertibleData {d : ℕ} : Set (AffineData d) :=
  {p | (∀ x : AffineCoords d, p.2.1 (p.1 x)=x) ∧ (∀ x : AffineSpace d,p.1 (p.2.1 x)=x)}

theorem invertibleData_closed (d : ℕ) : IsClosed (invertibleData (d:=d)) := by
  have he : invertibleData (d:=d) =
      (⋂ x : AffineCoords d,{p : AffineData d | p.2.1 (p.1 x)=x}) ∩
      (⋂ x : AffineSpace d,{p : AffineData d | p.1 (p.2.1 x)=x}) := by
    ext p; simp [invertibleData]
  rw [he]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro x
    exact isClosed_eq ((continuous_fst.comp continuous_snd).clm_apply
      (continuous_fst.clm_apply continuous_const)) continuous_const
  · apply isClosed_iInter
    intro x
    exact isClosed_eq (continuous_fst.clm_apply
      ((continuous_fst.comp continuous_snd).clm_apply continuous_const)) continuous_const

def boundedAffineData (d : ℕ) (l : ℕ) : Set (AffineData d) :=
  invertibleData ∩ closedBall 0 (l:ℝ)

abbrev BoundedAffine (d : ℕ) (l : ℕ) := ↥(boundedAffineData d l)

theorem boundedAffineData_compact (d l : ℕ) : IsCompact (boundedAffineData d l) :=
  (isCompact_closedBall (0:AffineData d) (l:ℝ)).inter_left (invertibleData_closed d)

instance boundedAffine_compact (d l : ℕ) : CompactSpace (BoundedAffine d l) :=
  isCompact_iff_compactSpace.mp (boundedAffineData_compact d l)

def dataEquiv {d l : ℕ} (p : BoundedAffine d l) : AffineCoords d ≃L[ℝ] AffineSpace d :=
  { p.val.1.toLinearMap with
    invFun := p.val.2.1
    left_inv := p.property.1.1
    right_inv := p.property.1.2
    continuous_toFun := p.val.1.continuous
    continuous_invFun := p.val.2.1.continuous }

def affineData {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d) : AffineData d :=
  (A.toContinuousLinearMap, A.symm.toContinuousLinearMap,b)

theorem affineData_mem {d l : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d)
    (hA : ‖A.toContinuousLinearMap‖≤l) (hB : ‖A.symm.toContinuousLinearMap‖≤l) (hb : ‖b‖≤l) :
    affineData A b∈boundedAffineData d l := by
  refine ⟨⟨A.left_inv,A.right_inv⟩,?_⟩
  have hb' : ‖b.1‖≤l ∧ ‖b.2‖≤l := by simpa [Prod.norm_def,max_le_iff] using hb
  simpa [affineData,mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using And.intro hA (And.intro hB hb')

def affineSampleData {d l : ℕ} (p : BoundedAffine d l) (k : Fin (2*d)→ℤ) : AffineSpace d :=
  p.val.2.2+p.val.1 (fun i=>(k i:ℝ))

theorem affineSampleData_continuous {d l : ℕ} (k : Fin (2*d)→ℤ) :
    Continuous (fun p : BoundedAffine d l=>affineSampleData p k) :=
  (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).add
    ((continuous_fst.comp continuous_subtype_val).clm_apply continuous_const)

theorem affineSampleData_lattice {d l : ℕ} (p : BoundedAffine d l) (z : AffineSpace d) :
    FullRankAffinePoint (dataEquiv p) p.val.2.2 z ↔ ∃ k,z=affineSampleData p k := Iff.rfl

theorem affineSampleData_injective {d l : ℕ} (p : BoundedAffine d l) :
    Function.Injective (affineSampleData p) := by
  intro k h he
  have hh := add_left_cancel he
  have heq := (dataEquiv p).injective hh
  funext i
  have hh := congrFun heq i
  exact_mod_cast hh

end R551
