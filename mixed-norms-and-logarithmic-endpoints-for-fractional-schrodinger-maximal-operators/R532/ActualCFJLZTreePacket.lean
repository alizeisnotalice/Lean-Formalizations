module
public import R532.ActualCFJLZTreeWeightFacts

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- All data are literal physical tube coefficients/weights and true
Schwartz packets. The cutoffs below are defined, not postulated. -/
structure CFJLZTreeData (ι:Type*) where
  T:CFJLZTree
  S:Finset ι
  leaf:ι→ℕ
  p:ι→ℝ
  w:ι→Plane→ℝ
  F:ι→Packet
  slope:ℝ→ℝ
  Λ:ℝ
  κ:ℝ

def CFJLZTreeData.active {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Finset ι:=
    treeDesc D.T D.S D.leaf r k

def CFJLZTreeData.mass {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Plane→ℝ:=
    treeMass D.T D.S D.leaf D.p D.w D.Λ r k

def CFJLZTreeData.weight {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Plane→ℝ:=
    treeWeight D.T D.S D.leaf D.p D.w D.Λ r k

def CFJLZTreeData.cap {ι:Type*}(D:CFJLZTreeData ι)(r:ℕ):ℝ:=
    treeCap D.T D.Λ r

def CFJLZTreeData.χ {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Plane→ℂ:=
    massCutoff (D.mass r k) (D.slope (D.T.center r k)) (D.T.scale r) D.T.H D.κ (D.cap r) (D.T.scale_pos r)

def CFJLZTreeData.mask {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Set Plane:=
    lowMassRegion (D.mass r k) D.T.H D.κ (D.cap r)

def CFJLZTreeData.cut {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ)(f:Packet):Packet:=
    indicatorPacket (tubeKernel positiveKernel (D.slope (D.T.center r k)) (D.T.scale r) (D.T.scale_pos r)) (D.mask r k) f

theorem CFJLZTreeData.cut_apply {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ)(f:Packet)(z:Plane):
    D.cut r k f z=D.χ r k z*f z:=by
  rw [CFJLZTreeData.cut,indicatorPacket_apply]
  rfl

def CFJLZTreeData.activeChildren {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):Finset ℕ:=
    treeActiveChildren D.T D.S D.leaf r k

def CFJLZTreeData.Y {ι:Type*}(D:CFJLZTreeData ι):ℕ→ℕ→Packet
  | 0, k =>D.cut 0 k (∑i∈D.active 0 k,D.F i)
  | r+1, k =>D.cut (r+1) k (∑j∈Finset.range D.T.branching, D.Y r (D.T.child k j))

theorem CFJLZTreeData.Y_inactive {ι:Type*}(D:CFJLZTreeData ι):
    ∀r k,D.active r k=∅→D.Y r k=0:=by
  intro r
  induction r with
  |zero=>
    intro k h
    rw [CFJLZTreeData.Y,h,Finset.sum_empty]
    ext z
    simp [CFJLZTreeData.cut_apply]
  |succ r ih=>
    intro k h
    have hz:∀j∈Finset.range D.T.branching,D.Y r (D.T.child k j)=0:=by
      intro j hj
      have hs:=treeDesc_subset D.T D.S D.leaf r k j (Finset.mem_range.mp hj)
      change D.active r (D.T.child k j)⊆D.active (r+1) k at hs
      rw [h,Finset.subset_empty] at hs
      exact ih _ hs
    rw [CFJLZTreeData.Y,Finset.sum_eq_zero hz]
    ext z
    simp [CFJLZTreeData.cut_apply]

theorem CFJLZTreeData.Y_active_sum {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):
    D.Y (r+1) k=D.cut (r+1) k (∑j∈D.activeChildren r k,D.Y r (D.T.child k j)):=by
  rw [CFJLZTreeData.Y]
  congr 1
  symm
  apply Finset.sum_filter_of_ne
  intro j hj h
  by_contra hn
  exact h (D.Y_inactive r _ (Finset.not_nonempty_iff_eq_empty.mp hn))

theorem CFJLZTreeData.mass_active_sum {ι:Type*}(D:CFJLZTreeData ι)(hΛ:0≤D.Λ)(r k:ℕ)(z:Plane):
    D.mass (r+1) k z=∑j∈D.activeChildren r k,D.weight r (D.T.child k j) z:=
  treeMass_active_sum _ _ _ _ _ _ hΛ r k z

theorem CFJLZTreeData.weight_eq_min {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ)(z:Plane):
    D.weight r k z=min (D.mass r k z) (D.cap r):=
  treeWeight_eq_min _ _ _ _ _ _ r k z

def CFJLZTreeData.energy {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ):ℝ≥0∞:=
    weightedSix (D.Y r k) (D.weight r k)

theorem CFJLZTreeData.energy_inactive {ι:Type*}(D:CFJLZTreeData ι)(r k:ℕ)(h:D.active r k=∅):D.energy r k=0:=by
  simp [CFJLZTreeData.energy,D.Y_inactive r k h,weightedSix,sixthDensity]

end
end R532.Decoupling
