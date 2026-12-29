module
public import R532.ActualCFJLZLiteralTree
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Restrict the fixed physical data to a finite portion of a countable
set of physical tube indices. No change to any tube or coefficient. -/
def partialTree {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(s:Finset ι):CFJLZTreeData ι:=
    {D with S:=s.filter (fun i=>i∈S)}

def infiniteTreeWeight {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι):ℕ→ℕ→Plane→ℝ
  | 0,k,z=>min (∑' i:ι,if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0) (D.cap 0)
  | r+1,k,z=>min (∑j∈Finset.range D.T.branching,infiniteTreeWeight D S r (D.T.child k j) z) (D.cap (r+1))

def infiniteTreeMass {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι):ℕ→ℕ→Plane→ℝ
  | 0,k,z=>∑' i:ι,if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0
  | r+1,k,z=>∑j∈Finset.range D.T.branching,infiniteTreeWeight D S r (D.T.child k j) z

def infiniteTreeχ {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(r k:ℕ)(z:Plane):ℂ:=
    massCutoff (infiniteTreeMass D S r k) (D.slope (D.T.center r k)) (D.T.scale r)
      D.T.H D.κ (D.cap r) (D.T.scale_pos r) z

def infiniteTreeY {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι):ℕ→ℕ→Plane→ℂ
  | 0,k,z=>infiniteTreeχ D S 0 k z*(∑'i:ι,if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0)
  | r+1,k,z=>infiniteTreeχ D S (r+1) k z*∑j∈Finset.range D.T.branching,infiniteTreeY D S r (D.T.child k j) z

def infiniteTreeEnergy {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(r k:ℕ):ℝ≥0∞:=
    weightedSix (infiniteTreeY D S r k) (infiniteTreeWeight D S r k)

theorem partialTree_leaf_sum {ι α:Type*}[AddCommMonoid α](D:CFJLZTreeData ι)(S:Set ι)(s:Finset ι)
    (r k:ℕ)(f:ι→α):
    ∑i∈(partialTree D S s).active r k,f i=∑i∈s,if i∈S ∧ D.leaf i∈D.T.block r k then f i else 0:=by
  rw [show (partialTree D S s).active r k=s.filter (fun i=>i∈S ∧ D.leaf i∈D.T.block r k) by
    ext i
    constructor
    · intro hi
      have h₁:=Finset.mem_filter.mp hi
      have h₂:=Finset.mem_filter.mp h₁.1
      exact Finset.mem_filter.mpr ⟨h₂.1,h₂.2,h₁.2⟩
    · intro hi
      have h₁:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₁.1,h₁.2.1⟩,h₁.2.2⟩]
  exact Finset.sum_filter _ _

theorem infiniteTreeMassWeight_tendsto {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0)):
    ∀r k z,Tendsto (fun s:Finset ι=>(partialTree D S s).mass r k z) atTop (𝓝 (infiniteTreeMass D S r k z)) ∧
      Tendsto (fun s:Finset ι=>(partialTree D S s).weight r k z) atTop (𝓝 (infiniteTreeWeight D S r k z)):=by
  intro r
  induction r with
  |zero=>
    intro k z
    have h:Tendsto (fun s:Finset ι=>(partialTree D S s).mass 0 k z) atTop (𝓝 (infiniteTreeMass D S 0 k z)):=by
      change Tendsto (fun s:Finset ι=>∑i∈(partialTree D S s).active 0 k,D.p i*D.w i z) atTop _
      simp only [partialTree_leaf_sum,infiniteTreeMass]
      exact (hs k z).hasSum
    exact ⟨h,h.min tendsto_const_nhds⟩
  |succ r ih=>
    intro k z
    have h:Tendsto (fun s:Finset ι=>(partialTree D S s).mass (r+1) k z) atTop
        (𝓝 (infiniteTreeMass D S (r+1) k z)):=by
      change Tendsto (fun s:Finset ι=>∑j∈Finset.range D.T.branching,(partialTree D S s).weight r (D.T.child k j) z) atTop _
      unfold infiniteTreeMass
      exact tendsto_finsetSum _ (fun j hj=>(ih _ z).2)
    exact ⟨h,h.min tendsto_const_nhds⟩

theorem partialTree_mass_weight_mono {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z):
    ∀r k z,Monotone (fun s:Finset ι=>(partialTree D S s).mass r k z) ∧
      Monotone (fun s:Finset ι=>(partialTree D S s).weight r k z):=by
  intro r
  induction r with
  |zero=>
    intro k z
    have hm:Monotone (fun s:Finset ι=>(partialTree D S s).mass 0 k z):=by
      intro s t hst
      change (∑i∈(partialTree D S s).active 0 k,D.p i*D.w i z)≤∑i∈(partialTree D S t).active 0 k,D.p i*D.w i z
      simp only [partialTree_leaf_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun i hi hnot=>by split_ifs with h; exact mul_nonneg (hp i h.1) (hw i h.1 z); exact le_rfl)
    exact ⟨hm,fun s t hst=>min_le_min (hm hst) le_rfl⟩
  |succ r ih=>
    intro k z
    have hm:Monotone (fun s:Finset ι=>(partialTree D S s).mass (r+1) k z):=by
      intro s t hst
      change (∑j∈Finset.range D.T.branching,(partialTree D S s).weight r (D.T.child k j) z)≤
        ∑j∈Finset.range D.T.branching,(partialTree D S t).weight r (D.T.child k j) z
      exact Finset.sum_le_sum fun j hj=>(ih _ z).2 hst
    exact ⟨hm,fun s t hst=>min_le_min (hm hst) le_rfl⟩

theorem partialTree_mass_le_limit {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z)
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (r k:ℕ)(z:Plane)(s:Finset ι):
    (partialTree D S s).mass r k z ≤ infiniteTreeMass D S r k z ∧
    (partialTree D S s).weight r k z ≤ infiniteTreeWeight D S r k z:=by
  have hm:=partialTree_mass_weight_mono D S hp hw r k z
  have ht:=infiniteTreeMassWeight_tendsto D S hs r k z
  exact ⟨ge_of_tendsto ht.1 (eventually_atTop.2 ⟨s,fun t ht=>hm.1 ht⟩),
    ge_of_tendsto ht.2 (eventually_atTop.2 ⟨s,fun t ht=>hm.2 ht⟩)⟩

end
end R532.Decoupling
