module

public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Endpoint.PhysicalCoefficientStage
public import Gap.Endpoint.CommonWeightSupports

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Recovery
open scoped ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Each sign of the actual paired obstacle gives one physical
summand in (P:9), with the same auxiliary heat and threshold. -/
def signedCommonObstacle (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε θ M : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (q up un : RoundDomain n)
    (hQ : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (h : PairedObstacleEquations hn p pair s ε q up un) (positive : Bool) :
    CommonObstacle hn p pair s :=
  if positive then
    ⟨ε,θ,M,hε,hθ,hM,up,q,hQ,h.1⟩
  else
    ⟨ε,θ,M,hε,hθ,hM,un,-q,
      by
        rw [map_neg]
        filter_upwards [Lp.coeFn_neg (weightedH2Value p q),hQ] with x hx hQx
        rwa [hx,Pi.neg_apply,abs_neg],
      h.2⟩

/-- The active orders, each upper amplitude tail and both signs. -/
def commonOrderIndices (J i : ℕ) (N : ℕ → ℕ) : Finset (ℕ × (ℕ × Bool)) :=
  (Finset.Icc 2 J).biUnion fun j =>
    ((Finset.Ico i (N j)).product Finset.univ).map
      ⟨Prod.mk j,(fun _ _ h => (Prod.mk.inj h).2)⟩

theorem mem_commonOrderIndices {J i : ℕ} {N : ℕ → ℕ} {j l : ℕ} {b : Bool} :
    (j,l,b) ∈ commonOrderIndices J i N ↔ j ∈ Finset.Icc 2 J ∧ l ∈ Finset.Ico i (N j) := by
  constructor
  · intro h
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hk'
    change (k,u)=(j,l,b) at he
    cases he
    exact ⟨hk,(Finset.mem_product.mp hu).1⟩
  · rintro ⟨hj,hl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j,hj,Finset.mem_map.mpr ⟨(l,b),?_,rfl⟩⟩
    exact Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩

/-- This positive upper time depends on the prescribed finite orders,
before any varying input. Label 1 supplies a value for the empty case. -/
def commonOrderUpperTime (ε : ℕ → ℝ) (J : ℕ) : ℝ :=
  (insert 1 (Finset.Icc 2 J)).inf' (Finset.insert_nonempty _ _) (fun j => (ε j)^2/32)

theorem commonOrderUpperTime_pos (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (J : ℕ) :
    0 < commonOrderUpperTime ε J := by
  apply (Finset.lt_inf'_iff _).mpr
  intro j _
  exact div_pos (sq_pos_of_pos (hε j)) (by norm_num)

theorem commonOrderUpperTime_le (ε : ℕ → ℝ) (J : ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 2 J) :
    commonOrderUpperTime ε J ≤ (ε j)^2/32 :=
  Finset.inf'_le (fun j => (ε j)^2/32) (Finset.mem_insert_of_mem hj)

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}

/-- The actual finite family used by the corrected common heat. -/
def commonOrderedSources (J i : ℕ) (N : ℕ → ℕ) (c ε : ℕ → ℝ)
    (hc : ∀ j, 0 < c j) (hε : ∀ j, 0 < ε j)
    (O : ℕ × (ℕ × Bool) → CommonObstacle hn p pair s)
    (hTime : ∀ z ∈ commonOrderIndices J i N, (O z).ε = ε z.1)
    (hNonzero : ∃ z ∈ commonOrderIndices J i N, weightedH2Value p (O z).q ≠ 0) :
    CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool)) where
  indices := commonOrderIndices J i N
  c z := c z.1
  positive z _ := hc z.1
  component := O
  U := commonOrderUpperTime ε J
  U_pos := commonOrderUpperTime_pos ε hε J
  within_times z hz := by
    rw [hTime z hz]
    exact commonOrderUpperTime_le ε J (mem_commonOrderIndices.mp hz).1
  nontrivial := hNonzero

/-- The packaged common weight has exactly the paper's order, upper
tail and sign sums. -/
theorem commonOrderedSources_weight (J i : ℕ) (N : ℕ → ℕ) (c ε : ℕ → ℝ)
    (hc : ∀ j, 0 < c j) (hε : ∀ j, 0 < ε j)
    (O : ℕ × (ℕ × Bool) → CommonObstacle hn p pair s)
    (hTime : ∀ z ∈ commonOrderIndices J i N, (O z).ε = ε z.1)
    (hNonzero : ∃ z ∈ commonOrderIndices J i N, weightedH2Value p (O z).q ≠ 0)
    (x : Amb n) :
    (commonOrderedSources J i N c ε hc hε O hTime hNonzero).weight x =
      ∑ j ∈ Finset.Icc 2 J, c j*∑ l ∈ Finset.Ico i (N j),
        ((O (j,l,true)).weight x+(O (j,l,false)).weight x) := by
  change (∑ z ∈ commonOrderIndices J i N,c z.1*(O z).weight x) = _
  rw [commonOrderIndices,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_map]
    change (∑ q ∈ Finset.Ico i (N j) ×ˢ (Finset.univ : Finset Bool),c j*(O (j,q)).weight x)=_
    rw [Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Fintype.sum_bool,mul_add]
  · intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro z hzj hzk
    rcases Finset.mem_map.mp hzj with ⟨q,hq,rfl⟩
    rcases Finset.mem_map.mp hzk with ⟨q',hq',hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

end YauGap.Endpoint
