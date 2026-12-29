module
public import R532.ActualWWUniformSubpower
public import R532.ActualCFJLZGridScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem ww_dyadicAncestor_level (m N k:ℕ)(hk:k≤N):
    m*(N-k)+m*k=m*N:=by rw [←Nat.mul_add,Nat.sub_add_cancel hk]

theorem ww_dyadicPhysical_ancestor_iff {m N k p i:ℕ}(hk:k≤N)
    (hi:i<4^(m*N))(hp:p<4^(m*(N-k))){z:ℝ×ℝ}
    (hz:z∈cfjlzGridCell (m*N) i):
    z∈cfjlzGridCell (m*(N-k)) p ↔ i/(4^m)^k=p:=by
  let l:=m*k
  let j:=m*(N-k)
  let q:=i/4^l
  have hL:j+l=m*N:=ww_dyadicAncestor_level m N k hk
  have hq:q<4^j:=by
    unfold q
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rwa [←pow_add,hL]
  have hz':z∈cfjlzGridCell j q:=by
    apply cfjlzGridCell_ancestor_subset j l i
    rwa [hL]
  have hPow:(4^m)^k=4^l:=by rw [←pow_mul]
  rw [hPow]
  change z∈cfjlzGridCell j p ↔ q=p
  constructor
  · intro hzP
    obtain ⟨hx,hy⟩:=cfjlzGridCell_coord_unique hz' hzP
    exact cfjlzGrid_injective j hq hp hx hy
  · intro h;exact h ▸ hz'

theorem ww_dyadic_loss_identity (m N:ℕ)(ε:ℝ):
    ((4^m:ℕ):ℝ)^(ε/2*(N:ℝ))=(cfjlzGridSide (m*N))^(-ε):=by
  rw [Nat.cast_pow]
  change ((4:ℝ)^m)^(ε/2*(N:ℝ))=_
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  unfold cfjlzGridSide
  rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,Real.rpow_neg (by positivity),div_inv_eq_mul,one_mul,
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  push_cast
  ring

/-- Genuine plane dyadic uniformization: the selected physical points
are untouched, all nonempty chosen coarse dyadic squares have exactly
equal selected leaf counts at their level, and the lost power of the
physical resolution is arbitrary when the grouping factor is large. -/
theorem ww_uniform_planar_dyadic {ε:ℝ}(hε:0<ε):
    ∃M₀:ℕ,∀m:ℕ,M₀≤4^m→∀N:ℕ,∀S:Finset ℕ,∀z:ℕ→ℝ×ℝ,
      (∀i∈S,i<4^(m*N)∧z i∈cfjlzGridCell (m*N) i)→
      ∃T⊆S,(S.card:ℝ)≤(cfjlzGridSide (m*N))^(-ε)*(T.card:ℝ)∧
        ∀k≤N,∃a:ℕ,0<a∧∀p<4^(m*(N-k)),
          (T.filter (fun i=>z i∈cfjlzGridCell (m*(N-k)) p)).card=0∨
          (T.filter (fun i=>z i∈cfjlzGridCell (m*(N-k)) p)).card=a:=by
  obtain ⟨M₀,hM₀,hUniform⟩:=ww_uniform_tree_subpower (show 0<ε/2 by positivity)
  refine ⟨M₀,?_⟩
  intro m hm N S z hz
  obtain ⟨T,hT,hReg,hMass⟩:=hUniform (4^m) hm N S
  rw [ww_dyadic_loss_identity] at hMass
  refine ⟨T,hT,hMass,?_⟩
  intro k hk
  obtain ⟨a,ha,hA⟩:=wwUniformLeafCard hReg k hk
  refine ⟨a,ha,?_⟩
  intro p hp
  have he:T.filter (fun i=>z i∈cfjlzGridCell (m*(N-k)) p)=
      T.filter (fun i=>i/(4^m)^k=p):=by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1,(ww_dyadicPhysical_ancestor_iff hk (hz i (hT h.1)).1 hp (hz i (hT h.1)).2).1 h.2⟩
    · intro h
      exact ⟨h.1,(ww_dyadicPhysical_ancestor_iff hk (hz i (hT h.1)).1 hp (hz i (hT h.1)).2).2 h.2⟩
  rw [he]
  by_cases h:p∈wwNodeSet (4^m) T k
  · exact Or.inr (hA p h)
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)

end
end R532
