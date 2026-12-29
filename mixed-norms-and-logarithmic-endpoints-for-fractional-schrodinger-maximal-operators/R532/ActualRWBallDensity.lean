module
public import R532.ActualRWMultiscaleRichness

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwCellUnion (P:Finset (ℤ×ℤ))(δ:ℝ):Set ℂ:=
  ⋃p∈P,rwComplexPoint '' rwCell δ p

def rwMeetingCells (P:Finset (ℤ×ℤ))(δ r:ℝ)(z:ℂ):Finset (ℤ×ℤ):=
  P.filter (fun p=>(rwComplexPoint '' rwCell δ p∩Metric.ball z r).Nonempty)

/-- The actual dyadic cells meeting the intersection of the geometric
union with the Euclidean ball are precisely these original labels.
This is the literal ball-covering count of RW Definition 1.3. -/
theorem rwMeetingCells_exact {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(r:ℝ)(z:ℂ)(p:ℤ×ℤ):
    p∈rwMeetingCells P δ r z↔
      (rwComplexPoint '' rwCell δ p∩(rwCellUnion P δ∩Metric.ball z r)).Nonempty:=by
  constructor
  · intro hp
    obtain ⟨hpP,x,hx,hB⟩:=Finset.mem_filter.mp hp
    exact ⟨x,hx,Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hpP,hx⟩⟩,hB⟩
  · rintro ⟨x,⟨u,hu,rfl⟩,hx,hB⟩
    obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hvP,hv⟩:=Set.mem_iUnion.mp hv
    obtain ⟨w,hw,he⟩:=hv
    have he':w=u:=Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)
    have huv:p=v:=rwCell_coord_unique hδ hu (he' ▸ hw)
    exact Finset.mem_filter.mpr ⟨huv ▸ hvP,⟨rwComplexPoint u,Set.mem_image_of_mem _ hu,hB⟩⟩

def rwBallDensity (P:Finset (ℤ×ℤ))(δ s C:ℝ):Prop:=
  ∀z:ℂ,∀r:ℝ,δ ≤ r → r ≤ 1→((rwMeetingCells P δ r z).card:ℝ)≤C*r^s*P.card

theorem rwBallDensity_to_parent {δ s C:ℝ}(hδ:0<δ)(hs0:0 ≤ s)(hs2:s ≤ 2)(hC:1 ≤ C)
    (P:Finset (ℤ×ℤ))(h:rwBallDensity P δ s C){S:ℕ}(hS:0<S)(hWidth:(S:ℝ)*δ≤1)
    (q:ℤ×ℤ):
    ((P.filter (fun p=>rwParent S p=q)).card:ℝ)≤4*C*((S:ℝ)*δ)^s*P.card:=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hDS:δ≤ρ:=by
    have H:1≤(S:ℝ):=by exact_mod_cast hS
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H hδ.le
  let U:=P.filter (fun p=>rwParent S p=q)
  by_cases hsmall:2*ρ≤1
  · let z:=rwComplexPoint (ρ*q.1,ρ*q.2)
    have hSub:U⊆rwMeetingCells P δ (2*ρ) z:=by
      intro p hp
      obtain ⟨hpP,hpQ⟩:=Finset.mem_filter.mp hp
      let v:ℝ×ℝ:=(δ*p.1,δ*p.2)
      have hv:v∈rwCell δ p:=rwCell_lower_mem hδ p
      have hvQ:v∈rwCell ρ q:=by rw [←hpQ];exact rwCell_parent hδ hS p hv
      have hZ:(ρ*q.1,ρ*q.2)∈rwCell ρ q:=rwCell_lower_mem hρ q
      exact Finset.mem_filter.mpr ⟨hpP,⟨rwComplexPoint v,Set.mem_image_of_mem _ hv,
        rwCell_diameter hρ hvQ hZ⟩⟩
    have hCount:(U.card:ℝ)≤(rwMeetingCells P δ (2*ρ) z).card:=by exact_mod_cast Finset.card_le_card hSub
    have H:=h z (2*ρ) (by linarith only [hDS,hρ]) hsmall
    have hTwo:(2:ℝ)^s≤4:=by
      have HH:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs2
      exact HH.trans_eq (by norm_num [Real.rpow_two])
    refine hCount.trans (H.trans ?_)
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hρ.le]
    calc
      _≤C*(4*ρ^s)*P.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hρ.le _)) (zero_le_one.trans hC)) (Nat.cast_nonneg _)
      _=_:=by ring
  · have hPow:ρ^2≤ρ^s:=by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hWidth hs2
    have hρhalf:1/2<ρ:=by linarith only [lt_of_not_ge hsmall]
    have hρsq:1≤4*ρ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hρhalf.le) (show 0≤ρ+1/2 by positivity)]
    have hUp:1≤4*C*ρ^s:=by
      calc
        _≤4*ρ^2:=hρsq
        _≤4*ρ^s:=mul_le_mul_of_nonneg_left hPow (by norm_num)
        _≤4*C*ρ^s:=by
          have H:=mul_le_mul_of_nonneg_right hC (show 0≤4*ρ^s by positivity)
          nlinarith only [H]
    have hCard:(U.card:ℝ)≤P.card:=by exact_mod_cast Finset.card_filter_le _ _
    exact hCard.trans ((mul_le_mul_of_nonneg_right hUp (Nat.cast_nonneg _)).trans_eq' (one_mul _))

end
end R532
