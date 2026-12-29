module
public import R532.ActualRWTupleEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwLocalKatzTaoCount (P:Finset (ℤ×ℤ))(δ Δ s K:ℝ):Prop:=
  ∀z:ℂ,∀r:ℝ,δ ≤ r → r ≤ Δ →((rwMeetingCells P δ r z).card:ℝ)≤K*(r/δ)^s

theorem rwSquare_center_ball {Δ:ℝ}(hΔ:0<Δ)(o q:ℝ×ℝ)
    (hq:q∈Icc o.1 (o.1+Δ) ×ˢ Icc o.2 (o.2+Δ)):
    dist (rwComplexPoint q) (rwComplexPoint (o.1+Δ/2,o.2+Δ/2))<Δ:=by
  change dist (Complex.mk q.1 q.2) (Complex.mk (o.1+Δ/2) (o.2+Δ/2))<Δ
  rw [Complex.dist_mk,Real.sqrt_lt (by positivity : (0:ℝ)≤(q.1-(o.1+Δ/2))^2+(q.2-(o.2+Δ/2))^2) hΔ.le]
  have hX:|q.1-(o.1+Δ/2)| ≤Δ/2:=abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
  have hY:|q.2-(o.2+Δ/2)| ≤Δ/2:=abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hX₂:=pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hY₂:=pow_le_pow_left₀ (abs_nonneg _) hY 2
  rw [sq_abs] at hX₂ hY₂
  nlinarith only [hX₂,hY₂,sq_pos_of_pos hΔ]

theorem rwLocalKatzTao_global {δ Δ s K:ℝ}(hδ:0<δ)(hδΔ:δ≤Δ)(hs:0 ≤ s)(hK:0≤K)
    (P:Finset (ℤ×ℤ))(o:ℝ×ℝ)
    (hP:∀p∈P,rwCell δ p⊆Icc o.1 (o.1+Δ) ×ˢ Icc o.2 (o.2+Δ))
    (hG:rwLocalKatzTaoCount P δ Δ s K):rwKatzTaoCount P δ s K:=by
  have hΔ:0<Δ:=hδ.trans_le hδΔ
  let z:=rwComplexPoint (o.1+Δ/2,o.2+Δ/2)
  have hEq:rwMeetingCells P δ Δ z=P:=by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      exact Finset.mem_filter.mpr ⟨hp,⟨rwComplexPoint (rwCellCorner δ p),
        Set.mem_image_of_mem _ (rwCell_lower_mem hδ p),rwSquare_center_ball hΔ o _
          (hP p hp (rwCell_lower_mem hδ p))⟩⟩
  have hTotal:=hG z Δ hδΔ le_rfl
  rw [hEq] at hTotal
  intro x r hr
  by_cases h:r≤Δ
  · exact hG x r hr h
  · have hCard:=Finset.card_filter_le (s:=P) (fun p=>(rwComplexPoint '' rwCell δ p∩Metric.ball x r).Nonempty)
    have hCard':((rwMeetingCells P δ r x).card:ℝ)≤P.card:=by exact_mod_cast hCard
    exact hCard'.trans (hTotal.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg hΔ.le hδ.le) (div_le_div_of_nonneg_right (le_of_not_ge h) hδ.le) hs) hK))

end
end R532
