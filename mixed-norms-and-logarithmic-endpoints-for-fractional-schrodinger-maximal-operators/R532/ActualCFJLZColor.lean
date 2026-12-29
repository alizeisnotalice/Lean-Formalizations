module
public import R532.ActualCFJLZGridCells

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzGridColor (k i:ℕ):Fin 3×Fin 3:=
  (⟨cfjlzGridX k i%3,by omega⟩,⟨cfjlzGridY k i%3,by omega⟩)

theorem cfjlzGrid_largest_color (k:ℕ)(S:Finset ℕ):
    ∃c:Fin 3×Fin 3,S.card≤9*((S.filter (fun i=>cfjlzGridColor k i=c)).card):=by
  have hSum:S.card=∑ c:Fin 3×Fin 3,(S.filter (fun i=>cfjlzGridColor k i=c)).card:=
    Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_univ _)
  by_contra! h
  have ha:(∑ c:Fin 3×Fin 3,9*(S.filter (fun i=>cfjlzGridColor k i=c)).card)<∑ c:Fin 3×Fin 3,S.card:=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c hc=>h c)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.reduceMul,nsmul_eq_mul,←Finset.mul_sum,←hSum] at ha
  omega

theorem cfjlzGridColor_coord_distance {k i j:ℕ}(hi:i<4^k)(hj:j<4^k)(hij:i≠j)
    (hc:cfjlzGridColor k i=cfjlzGridColor k j):
    cfjlzGridX k i+3≤cfjlzGridX k j ∨ cfjlzGridX k j+3≤cfjlzGridX k i ∨
    cfjlzGridY k i+3≤cfjlzGridY k j ∨ cfjlzGridY k j+3≤cfjlzGridY k i:=by
  have hX:=congrArg (fun c:Fin 3×Fin 3=>c.1.val) hc
  have hY:=congrArg (fun c:Fin 3×Fin 3=>c.2.val) hc
  change cfjlzGridX k i%3=cfjlzGridX k j%3 at hX
  change cfjlzGridY k i%3=cfjlzGridY k j%3 at hY
  by_contra! h
  have hx:cfjlzGridX k i=cfjlzGridX k j:=by omega
  have hy:cfjlzGridY k i=cfjlzGridY k j:=by omega
  exact hij (cfjlzGrid_injective k hi hj hx hy)

/-- A single one of the nine modular classes is truly separated in the
Euclidean plane (indeed in the max product metric). -/
theorem cfjlzGridColor_separated {k i j:ℕ}(hi:i<4^k)(hj:j<4^k)(hij:i≠j)
    (hc:cfjlzGridColor k i=cfjlzGridColor k j){z w:ℝ×ℝ}
    (hz:z∈cfjlzGridCell k i)(hw:w∈cfjlzGridCell k j):
    (2:ℝ)/2^k≤dist z w:=by
  have hD:0<(2:ℝ)^k:=by positivity
  have H{a b:ℕ}{x y:ℝ}(ha:a+3≤b)
      (hx:x∈Ico ((a:ℝ)/2^k) ((a+1:ℝ)/2^k))
      (hy:y∈Ico ((b:ℝ)/2^k) ((b+1:ℝ)/2^k)): (2:ℝ)/2^k≤dist x y:=by
    have ha':(a+3:ℝ)≤b:=by exact_mod_cast ha
    rw [Real.dist_eq]
    have h₁:=((lt_div_iff₀ hD).mp hx.2)
    have h₂:=((div_le_iff₀ hD).mp hy.1)
    have hxy:x<y:=by
      apply lt_of_mul_lt_mul_right _ hD.le
      linarith only [ha',h₁,h₂]
    rw [abs_of_neg (sub_neg.mpr hxy)]
    apply (div_le_iff₀ hD).2
    nlinarith only [ha',h₁,h₂]
  rw [Prod.dist_eq]
  rcases cfjlzGridColor_coord_distance hi hj hij hc with h|h|h|h
  · exact (H h hz.1 hw.1).trans (le_max_left _ _)
  · exact (show (2:ℝ)/2^k≤dist z.1 w.1 by simpa only [dist_comm] using H h hw.1 hz.1).trans (le_max_left _ _)
  · exact (H h hz.2 hw.2).trans (le_max_right _ _)
  · exact (show (2:ℝ)/2^k≤dist z.2 w.2 by simpa only [dist_comm] using H h hw.2 hz.2).trans (le_max_right _ _)

end
end R532
