module
public import R532.ActualSPGridEntropy
public import R532.ActualOSWStripPairs
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- The occupied grid has not replaced actual Euclidean covering entropy:
a minimal genuine external cover of the finite real set exists. -/
theorem spCover_minimal (δ:ℝ≥0)(X:Finset ℝ):
    ∃ V:Finset ℝ,Metric.IsCover δ (X:Set ℝ) (V:Set ℝ)∧
      (V.card:ℕ∞)=Metric.externalCoveringNumber δ (X:Set ℝ):=by
  let S:Type:={C:Set ℝ // Metric.IsCover δ (X:Set ℝ) C}
  letI : Nonempty S:=⟨⟨X,Metric.IsCover.refl δ (X:Set ℝ)⟩⟩
  obtain ⟨V,hV⟩:=ENat.exists_eq_iInf (fun W:S=>W.val.encard)
  have he:V.val.encard=Metric.externalCoveringNumber δ (X:Set ℝ):=by
    rw [hV,Metric.externalCoveringNumber,iInf_subtype]
  have hFin:V.val.Finite:=Set.finite_of_encard_le_coe (k:=X.card)
    (he.le.trans ((Metric.externalCoveringNumber_le_encard_self (ε:=δ) (X:Set ℝ)).trans_eq (by simp)))
  exact ⟨hFin.toFinset,by simpa using V.property,by rw [←hFin.encard_eq_coe_toFinset_card,he]⟩

/-- Genuine physical radius cover constructed from actual grid endpoints. -/
theorem spCover_grid (δ:ℝ≥0)(hδ:0<δ)(X:Finset ℝ):
    Metric.externalCoveringNumber δ (X:Set ℝ) ≤ ((spGrid δ X).card:ℕ∞):=by
  let C:Finset ℝ:=(spGrid δ X).image (fun z:ℤ=>(δ:ℝ)*(z:ℝ))
  have hR:0<(δ:ℝ):=hδ
  have hCov:Metric.IsCover δ (X:Set ℝ) (C:Set ℝ):=by
    intro x hx
    have hG:spFloor (δ:ℝ) x∈spGrid (δ:ℝ) X:=Finset.mem_image_of_mem (spFloor δ) hx
    refine ⟨(δ:ℝ)*(spFloor δ x:ℝ),?_,?_⟩
    · change (δ:ℝ)*(spFloor δ x:ℝ)∈C
      exact (Finset.mem_image_of_mem (fun z:ℤ=>(δ:ℝ)*(z:ℝ)) hG)
    change edist x ((δ:ℝ)*spFloor δ x) ≤ δ
    rw [edist_le_coe]
    change dist x ((δ:ℝ)*spFloor δ x) ≤ (δ:ℝ)
    rw [Real.dist_eq]
    have hE:=spFloor_error hR x
    exact abs_le.mpr ⟨by linarith only [hE.1,hR],by nlinarith only [hE.2]⟩
  apply hCov.externalCoveringNumber_le_encard.trans
  simp only [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Finset.card_image_le (s:=spGrid (δ:ℝ) X) (f:=fun z:ℤ=>(δ:ℝ)*z))

/-- At most five occupied grid cells per closed physical radius ball. -/
theorem spGrid_cover_upper {δ:ℝ≥0}(hδ:0<δ)(X C:Finset ℝ)
    (hCov:Metric.IsCover δ (X:Set ℝ) (C:Set ℝ)):
    (spGrid δ X).card ≤ 5*C.card:=by
  let I (c:ℝ):=Finset.Icc (spFloor δ c-2) (spFloor δ c+2)
  have hCard (c:ℝ):(I c).card=5:=by dsimp [I];rw [Int.card_Icc];omega
  have hSub:spGrid δ X ⊆ C.biUnion I:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨c,hc,hDist⟩:=hCov (show x∈(X:Set ℝ) from hx)
    change edist x c ≤ δ at hDist
    rw [edist_le_coe] at hDist
    have hd:|x-c| ≤ (δ:ℝ):=by
      change dist x c ≤ (δ:ℝ) at hDist
      simpa only [Real.dist_eq] using hDist
    have hR:0<(δ:ℝ):=hδ
    have H:=spFloor_close hR hR.le hd
    rw [div_self hR.ne'] at H
    obtain ⟨h1,h2⟩:=abs_le.mp H
    have hI:spFloor δ x∈I c:=Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (spFloor δ c:ℝ)-2 ≤ (spFloor δ x:ℝ) by linarith only [h1]),by exact_mod_cast (show (spFloor δ x:ℝ) ≤ (spFloor δ c:ℝ)+2 by linarith only [h2])⟩
    exact Finset.mem_biUnion.mpr ⟨c,hc,hI⟩
  apply (Finset.card_le_card hSub).trans
  exact (Finset.card_biUnion_le).trans_eq (by simp [hCard,Nat.mul_comm])

theorem spGrid_metric_cover {δ:ℝ≥0}(hδ:0<δ)(X:Finset ℝ):
    Metric.externalCoveringNumber δ (X:Set ℝ) ≤ ((spGrid δ X).card:ℕ∞)∧
    ((spGrid δ X).card:ℕ∞) ≤ 5*Metric.externalCoveringNumber δ (X:Set ℝ):=by
  obtain ⟨C,hC,hE⟩:=spCover_minimal δ X
  refine ⟨spCover_grid δ hδ X,?_⟩
  rw [←hE]
  exact_mod_cast (spGrid_cover_upper hδ X C hC)

end
end R532
