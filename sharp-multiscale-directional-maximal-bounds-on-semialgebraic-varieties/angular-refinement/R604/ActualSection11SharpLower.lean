module
public import R604.ActualPlanarDimensionZeroBranch
public import R604.ActualMainLower

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The mathematical assertion of original Section 11, with the
same canonical projective carrier, every N≥1, both actual
centered line and truncated Hilbert maxima, and dimension-only
constant. The proof uses genuine coordinate projective grids
and the true linear split/Haar test transfer (a different
proof organization from the manuscript). -/
theorem actual_section11_sharp_lower (n:ℕ):
    ∃c:ℝ,0<c∧∀D k N:ℕ,1≤N→∀Z:Set (Ambient (n+1)),
      ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineMaximal 2∧
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
  obtain ⟨c,hc,H⟩:=actual_main_lower_two n
  exact ⟨c,hc,fun D k N hN Z hZ=>H k N hN Z hZ.2.1 hZ.2.2.2⟩

/-- Exact lower assertions of original Section 13 for line
carriers (not its upper interpolation or plane counterpart). -/
theorem actual_section13_line_lower (n k:ℕ) (hk:2≤k) {p:ℝ}(hp:1<p)(hp2:p<2):
    ∃c:ℝ,0<c∧∀D N:ℕ,1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*(N:ℝ)^((((k:ℝ)+1)/p-1)/k))≤worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)∧
      ENNReal.ofReal (c*(N:ℝ)^((((k:ℝ)+1)/p-1)/k))≤worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p):=by
  obtain ⟨c,hc,H⟩:=actual_main_lower_p n k hk hp hp2
  exact ⟨c,hc,fun D N hN Z hZ=>H N hN Z hZ.2.1 hZ.2.2.2⟩

theorem actual_section13_line_weak_lower (n k:ℕ)(hk:0<k):
    ∃c:ℝ,0<c∧∀D N:ℕ,1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineMaximal∧
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineHilbertMaximal:=by
  obtain ⟨c,hc,H⟩:=actual_main_lower_weak n k hk
  exact ⟨c,hc,fun D N hN Z hZ=>H N hN Z hZ.2.1 hZ.2.2.2⟩

end
end R604
