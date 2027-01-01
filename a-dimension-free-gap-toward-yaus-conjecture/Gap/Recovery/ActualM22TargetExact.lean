module
public import Gap.Recovery.ActualPhaseP31FixedAngleComparison
public import Gap.Endpoint.FixedResolvedOriginalEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{hn:0<n}
  {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s δ M B:ℝ}

theorem actual_M22_target_exact
    (hs:0<s)(hδ:0<δ)(hB:0≤B)(hBM:B≤M)(Wg:Lp ℝ 2 (weighted ρ))
    (hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm Wg
    actualM22Target u M=ᵐ[round n] fun x=>(roundH2Value u x)^2:=by
  intro u
  obtain ⟨_,hBound,_,_,_,_⟩:=fixed_resolved_original_energy hn p pair hs hδ hB Wg hWg hG hGB
  filter_upwards [hBound] with x hx
  have h:=pow_le_pow_left₀ (abs_nonneg _) (hx.1.trans hBM) 2
  change min (M^2) ((roundH2Value u x)^2)=(roundH2Value u x)^2
  exact min_eq_right (by simpa only [sq_abs] using h)
end YauGap.Recovery
