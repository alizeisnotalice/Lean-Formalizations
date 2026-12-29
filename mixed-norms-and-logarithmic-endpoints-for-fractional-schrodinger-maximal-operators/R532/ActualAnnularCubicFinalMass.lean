module
public import R532.ActualAnnularGlobalMass

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff Topology
noncomputable section

/-- Literal cubic mass (unrestricted input/output supports) and
supremum estimates, discharging the local recursion and all spatial
partition premises. The external broad input is explicit. -/
theorem cubic_global_mass_of_broad (C:ℕ→ℝ)(c W d b Cb ζ ε K₀:ℝ)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hc:0<c)
    (hW:1≤W)(hd:0≤d)(hdε:d≤ε/4)(hb:0<b)(hCb:0<Cb)(hζ:0<ζ)(hζε:ζ≤ε/10000)
    (hε:0<ε)(hε1:ε<1/20)
    (hAt:∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J>0,CubicGlobalMassBound C c W ε χ J:=by
  have hBand₀:∀ξ∉Icc (-9/8:ℝ) (9/8),localFrequencyCutoff ξ=0:=by
    intro ξ hξ
    by_contra h
    have HH:=localFrequencyCutoff_support h
    exact hξ ⟨by linarith[HH.1],by linarith[HH.2]⟩
  obtain ⟨D,B,H,hD,hB,hH,_,hχBound⟩:=cubic_cutoff_bounds χ hχ hBand
  obtain ⟨D₀,B₀,H₀,hD₀,hB₀,hH₀,_,hχ₀Bound⟩:=cubic_cutoff_bounds localFrequencyCutoff localFrequencyCutoff_smooth hBand₀
  let d₁:=max D D₀
  let b₁:=max B B₀
  let h₁:=max H H₀
  have hd₁:0<d₁:=hD.trans_le (le_max_left _ _)
  have hb₁:0≤b₁:=hB.trans (le_max_left _ _)
  have hh₁:0≤h₁:=hH.le.trans (le_max_left _ _)
  obtain ⟨q,hq⟩:=hχBound d₁ (le_max_left _ _) b₁ (le_max_left _ _) h₁ (le_max_left _ _)
  obtain ⟨q₀,hq₀⟩:=hχ₀Bound d₁ (le_max_right _ _) b₁ (le_max_right _ _) h₁ (le_max_right _ _)
  let Q:=max 1 (cubicRetainFactor C)
  have hQ:1≤Q:=le_max_left _ _
  have hQ₀:cubicRetainFactor C≤Q:=le_max_right _ _
  obtain ⟨A,hA,hLoc⟩:=cubic_local_mass_of_broad C c W Q d₁ b₁ h₁ d b Cb ζ ε K₀
    hC hC₀ hC₁ hc hW hQ hQ₀ hd₁ hb₁ hh₁ hd hdε hb hCb hζ hζε hε hε1 q₀ hq₀ hAt
  obtain ⟨J,hJ,hBound⟩:=cubic_global_mass_of_local C c W Q d₁ b₁ h₁ ε A
    hC hc hW hQ hQ₀ hd₁.le hε hε1 hA.le hLoc q
  rw[hq] at hBound
  refine ⟨J+1,by linarith,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf
  exact (hBound E hE hVol G hGW φ hφ hφM hComp f hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg measureReal_nonneg _))
      (Real.rpow_nonneg (by linarith[G.hR]) _)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _))

end
end R532
