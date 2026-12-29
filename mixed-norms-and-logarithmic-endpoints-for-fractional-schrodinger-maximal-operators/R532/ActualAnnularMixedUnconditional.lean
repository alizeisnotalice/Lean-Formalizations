module
public import R532.ActualAnnularMixedCubic
public import R532.ActualAnnularBroadUnconditional

@[expose] public section
namespace R532
open Set CFJLZSelection
open scoped ContDiff
noncomputable section

theorem annular_actual_broad_law (C:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):AnnularBroadLaw C c:=by
  intro d ζ hd hζ
  obtain ⟨b,hb,Cb,hCb,K₀,hK₀,hAt⟩:=annular_broad_unconditional C c d ζ hC hC₀ hC₁ hc hd hζ
  exact ⟨b,hb.1,Cb,hCb,K₀,hAt⟩

theorem annular_actual_mixed (C:ℕ→ℝ)(c W p:ℝ)(hc:0<c)(hW:1≤W)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,MixedGlobalMassBound C c W p χ J:=
  mixed_global_mass_of_broad C c W p hc hW hp hp3 hC hC₀ hC₁ (annular_actual_broad_law C c hc hC hC₀ hC₁) χ hχ hBand

theorem annular_actual_cubic (C:ℕ→ℝ)(c W q:ℝ)(hc:0<c)(hW:1≤W)(hq:3<q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,CubicWeakMassBound C c W q χ J:=
  cubic_weak_mass_of_broad C c W q hc hW hq hC hC₀ hC₁ (annular_actual_broad_law C c hc hC hC₀ hC₁) χ hχ hBand

end
end R532
