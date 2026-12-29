module
public import R532.ActualAnnularGraphBroadUniformAt
public import R532.ActualCFJLZBroadUnconditional

@[expose] public section
namespace R532
open Set MeasureTheory Filter CFJLZSelection
open scoped ENNReal NNReal
noncomputable section

/-- Exact sharp dyadic broad input of §3, from the actual unconditional
external CFJLZ Proposition 2.2. The loss parameter and narrowness
exponent are fixed before the scale threshold. -/
theorem annular_broad_unconditional (C:ℕ→ℝ)(c d ζ:ℝ)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    (hc:0<c)(hd:0<d)(hζ:0<ζ):
    ∃b∈Ioo (0:ℝ) 1,∃Cb>0,∃K₀≥2,∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K:=by
  obtain ⟨γ,hγ,b,hb,Cb,hCb,Ctest,hCt,hBroad⟩:=
    actual_CFJLZ_prop22 d hd C c hc hC hC₀ hC₁ (9/8) (by norm_num)
      (min (ζ/2) 1) (lt_min (by linarith) zero_lt_one)
  have hγζ:γ<ζ:=lt_of_le_of_lt (hγ.2.trans (min_le_left _ _)) (by linarith)
  have hγ1:γ≤1:=hγ.2.trans (min_le_right _ _)
  obtain ⟨K₀,hK,hAt⟩:=AnnularGraph.sharpBroadAt_uniform C Ctest hCt d γ b Cb c ζ hd.le hCb hζ hγ.1 hγζ hγ1 hb.1 hb.2 hBroad
  exact ⟨b,hb,Cb,hCb,K₀,hK,hAt⟩

end
end R532
