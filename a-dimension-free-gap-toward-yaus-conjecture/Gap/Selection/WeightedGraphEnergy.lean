module

public import Gap.Moving.WeightedInverse
public import Gap.Geometry.CorrectedSquare

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ}

/-- Gradient coordinate of the true round Sobolev graph. -/
def roundH2Gradient : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (roundH2 (round n) (round_support n)).subtypeL

/-- Round Green's identity on the closed graph follows by continuity
of the bilinear pairings and density of actual smooth jets. -/
theorem round_graph_green (hn : 0 < n) (u v : RoundDomain n) :
    ⟪roundH2Value u, roundH2D n v⟫_ℝ =
      ⟪roundH2Gradient u, roundH2Gradient v⟫_ℝ := by
  let S : Set (RoundDomain n × RoundDomain n) :=
    {p | ⟪roundH2Value p.1, roundH2D n p.2⟫_ℝ =
      ⟪roundH2Gradient p.1, roundH2Gradient p.2⟫_ℝ}
  have hClosed : IsClosed S :=
    isClosed_eq ((roundH2Value.continuous.comp continuous_fst).inner
      ((roundH2D n).continuous.comp continuous_snd))
      ((roundH2Gradient.continuous.comp continuous_fst).inner
        (roundH2Gradient.continuous.comp continuous_snd))
  let lift := fun f : Limit.SmoothSphereTests n => smoothRoundH2 (round n) (round_support n) f.val f.property
  have hDense : DenseRange lift := smoothRoundH2_denseRange (round_support n)
  change (u,v) ∈ S
  apply (closure_minimal ?_ hClosed) ((hDense.prodMap hDense) (u,v))
  rintro _ ⟨⟨f,g⟩,rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  have hg := Limit.SmoothSphereTests.smooth g
  have hF : roundH2Value (lift f) =ᵐ[round n] f.val :=
    (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hDx : roundH2D n (lift g) =ᵐ[round n] fun x => -lapS g.val x := roundH2D_smooth_ae hg
  have hGf : roundH2Gradient (lift f) =ᵐ[round n] gradS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp
  have hGg : roundH2Gradient (lift g) =ᵐ[round n] gradS g.val :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hg).continuous).coeFn_toLp
  change ⟪roundH2Value (lift f), roundH2D n (lift g)⟫_ℝ =
    ⟪roundH2Gradient (lift f), roundH2Gradient (lift g)⟫_ℝ
  rw [show ⟪roundH2Gradient (lift f), roundH2Gradient (lift g)⟫_ℝ =
    ⟪roundH2Gradient (lift g), roundH2Gradient (lift f)⟫_ℝ from real_inner_comm _ _,
    L2.inner_def, L2.inner_def]
  have hOut : (∫ x, ⟪roundH2Value (lift f) x, roundH2D n (lift g) x⟫_ℝ ∂round n) =
      -(∫ x, f.val x*lapS g.val x ∂round n) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hF,hDx] with x hx hy
    change ⟪roundH2Value (lift f) x, roundH2D n (lift g) x⟫_ℝ = _
    rw [hx,hy]
    change (-lapS g.val x)*f.val x = -(f.val x*lapS g.val x)
    ring
  have hGrad : (∫ x, ⟪roundH2Gradient (lift g) x, roundH2Gradient (lift f) x⟫_ℝ ∂round n) =
      ∫ x, ⟪gradS g.val x,gradS f.val x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    filter_upwards [hGf,hGg] with x hx hy
    change ⟪roundH2Gradient (lift g) x, roundH2Gradient (lift f) x⟫_ℝ = _
    rw [hx,hy]
  rw [hOut, hGrad, Geometry.round_green hn hg hf]

/-- Weighted Green identity for the literal operator `s ρ⁻¹D`.
Multiplication by the density cancels exactly inside the weighted inner
product. The formula holds on the physical closed graph. -/
theorem weighted_graph_green (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ) (s : ℝ) (u v : RoundDomain n) :
    ⟪weightedH2Value p u, weightedH2X p hPair.1.continuous s v⟫_ℝ =
      s*⟪roundH2Gradient u, roundH2Gradient v⟫_ℝ := by
  let τ := weighted ρ
  let μ := round n
  let U := roundH2Value u
  let D := roundH2D n v
  let V := weightedH2Value p u
  let X := weightedH2X p hPair.1.continuous s v
  let k := fun x => (p.positiveExtension x)⁻¹
  have hk := (p.continuous_positiveExtension hPair.1.continuous).inv₀
    (fun x => (p.positiveExtension_pos x).ne')
  let M := roundMul (round_support n) k hk
  have hV : V =ᵐ[μ] U := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae U)
  have hX : X =ᵐ[μ] M (s • D) :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae (M (s • D)))
  change ⟪V, X⟫_ℝ = _
  rw [L2.inner_def, Geometry.weighted_integral_eq_mul hPair, ← round_graph_green hn u v,
    L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hV, hX, roundMul_ae (round_support n) hk (s • D),
    Lp.coeFn_smul s D, p.positiveExtension_ae, round_support n] with x hv hx hm hs hp hSphere
  change ρ x * ⟪V x, X x⟫_ℝ = s * ⟪U x, D x⟫_ℝ
  rw [hv,hx,show M (s • D) x = k x * (s • D) x from hm,hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpos := (hPair.2.2.2 x hSphere).1
  dsimp only [k] at ⊢
  rw [hp]
  change ρ x * (((ρ x)⁻¹ * (s * D x)) * U x) = s * (D x * U x)
  field_simp [hpos.ne']

end YauGap.Selection
