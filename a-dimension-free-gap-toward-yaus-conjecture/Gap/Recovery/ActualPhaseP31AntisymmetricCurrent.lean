module
public import Gap.Recovery.ActualPhaseP31WeakCurrent

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ e : Amb n→ℝ} {A : Amb n→End n} {de : Amb n→Amb n}

set_option maxHeartbeats 1600000 in
/-- The genuine antisymmetric physical weak H² pair can test the
corrected charge current, with no smoothness of either graph value. -/
theorem weak_round_antisymmetric_current (hn : 0<n) (pair : SmoothPair ρ A)
    (u v : RoundDomain n) {s B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hu : ∀ᵐ x ∂round n,|roundH2Value u x|≤B)
    (hv : ∀ᵐ x ∂round n,|roundH2Value v x|≤C) :
    ∃ (hdu : MemLp (roundH2Gradient u) 4 (round n)) (hdv : MemLp (roundH2Gradient v) 4 (round n)),
      let J := antisymmetricRoundJet u v hu hv hdu hdv
      ∀ (y : RoundDomain n) {e : Amb n→ℝ} {de : Amb n→Amb n}
        (he : VolumeHOne e de) (heq : ∀ᵐ x ∂round n,s*roundH2D n y x=ρ x*e x),
        let R := roundContinuousFiber (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous)
          (he.2.1.toLp de)
        ⟪R,J.value⟫_ℝ=⟪roundGraphCorrectedTensor A pair.2.1.continuous s y,J.hessian+J.wedge⟫_ℝ+
          s*⟪roundH2Gradient y,J.value⟫_ℝ := by
  let μ := round n
  obtain ⟨f,g,hf,hg,hBounds,hULim,hVLim,hUPoint,hVPoint⟩ :=
    bounded_round_heat_graph_joint_approximation hn u v hu hv
  let U j := smoothRoundH2 μ (round_support n) (f j) (hf j)
  let V j := smoothRoundH2 μ (round_support n) (g j) (hg j)
  obtain ⟨hdu,hDU⟩ := bounded_round_graph_gradient_L4 hn u hB f hf (fun j x hx => (hBounds j x hx).1) hULim
  obtain ⟨hdv,hDV⟩ := bounded_round_graph_gradient_L4 hn v hC g hg (fun j x hx => (hBounds j x hx).2) hVLim
  refine ⟨hdu,hdv,?_⟩
  have hUF (j : ℕ) : roundH2Value (U j) =ᵐ[μ] f j :=
    (memLp_roundSupport (round_support n) (hf j).continuous).coeFn_toLp
  have hVG (j : ℕ) : roundH2Value (V j) =ᵐ[μ] g j :=
    (memLp_roundSupport (round_support n) (hg j).continuous).coeFn_toLp
  have hUP : ∀ᵐ x ∂μ, Tendsto (fun j => roundH2Value (U j) x) atTop (𝓝 (roundH2Value u x)) := by
    filter_upwards [hUPoint,ae_all_iff.mpr hUF] with x hx hy
    exact hx.congr fun j => (hy j).symm
  have hVP : ∀ᵐ x ∂μ, Tendsto (fun j => roundH2Value (V j) x) atTop (𝓝 (roundH2Value v x)) := by
    filter_upwards [hVPoint,ae_all_iff.mpr hVG] with x hx hy
    exact hx.congr fun j => (hy j).symm
  have hUB (j : ℕ) : ∀ᵐ x ∂μ, |roundH2Value (U j) x| ≤ B := by
    filter_upwards [hUF j,round_support n] with x hx hy
    rw [hx]
    exact (hBounds j x hy).1
  have hVB (j : ℕ) : ∀ᵐ x ∂μ, |roundH2Value (V j) x| ≤ C := by
    filter_upwards [hVG j,round_support n] with x hx hy
    rw [hx]
    exact (hBounds j x hy).2
  have hG4 {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) : MemLp (gradS g) 4 μ := by
    have hC := (contDiff_gradS hg).continuous
    obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hC.continuousOn
    exact MemLp.of_bound hC.aestronglyMeasurable K hK
  have hUa (j : ℕ) : roundH2Gradient (U j) =ᵐ[μ] gradS (f j) :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad (hf j)).continuous).coeFn_toLp
  have hVa (j : ℕ) : roundH2Gradient (V j) =ᵐ[μ] gradS (g j) :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad (hg j)).continuous).coeFn_toLp
  have hUd (j : ℕ) : MemLp (roundH2Gradient (U j)) 4 μ :=
    (memLp_congr_ae (hUa j)).mpr (hG4 (hf j))
  have hVd (j : ℕ) : MemLp (roundH2Gradient (V j)) 4 μ :=
    (memLp_congr_ae (hVa j)).mpr (hG4 (hg j))
  have hU' : Tendsto (fun j => (hUd j).toLp (roundH2Gradient (U j))) atTop
      (𝓝 (hdu.toLp (roundH2Gradient u))) := by
    have h := tendsto_toLp_of_norm_fourth_difference (fun j => hG4 (hf j)) hdu hDU
    apply h.congr
    intro j
    apply Lp.ext
    filter_upwards [(hG4 (hf j)).coeFn_toLp,(hUd j).coeFn_toLp,hUa j] with x hx hy hz
    rw [hx,hy,hz]
  have hV' : Tendsto (fun j => (hVd j).toLp (roundH2Gradient (V j))) atTop
      (𝓝 (hdv.toLp (roundH2Gradient v))) := by
    have h := tendsto_toLp_of_norm_fourth_difference (fun j => hG4 (hg j)) hdv hDV
    apply h.congr
    intro j
    apply Lp.ext
    filter_upwards [(hG4 (hg j)).coeFn_toLp,(hVd j).coeFn_toLp,hVa j] with x hx hy hz
    rw [hx,hy,hz]
  let J j := antisymmetricRoundJet (U j) (V j) (hUB j) (hVB j) (hUd j) (hVd j)
  let L := antisymmetricRoundJet u v hu hv hdu hdv
  obtain ⟨hα,hH,hDiv,hW⟩ := antisymmetricRoundJet_tendsto hB hC hu hv hUB hVB hdu hdv
    hUd hVd hUP hVP hULim hVLim hU' hV'
  dsimp only
  intro y e de he heq
  let Y j := antisymmetricGradient (f j) (g j)
  have hYs (j : ℕ) : ContDiff ℝ ∞ (Y j) := antisymmetricGradient_smooth (hf j) (hg j)
  have hYT (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪Y j x,x⟫_ℝ=0 :=
    antisymmetricGradient_tangent hn (f j) (g j) hx
  have hYv (j : ℕ) : (J j).value =ᵐ[μ] Y j :=
    (smooth_antisymmetric_jet_value hn (hf j) (hg j) (hUB j) (hVB j) (hUd j) (hVd j)).1
  have hYd (j : ℕ) : (J j).hessian+(J j).wedge =ᵐ[μ] fun x =>
      Geometry.tensorCoordinates (covD (Y j) x) :=
    (smooth_antisymmetric_jet_value hn (hf j) (hg j) (hUB j) (hVB j) (hUd j) (hVd j)).2
  exact weak_round_graph_current_graph hn pair s y he heq Y hYs hYT
    (fun j => (J j).value) (fun j => (J j).hessian+(J j).wedge) hYv hYd hα (hH.add hW)

end YauGap.Recovery
