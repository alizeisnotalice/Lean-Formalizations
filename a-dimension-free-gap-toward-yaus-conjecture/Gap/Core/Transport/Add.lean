module
public import Gap.Core.Transport.ZeroSet
public import Gap.Angular.ObstacleWeakHOne
public import Gap.Angular.ClippingLpContinuity

/-! # Linear operations on strong Sobolev approximations -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem add_approx {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {F G : ℕ → X → E} {f g : X → E}
    (hF : ∀ k, MemLp (F k) 2 μ) (hG : ∀ k, MemLp (G k) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun k => ∫ x, ‖F k x - f x‖^2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k => ∫ x, ‖G k x - g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖(F k + G k) x - (f+g) x‖^2 ∂μ) atTop (𝓝 0) := by
  have h := (tendsto_toLp_of_norm_sq_difference hF hf h1).add
    (tendsto_toLp_of_norm_sq_difference hG hg h2)
  let A k := ((hF k).add (hG k)).toLp (F k + G k)
  let a := (hf.add hg).toLp (f+g)
  change Tendsto A atTop (𝓝 a) at h
  have hn : Tendsto (fun k => ‖A k-a‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  apply hn.congr
  intro k
  apply lp_norm_sq_eq_of_ae
  filter_upwards [Lp.coeFn_sub (A k) a,((hF k).add (hG k)).coeFn_toLp,
    (hf.add hg).coeFn_toLp] with x hx hK ha
  rw [hx,Pi.sub_apply]
  exact congrArg₂ (· - ·) hK ha

theorem hOne_add {df dg : Amb n → Amb n} (hf : VolumeHOne f df) (hg : VolumeHOne g dg) :
    VolumeHOne (f+g) (df+dg) := by
  obtain ⟨hf₀,hf₁,F,hF,hF₀,hF₁⟩ := hf
  obtain ⟨hg₀,hg₁,G,hG,hG₀,hG₁⟩ := hg
  refine ⟨hf₀.add hg₀,hf₁.add hg₁,fun k => F k + G k,fun k => (hF k).add (hG k),?_,?_⟩
  · have hAdd := add_approx (F := F) (G := G)
      (fun k => memLp_roundSupport (round_support n) (hF k).continuous)
      (fun k => memLp_roundSupport (round_support n) (hG k).continuous) hf₀ hg₀
      (by simpa only [Real.norm_eq_abs,sq_abs] using hF₀)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hG₀)
    simpa only [Real.norm_eq_abs,sq_abs] using hAdd
  · simp_rw [Moving.gradS_add (hF _) (hG _)]
    exact add_approx (F := fun k => gradS (F k)) (G := fun k => gradS (G k))
      (fun k => memLp_roundSupport (round_support n) (contDiff_gradS (hF k)).continuous)
      (fun k => memLp_roundSupport (round_support n) (contDiff_gradS (hG k)).continuous)
      hf₁ hg₁ hF₁ hG₁

end YauGap.Transport
