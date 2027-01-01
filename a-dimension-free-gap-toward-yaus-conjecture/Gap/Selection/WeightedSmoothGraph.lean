module

public import Gap.Selection.SmoothRoundPotential
public import Gap.Selection.UniformGraphResolvent
public import Gap.Selection.PhysicalGraphResponses
public import Gap.Moving.IntrinsicHeatGraph
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual smooth subspace inside the closed graph. -/
def smoothGraphMap (n : ℕ) : SmoothSphereTests n →ₗ[ℝ] RoundDomain n :=
  (smoothRoundJetLinear (round_support n)).codRestrict _ fun f =>
    (smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)).property

def smoothGraphSubspace (n : ℕ) : Submodule ℝ (RoundDomain n) := (smoothGraphMap n).range

theorem smoothGraphSubspace_intro {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    smoothRoundH2 (round n) (round_support n) f hf ∈ smoothGraphSubspace n :=
  ⟨⟨f,hf⟩,rfl⟩

theorem roundPotentialLoad_smooth_ae {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (s : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundPotentialLoad s ρ hρ (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[round n]
      fun x => ρ x * f x - s * lapS f x := by
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let v := roundH2Value u
  let d := roundH2D n u
  let m := roundMul (round_support n) ρ hρ v
  have hv : v =ᵐ[round n] f := (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hd : d =ᵐ[round n] fun x => -lapS f x := roundH2D_smooth_ae hf
  change ((m + s • d : Lp ℝ 2 (round n)) : Amb n → ℝ) =ᵐ[round n] _
  filter_upwards [hv, hd, roundMul_ae (round_support n) hρ v, Lp.coeFn_add m (s • d),
    Lp.coeFn_smul s d] with x hvx hdx hmx hx hs
  rw [hx]
  change m x + (s • d) x = _
  rw [hs]
  change m x + s*d x = _
  rw [show m x = ρ x*v x from hmx, hvx, hdx]
  ring

set_option synthInstance.maxHeartbeats 220000 in
/-- The true weighted resolvent sends a smooth common test to a smooth
common test on the actual round graph. -/
theorem weightedGraphShift_preserves_smooth (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) (f : SmoothSphereTests n) :
    (weightedGraphShift hn p hPair.1.continuous hs).symm (weightedH2Value p (smoothGraphMap n f))
      ∈ smoothGraphSubspace n := by
  let r := Real.sqrt n
  let a := max 1 p.upper
  let F (x : Amb n) := ρ x * f.val x
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hρ (x : Amb n) (hx : ‖x‖ = r) : 0 < ρ x ∧ ρ x ≤ a :=
    ⟨(hPair.2.2.2 x hx).1, (p.le_upper x hx).trans (le_max_right _ _)⟩
  have hf := SmoothSphereTests.smooth f
  have hF : ContDiff ℝ ∞ F := hPair.1.mul hf
  let hGrow := (r • ContinuousLinearMap.id ℝ (Amb n)).contDiff (n := ∞)
  let g : UnitValues n := unitPhysicalCoefficient n F hF.continuous
  have hσ (q : RoundSphere n) : 0 < ρ (r • q.val) ∧ ρ (r • q.val) ≤ a :=
    hρ _ (norm_radial q)
  obtain ⟨w,hw⟩ := exists_smooth_uniformPotential ha (div_nonneg hs.le (Nat.cast_nonneg n))
    (hPair.1.comp hGrow) (hF.comp hGrow) hσ
  obtain ⟨v,hLoad,hValue⟩ := uniformPotentialResolvent_graph hn ha hs hPair.1.continuous hρ g
  let u := smoothRoundH2 (round n) (round_support n) (physicalSmoothTest n w) (smooth_physicalSmoothTest n w)
  have hVU : v = u := by
    apply weightedH2Value_injective hn p hPair
    change p.volumeToWeighted (roundH2Value v) = p.volumeToWeighted (roundH2Value u)
    apply congrArg p.volumeToWeighted
    rw [hValue]
    change continuousRoundValue hn
      (uniformPotentialResolvent a (s / (n : ℝ)) (roundRestrict _ (hPair.1.comp hGrow).continuous)
        (roundRestrict _ (hF.comp hGrow).continuous)) = _
    rw [← hw, continuousRoundValue_smoothRestrict]
  have hEqVol : (fun x => ρ x * physicalSmoothTest n w x - s * lapS (physicalSmoothTest n w) x)
      =ᵐ[round n] F := by
    rw [hVU] at hLoad
    refine (roundPotentialLoad_smooth_ae hPair.1.continuous s
      (smooth_physicalSmoothTest n w)).symm.trans ?_
    rw [hLoad]
    filter_upwards [continuousRoundValue_ae hn g, round_support n] with x hx hr
    rw [hx]
    change F (r • (roundUnitPoint hn x).val) = F x
    rw [roundUnitPoint_on_sphere hn hr, smul_inv_smul₀ ((Real.sqrt_pos.2 (by exact_mod_cast hn)).ne')]
  have hτ : ∀ᵐ x ∂weighted ρ, ‖x‖ = r :=
    (Measure.absolutelyContinuous_of_le_smul p.weighted_le) (round_support n)
  have hWeighted : weightedGraphShift hn p hPair.1.continuous hs u = weightedH2Value p (smoothGraphMap n f) := by
    rw [weightedGraphShift_apply]
    apply Lp.ext
    have hVu := weightedH2Value_smooth_ae p (smooth_physicalSmoothTest n w)
    have hXu := weightedH2X_smooth_ae p hPair.1.continuous s (smooth_physicalSmoothTest n w)
    have hVf := weightedH2Value_smooth_ae p hf
    have hEq := (Measure.absolutelyContinuous_of_le_smul p.weighted_le) hEqVol
    filter_upwards [hVu,hXu,hVf,hEq,hτ,Lp.coeFn_add (weightedH2Value p u)
      (weightedH2X p hPair.1.continuous s u)] with x h₁ h₂ h₃ h₄ hS h₅
    rw [h₅]
    change weightedH2Value p u x + weightedH2X p hPair.1.continuous s u x =
      weightedH2Value p (smoothGraphMap n f) x
    rw [show weightedH2Value p u x = physicalSmoothTest n w x from h₁,
      show weightedH2X p hPair.1.continuous s u x = Xop s ρ (physicalSmoothTest n w) x from h₂,
      show weightedH2Value p (smoothGraphMap n f) x = f.val x from h₃, Xop]
    field_simp [(hρ x hS).1.ne']
    simpa only [F, sub_eq_add_neg, mul_comm] using h₄
  rw [← hWeighted, ContinuousLinearEquiv.symm_apply_apply]
  exact smoothGraphSubspace_intro (smooth_physicalSmoothTest n w)

theorem logScaleGraphP_preserves_smooth (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (t : ℝ) (u : RoundDomain n) (hu : u ∈ smoothGraphSubspace n) :
    logScaleGraphP p hPair.1.continuous t u ∈ smoothGraphSubspace n := by
  obtain ⟨f,rfl⟩ := hu
  change logScaleGraphInverse p hPair.1.continuous t (weightedH2Value p (smoothGraphMap n f)) ∈ _
  rw [logScaleGraphInverse_eq hn]
  exact weightedGraphShift_preserves_smooth hn hPair p (Real.exp_pos _) f

theorem logScaleGraphR_preserves_smooth (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (t : ℝ) (u : RoundDomain n) (hu : u ∈ smoothGraphSubspace n) :
    logScaleGraphR p hPair.1.continuous t u ∈ smoothGraphSubspace n :=
  (smoothGraphSubspace n).sub_mem hu (logScaleGraphP_preserves_smooth hn hPair p t u hu)

end YauGap.Selection
