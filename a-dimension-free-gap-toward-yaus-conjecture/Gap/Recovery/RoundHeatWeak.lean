module

public import Gap.Recovery.HeatResolvent
public import Gap.Recovery.PointwiseLaplace

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology
open Moving YauGap.Hodge YauGap.Limit InnerProductSpace

private theorem roundH2D_smooth_pair {n : ℕ} (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    let v := smoothRoundH2 (round n) (round_support n) f hf
    let w := smoothRoundH2 (round n) (round_support n) g hg
    ⟪roundH2D n v, roundH2Value w⟫_ℝ =
      ∫ x, ⟪gradS f x, gradS g x⟫_ℝ ∂round n := by
  dsimp only
  rw [L2.inner_def, Geometry.round_green hn hf hg, ← integral_neg]
  apply integral_congr_ae
  have hD := roundH2D_smooth_ae hf
  have hJ : roundH2Value (smoothRoundH2 (round n) (round_support n) g hg) =ᵐ[round n] g :=
    (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  filter_upwards [hD, hJ] with x hDx hJx
  rw [hDx, hJx]
  change g x * (-lapS f x) = -(g x * lapS f x)
  ring

/-- Symmetric pairing of the actual round Laplacian throughout its
physical H² graph, by density of smooth jets in both arguments. -/
theorem roundH2D_symmetric_pair {n : ℕ} (hn : 0 < n) (v w : RoundDomain n) :
    ⟪roundH2D n v, roundH2Value w⟫_ℝ =
      ⟪roundH2Value v, roundH2D n w⟫_ℝ := by
  let S : Set (RoundDomain n × RoundDomain n) :=
    {p | ⟪roundH2D n p.1, roundH2Value p.2⟫_ℝ =
      ⟪roundH2Value p.1, roundH2D n p.2⟫_ℝ}
  have hClosed : IsClosed S :=
    isClosed_eq (((roundH2D n).continuous.comp continuous_fst).inner
      (roundH2Value.continuous.comp continuous_snd))
      (((roundH2Value).continuous.comp continuous_fst).inner
        ((roundH2D n).continuous.comp continuous_snd))
  change (v, w) ∈ S
  have hDense := (smoothRoundH2_denseRange (round_support n)).prodMap
    (smoothRoundH2_denseRange (round_support n))
  apply closure_minimal _ hClosed (hDense (v, w))
  rintro p ⟨⟨f,g⟩, rfl⟩
  let hf := SmoothSphereTests.smooth f
  let hg := SmoothSphereTests.smooth g
  let jf := smoothRoundH2 (round n) (round_support n) f.val hf
  let jg := smoothRoundH2 (round n) (round_support n) g.val hg
  change ⟪roundH2D n jf, roundH2Value jg⟫_ℝ =
    ⟪roundH2Value jf, roundH2D n jg⟫_ℝ
  rw [real_inner_comm (roundH2D n jg) (roundH2Value jf), roundH2D_smooth_pair hn hf hg,
    roundH2D_smooth_pair hn hg hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_comm (gradS g.val x) (gradS f.val x)

/-- The physical H² graph has a unique jet over its L² value. The
adjoint relation and the density of smooth values rule out ghost
derivatives in the completion. -/
theorem roundH2Value_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (roundH2Value : RoundDomain n → Lp ℝ 2 (round n)) := by
  have hDens : DenseRange (roundH2Value : RoundDomain n → Lp ℝ 2 (round n)) := by
    simpa [shiftedRoundLoad] using
      denseRange_shiftedRoundLoad hn (a := 1) (b := 0) zero_lt_one le_rfl
  intro v w hEq
  let q := v - w
  have hq : roundH2Value q = 0 := by simp [q, hEq]
  let S : Set (Lp ℝ 2 (round n)) := {f | ⟪roundH2D n q, f⟫_ℝ = 0}
  have hClosed : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hAll : ∀ f : Lp ℝ 2 (round n), f ∈ S := by
    intro f
    apply closure_minimal _ hClosed (hDens f)
    rintro f' ⟨z, rfl⟩
    change ⟪roundH2D n q, roundH2Value z⟫_ℝ = 0
    rw [roundH2D_symmetric_pair hn q z, hq]
    simp
  have hqD := inner_self_eq_zero.mp (hAll (roundH2D n q) :
    ⟪roundH2D n q, roundH2D n q⟫_ℝ = 0)
  have hT : shiftedRoundLoad 1 1 q = 0 := by
    simp [shiftedRoundLoad, hq, hqD]
  have hTZero : shiftedRoundLoad 1 1 (0 : RoundDomain n) = 0 := by simp
  have hqZero := (bijective_shiftedRoundLoad hn (a := 1) (b := 1) zero_lt_one zero_lt_one).1
    (hT.trans hTZero.symm)
  exact sub_eq_zero.mp hqZero

/-- The Laplace integral of a bounded L² solution of the actual weak round
heat equation is the value component of the shifted volume resolvent.
Only the tests must have an H² jet. No small-time regularity of the
datum is needed. -/
theorem round_heatLaplace_weak_resolvent {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (u : ℝ → Lp ℝ 2 (round n)) (C : ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ t > 0, ‖u t‖ ≤ C)
    (hInitial : ContinuousWithinAt u (Ici 0) 0)
    (hWeakHeat : ∀ f : SmoothSphereTests n,
      let φ := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
      ∀ t > 0, HasDerivAt (fun r => ⟪roundH2Value φ, u r⟫_ℝ)
        (-⟪roundH2D n φ, u t⟫_ℝ) t) :
    ∃ z : RoundDomain n, shiftedRoundLoad a 1 z = u 0 ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • u t) = roundH2Value z := by
  let T := shiftedRoundLoad (n := n) a 1
  let W := ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • u t
  have hT := bijective_shiftedRoundLoad hn ha zero_lt_one
  obtain ⟨z, hz⟩ := hT.2 (u 0)
  refine ⟨z, hz, ?_⟩
  change W = roundH2Value z
  let S : Set (Lp ℝ 2 (round n)) := {v | ⟪v, W⟫_ℝ = ⟪v, roundH2Value z⟫_ℝ}
  have hClosed : IsClosed S :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hDense := hT.2.denseRange.comp (smoothRoundH2_denseRange (round_support n)) T.continuous
  have hSupport : ∀ v : Lp ℝ 2 (round n), v ∈ S := by
    intro v
    apply closure_minimal _ hClosed (hDense v)
    rintro _ ⟨f, rfl⟩
    let φ := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
    have hTest := heatLaplace_weakTest (innerSL ℝ (roundH2Value φ))
      (innerSL ℝ (roundH2D n φ)) ha u C hMeas hBound hInitial (hWeakHeat f)
    change (a • innerSL ℝ (roundH2Value φ) + innerSL ℝ (roundH2D n φ)) W =
      ⟪roundH2Value φ, u 0⟫_ℝ at hTest
    have hW : ⟪T φ, W⟫_ℝ = ⟪roundH2Value φ, u 0⟫_ℝ := by
      simpa [T, shiftedRoundLoad, inner_add_left, real_inner_smul_left] using hTest
    change ⟪T φ, W⟫_ℝ = ⟪T φ, roundH2Value z⟫_ℝ
    rw [hW, ← hz]
    simp only [T, shiftedRoundLoad, one_smul]
    change ⟪roundH2Value φ, a • roundH2Value z + roundH2D n z⟫_ℝ =
      ⟪a • roundH2Value φ + roundH2D n φ, roundH2Value z⟫_ℝ
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      roundH2D_symmetric_pair hn φ z]
  have h := hSupport (W - roundH2Value z)
  have hZero : ⟪W - roundH2Value z, W - roundH2Value z⟫_ℝ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    exact h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

/-- Pointwise form of the weak Laplace–Poisson identification for a
bounded jointly measurable heat field, using its actual scalar
representatives on the physical sphere. -/
theorem round_heatLaplace_weak_resolvent_ae {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (u : ℝ → Lp ℝ 2 (round n)) (g : ℝ × Amb n → ℝ) (C D : ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ t > 0, ‖u t‖ ≤ C)
    (hInitial : ContinuousWithinAt u (Ici 0) 0)
    (hWeakHeat : ∀ f : SmoothSphereTests n,
      let φ := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
      ∀ t > 0, HasDerivAt (fun r => ⟪roundH2Value φ, u r⟫_ℝ)
        (-⟪roundH2D n φ, u t⟫_ℝ) t)
    (hgMeas : Measurable g) (hgBound : ∀ t x, |g (t,x)| ≤ D)
    (hgRep : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), u t =ᵐ[round n] fun x => g (t,x)) :
    ∃ z : RoundDomain n, shiftedRoundLoad a 1 z = u 0 ∧
      roundH2Value z =ᵐ[round n] fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * g (t,x) := by
  obtain ⟨z, hz, hzLap⟩ :=
    round_heatLaplace_weak_resolvent hn ha u C hMeas hBound hInitial hWeakHeat
  refine ⟨z, hz, ?_⟩
  rw [← hzLap]
  let m := volume.restrict (Ioi (0 : ℝ))
  let q : ℝ × Amb n → ℝ := fun p => Real.exp (-a * p.1) * g p
  let B : ℝ → ℝ := fun t => Real.exp (-a * t) * D
  have hB : Integrable B m := (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr ha) (0 : ℝ)).mul_const D
  have hq : Measurable q :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul hgMeas
  have hqBound : ∀ t x, |q (t,x)| ≤ B t := fun t x => by
    simp only [q, B, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hgBound t x) (Real.exp_nonneg _)
  have hqRep : ∀ᵐ t ∂m, Real.exp (-a * t) • u t =ᵐ[round n] fun x => q (t,x) := by
    filter_upwards [hgRep] with t ht
    filter_upwards [ht, Lp.coeFn_smul (Real.exp (-a * t)) (u t)] with x hx hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hx]
  exact ae_lp_integral_eq_pointwise m (round n) (fun t => Real.exp (-a * t) • u t) q B
    (damped_heatOrbit_integrable ha u C hMeas hBound) hq hB hqBound hqRep

end YauGap.Recovery
