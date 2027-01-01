module

public import Gap.Moving.WeakPairingConvergence
public import Gap.Moving.SmoothWeakChain
public import Gap.Selection.WeightedGraphEnergy

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The physical gradient as an L² class under the positive stress density. -/
def weightedH2Gradient (p : RoundDensityBounds ρ) :
    RoundDomain n →L[ℝ] Lp (Amb n) 2 (weighted ρ) :=
  (lpMeasureEquiv (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
      ENNReal.ofReal_ne_top p.le_weighted p.weighted_le).toContinuousLinearMap.comp roundH2Gradient

theorem weightedH2Gradient_ae (p : RoundDensityBounds ρ) (u : RoundDomain n) :
    weightedH2Gradient p u =ᵐ[weighted ρ] roundH2Gradient u :=
  lpMeasureEquiv_ae (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
    ENNReal.ofReal_ne_top p.le_weighted p.weighted_le (roundH2Gradient u)

theorem weightedH2Gradient_smooth_ae (p : RoundDensityBounds ρ)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    weightedH2Gradient p (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[weighted ρ] gradS f := by
  apply (weightedH2Gradient_ae p _).trans
  apply Measure.absolutelyContinuous_of_le_smul p.weighted_le
  exact (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp

theorem exists_smooth_graph_ae_approx (p : RoundDensityBounds ρ) (u : RoundDomain n) :
    ∃ z : ℕ → SmoothSphereTests n,
      let q := fun j => smoothRoundH2 (round n) (round_support n) (z j).val
        (SmoothSphereTests.smooth (z j))
      Tendsto q atTop (𝓝 u) ∧
      ∀ᵐ x ∂weighted ρ, Tendsto (fun j => weightedH2Value p (q j) x) atTop
        (𝓝 (weightedH2Value p u x)) := by
  let J (z : SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) z.val
    (SmoothSphereTests.smooth z)
  obtain ⟨q, hqJ, hq⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  have hV := (weightedH2Value p).continuous.continuousAt.tendsto.comp hq
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  choose z hz using hqJ
  have he : J ∘ z = q := funext fun j => hz j
  refine ⟨z ∘ k, ?_, ?_⟩
  · exact (hq.comp hk.tendsto_atTop).congr fun j => (hz (k j)).symm
  · filter_upwards [hae] with x hx
    exact hx.congr (fun j => congrArg (fun v => weightedH2Value p v x) (hz (k j)).symm)

theorem weak_stress_chain_smooth_outer (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ a, |φ a| ≤ M) (hφ1M : ∀ a, |deriv φ a| ≤ M)
    (hφ2M : ∀ a, |deriv (deriv φ) a| ≤ M) :
    (∫ x, φ (weightedH2Value p u x) * Lop A g x ∂weighted ρ) =
      (∫ x, deriv φ (weightedH2Value p u x) * weightedH2L p A h.2.1.continuous u x * g x ∂weighted ρ) -
      (∫ x, deriv (deriv φ) (weightedH2Value p u x) *
        ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ * g x ∂weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let D := weightedH2Gradient p
  let c := smoothRoundH2 (round n) (round_support n) (fun _ => 1) contDiff_const
  let w := smoothRoundH2 (round n) (round_support n) g hg
  obtain ⟨f, hf, hfae⟩ := exists_smooth_graph_ae_approx p u
  let q := fun j => smoothRoundH2 (round n) (round_support n) (f j).val (SmoothSphereTests.smooth (f j))
  have hq : Tendsto q atTop (𝓝 u) := hf
  have hD := D.continuous.continuousAt.tendsto.comp hq
  have hL := L.continuous.continuousAt.tendsto.comp hq
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) :=
    (show ContDiff ℝ (∞+1) (deriv φ) by simpa using hφ1).deriv'
  let idF := fun _ : Amb n => ContinuousLinearMap.id ℝ ℝ
  have hIdM : ∀ᵐ x ∂weighted ρ, ‖idF x‖ ≤ 1 := ae_of_all _ (fun _ => ContinuousLinearMap.norm_id_le)
  let B := fun x => g x • A x
  have hB : Continuous B := hg.continuous.smul h.2.1.continuous
  obtain ⟨C₀,hC₀⟩ := norm_ae_bounded_round h.2.2.1.2.1 hB.continuousOn
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBC : ∀ᵐ x ∂weighted ρ, ‖B x‖ ≤ C := hC₀.mono fun _ hx => hx.trans (le_max_left _ _)
  let I₁ (v : RoundDomain n) := ∫ x, φ (V v x) * ⟪idF x (L w x),V c x⟫_ℝ ∂weighted ρ
  let I₂ (v : RoundDomain n) := ∫ x, deriv φ (V v x) * ⟪idF x (L v x),V w x⟫_ℝ ∂weighted ρ
  let I₃ (v : RoundDomain n) := ∫ x, deriv (deriv φ) (V v x) * ⟪B x (D v x),D v x⟫_ℝ ∂weighted ρ
  have h₁ : Tendsto (fun j => I₁ (q j)) atTop (𝓝 (I₁ u)) :=
    tendsto_weighted_inner_coeff (fun j => Lp.aestronglyMeasurable (V (q j))) (Lp.aestronglyMeasurable (V u))
      hfae hφ.continuous hM hφM idF aestronglyMeasurable_const zero_le_one hIdM
      (tendsto_const_nhds (x := L w)) (tendsto_const_nhds (x := V c))
  have h₂ : Tendsto (fun j => I₂ (q j)) atTop (𝓝 (I₂ u)) :=
    tendsto_weighted_inner_coeff (fun j => Lp.aestronglyMeasurable (V (q j))) (Lp.aestronglyMeasurable (V u))
      hfae hφ1.continuous hM hφ1M idF aestronglyMeasurable_const zero_le_one hIdM hL
      (tendsto_const_nhds (x := V w))
  have h₃ : Tendsto (fun j => I₃ (q j)) atTop (𝓝 (I₃ u)) :=
    tendsto_weighted_inner_coeff (fun j => Lp.aestronglyMeasurable (V (q j))) (Lp.aestronglyMeasurable (V u))
      hfae hφ2.continuous hM hφ2M B hB.aestronglyMeasurable hC hBC hD hD
  have hI₁ (v : RoundDomain n) :
      I₁ v = ∫ x, φ (V v x) * Lop A g x ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hg,
      weightedH2Value_smooth_ae p (contDiff_const (c := (1 : ℝ)) :
        ContDiff ℝ ∞ (fun _ : Amb n => (1 : ℝ)))] with x hx hx₁
    change φ (V v x) * ⟪L w x,V c x⟫_ℝ = _
    rw [hx,hx₁, Real.inner_apply, mul_one]
  have hI₂ (v : RoundDomain n) :
      I₂ v = ∫ x, deriv φ (V v x) * L v x * g x ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [weightedH2Value_smooth_ae p hg] with x hx
    change deriv φ (V v x) * ⟪L v x,V w x⟫_ℝ = _
    rw [hx, Real.inner_apply]
    ring
  have hI₃ (v : RoundDomain n) :
      I₃ v = ∫ x, deriv (deriv φ) (V v x) * ⟪A x (D v x),D v x⟫_ℝ * g x ∂weighted ρ := by
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change deriv (deriv φ) (V v x) * ⟪g x • A x (D v x),D v x⟫_ℝ = _
    rw [real_inner_smul_left]
    ring
  have hs (j : ℕ) : I₁ (q j) = I₂ (q j) - I₃ (q j) := by
    rw [hI₁, hI₂, hI₃]
    let z := (f j).val
    have hz := SmoothSphereTests.smooth (f j)
    have hsol := smooth_weak_stress_chain hn h hz hg hφ
    have hVj := weightedH2Value_smooth_ae p hz
    have hLj := weightedH2L_smooth_ae p h.2.1.continuous hz
    have hDj := weightedH2Gradient_smooth_ae p hz
    have he1 : (∫ x, φ (V (q j) x) * Lop A g x ∂weighted ρ) =
        ∫ x, φ (z x) * Lop A g x ∂weighted ρ :=
      integral_congr_ae (hVj.mono fun x hx => by dsimp only; rw [show V (q j) x = z x from hx])
    have he2 : (∫ x, deriv φ (V (q j) x) * L (q j) x * g x ∂weighted ρ) =
        ∫ x, deriv φ (z x) * Lop A z x * g x ∂weighted ρ := by
      apply integral_congr_ae
      filter_upwards [hVj,hLj] with x hx hy
      rw [show V (q j) x = z x from hx, show L (q j) x = Lop A z x from hy]
    have he3 : (∫ x, deriv (deriv φ) (V (q j) x) * ⟪A x (D (q j) x), D (q j) x⟫_ℝ * g x ∂weighted ρ) =
        ∫ x, deriv (deriv φ) (z x) * ⟪A x (gradS z x), gradS z x⟫_ℝ * g x ∂weighted ρ := by
      apply integral_congr_ae
      filter_upwards [hVj,hDj] with x hx hy
      rw [show V (q j) x = z x from hx, show D (q j) x = gradS z x from hy]
    rw [he1,he2,he3]
    exact hsol
  have he := tendsto_nhds_unique h₁ ((h₂.sub h₃).congr (fun j => (hs j).symm))
  rw [hI₁, hI₂, hI₃] at he
  have hgrad : (∫ x, deriv (deriv φ) (V u x) * ⟪A x (D u x),D u x⟫_ℝ * g x ∂weighted ρ) =
      ∫ x, deriv (deriv φ) (V u x) * ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ * g x ∂weighted ρ :=
    integral_congr_ae ((weightedH2Gradient_ae p u).mono fun x hx => by
      dsimp only
      rw [show D u x = roundH2Gradient u x from hx])
  rwa [hgrad] at he

end YauGap.Moving
