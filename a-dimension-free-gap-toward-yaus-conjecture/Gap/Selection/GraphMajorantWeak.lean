module

public import Gap.Selection.GraphMajorantMeasure

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Limit

variable {ι : Type*} [Fintype ι] {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem bandGeneratorError_eq (A : Amb n → End n) (r : ι → ℝ) (u : ι → Amb n → ℝ) (x : Amb n) :
    bandGeneratorError A r u x =
      geometricBandForm r (fun i => u i x) (fun i => bandEigenResidual A r u i x) +
      geometricBandForm r (fun i => bandEigenResidual A r u i x) (fun i => u i x) := by
  unfold bandGeneratorError geometricBandForm
  simp only [mul_add,Finset.sum_add_distrib,mul_comm (u _ x) (bandEigenResidual A r u _ x)]

theorem bandGraph_weight_dual (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hPair : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] (r : ι → ℝ) (u : ι → RoundDomain n)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1)
    (hEig : ∀ i, weightedH2L p A hPair.2.1.continuous (u i) =
      ((3/4)*r i) • weightedH2Value p (u i)) {φ : Amb n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ φ x) :
    let w (x : Amb n) := geometricBandForm r (fun i => weightedH2Value p (u i) x)
      (fun i => weightedH2Value p (u i) x)
    (∫ x, Lop A φ x*w x ∂weighted ρ) ≤ (3/2)*(∫ x, φ x*w x ∂weighted ρ) := by
  classical
  let μ := weighted ρ
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  let w (x : Amb n) := geometricBandForm r (fun i => V (u i) x) (fun i => V (u i) x)
  have hμ := hPair.2.2.1.2.1
  choose f hf using fun i => graphSmoothApproximation (u i)
  let g (k : ℕ) (i : ι) := (f i k).val
  let uₖ (k : ℕ) (i : ι) := smoothRoundH2 (round n) (round_support n) (g k i)
    (SmoothSphereTests.smooth (f i k))
  let vₖ (k : ℕ) (i : ι) := V (uₖ k i)
  let eₖ (k : ℕ) (i : ι) := L (uₖ k i) - ((3/4)*r i) • vₖ k i
  have hG (k : ℕ) (i : ι) : ContDiff ℝ ∞ (g k i) := SmoothSphereTests.smooth (f i k)
  have hVLim (i : ι) : Tendsto (fun k => vₖ k i) atTop (𝓝 (V (u i))) :=
    (V.continuous.tendsto _).comp (hf i)
  have hELim (i : ι) : Tendsto (fun k => eₖ k i) atTop (𝓝 0) := by
    have hT : Tendsto (fun k => L (uₖ k i)) atTop (𝓝 (L (u i))) :=
      (L.continuous.tendsto _).comp (hf i)
    have he : L (u i) = ((3/4)*r i) • V (u i) := hEig i
    simpa only [eₖ,he,sub_self] using hT.sub ((hVLim i).const_smul ((3/4)*r i))
  have hVA (k : ℕ) : ∀ᵐ x ∂μ, ∀ i, vₖ k i x = g k i x :=
    ae_all_iff.mpr (fun i => weightedH2Value_smooth_ae p (hG k i))
  have hEA (k : ℕ) : ∀ᵐ x ∂μ, ∀ i, eₖ k i x = bandEigenResidual A r (g k) i x := by
    apply ae_all_iff.mpr
    intro i
    have hL := weightedH2L_smooth_ae p hPair.2.1.continuous (hG k i)
    have hV := weightedH2Value_smooth_ae p (hG k i)
    filter_upwards [hL,hV,Lp.coeFn_sub (L (uₖ k i)) (((3/4)*r i) • vₖ k i),
      Lp.coeFn_smul ((3/4)*r i) (vₖ k i)] with x hx hy hz hwx
    change L (uₖ k i) x = _ at hx
    change vₖ k i x = _ at hy
    change (L (uₖ k i) - ((3/4)*r i) • vₖ k i) x = _
    rw [hz,Pi.sub_apply,hx,hwx,Pi.smul_apply,smul_eq_mul,hy]
    unfold bandEigenResidual
    ring
  have hwLim (ψ : Amb n → ℝ) (hψ : Continuous ψ) :
      Tendsto (fun k => ∫ x, ψ x*lowBandMajorant r (g k) x ∂μ) atTop (𝓝 (∫ x, ψ x*w x ∂μ)) := by
    have h := geometric_integral_tendsto hμ hψ r hVLim hVLim
    apply Tendsto.congr' (Eventually.of_forall (fun k => ?_)) h
    apply integral_congr_ae
    filter_upwards [hVA k] with x hx
    have he : (fun i => vₖ k i x) = fun i => g k i x := funext hx
    change ψ x*geometricBandForm r (fun i => vₖ k i x) (fun i => vₖ k i x) = _
    rw [he]
    rfl
  have hwZero (ψ : Amb n → ℝ) :
      (∫ x, ψ x * geometricBandForm r (fun _ => (0:ℝ)) (fun i => V (u i) x) ∂μ) = 0 ∧
        (∫ x, ψ x * geometricBandForm r (fun i => V (u i) x) (fun _ => (0:ℝ)) ∂μ) = 0 := by
    simp [geometricBandForm]
  have heLim : Tendsto (fun k => ∫ x, φ x*bandGeneratorError A r (g k) x ∂μ) atTop (𝓝 0) := by
    have hl := geometric_integral_tendsto hμ hφ.continuous r hELim hVLim
    have hr := geometric_integral_tendsto hμ hφ.continuous r hVLim hELim
    have hLim := hr.add hl
    have heq (k : ℕ) : (∫ x, φ x*bandGeneratorError A r (g k) x ∂μ) =
        (∫ x, φ x*geometricBandForm r (fun i => vₖ k i x) (fun i => eₖ k i x) ∂μ) +
        (∫ x, φ x*geometricBandForm r (fun i => eₖ k i x) (fun i => vₖ k i x) ∂μ) := by
      rw [← integral_add (geometric_integral_integrable hμ hφ.continuous r (vₖ k) (eₖ k))
        (geometric_integral_integrable hμ hφ.continuous r (eₖ k) (vₖ k))]
      apply integral_congr_ae
      filter_upwards [hVA k,hEA k] with x hx hy
      have hF : (fun i => vₖ k i x) = fun i => g k i x := funext hx
      have hE : (fun i => eₖ k i x) = fun i => bandEigenResidual A r (g k) i x := funext hy
      change φ x*bandGeneratorError A r (g k) x = _
      rw [bandGeneratorError_eq,mul_add]
      simp only [hF,hE]
    simp_rw [heq]
    have hZ : (0 : Lp ℝ 2 μ) =ᵐ[μ] fun _ => 0 := Lp.coeFn_zero ..
    have hA : (∫ x, φ x*geometricBandForm r (fun i => V (u i) x)
        (fun _ => (0 : Lp ℝ 2 μ) x) ∂μ) = 0 := by
      rw [← (hwZero φ).2]
      exact integral_congr_ae (hZ.mono fun x hx => by simp only [hx])
    have hB : (∫ x, φ x*geometricBandForm r (fun _ => (0 : Lp ℝ 2 μ) x)
        (fun i => V (u i) x) ∂μ) = 0 := by
      rw [← (hwZero φ).1]
      exact integral_congr_ae (hZ.mono fun x hx => by simp only [hx])
    rw [hA,hB,add_zero] at hLim
    exact hLim
  have hLimits := ((hwLim φ hφ.continuous).const_mul (3/2)).add heLim
  change (∫ x,Lop A φ x*w x ∂μ) ≤ (3/2)*(∫ x,φ x*w x ∂μ)
  refine le_of_tendsto_of_tendsto' (hwLim (Lop A φ) (continuous_Lop hPair.2.1.continuous hφ))
    (by simpa only [add_zero] using hLimits) (fun i => ?_)
  exact graphMajorant_smooth_dual hn hPair r (g i) hr₀ hr₁ (hG i) hφ hφ₀

end YauGap.Selection
