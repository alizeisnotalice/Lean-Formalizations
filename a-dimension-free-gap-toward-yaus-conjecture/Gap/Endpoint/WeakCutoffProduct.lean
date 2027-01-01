module

public import Gap.Endpoint.WeakVolumeGreen

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem integrable_round_weak_mul {b c : Amb n → ℝ}
    (hb : Integrable b (round n)) (hc : Continuous c) : Integrable (fun x => b x*c x) (round n) := by
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hc.continuousOn
  exact hb.mul_bdd hc.aestronglyMeasurable hC

private theorem integrable_round_weak_inner {d v : Amb n → Amb n}
    (hd : MemLp d 2 (round n)) (hv : Continuous v) :
    Integrable (fun x => ⟪d x,v x⟫_ℝ) (round n) := by
  let hV := memLp_roundSupport (round_support n) hv
  let D := hd.toLp d
  let V := hV.toLp v
  apply (L2.integrable_inner (𝕜 := ℝ) D V).congr
  filter_upwards [hd.coeFn_toLp,hV.coeFn_toLp] with x h₁ h₂
  rw [h₁,h₂]

/-- Multiplication by a genuine smooth round cutoff in the weak
physical Laplacian equation. The Laplacian has the `Δ` sign convention. -/
theorem volume_round_laplacian_mul_smooth (hn : 0 < n)
    {u : Amb n → ℝ} {du : Amb n → Amb n} {Δu : Amb n → ℝ}
    (hu : VolumeHOne u du) (hΔu : Integrable Δu (round n))
    (hWeak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ x, u x*lapS g x ∂round n) = ∫ x, Δu x*g x ∂round n)
    {η g : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g) :
    (∫ x, (η x*u x)*lapS g x ∂round n) =
      ∫ x, (η x*Δu x+u x*lapS η x+2*⟪du x,gradS η x⟫_ℝ)*g x ∂round n := by
  let μ := round n
  let A x := η x*⟪du x,gradS g x⟫_ℝ
  let B x := g x*⟪du x,gradS η x⟫_ℝ
  let C x := u x*⟪gradS η x,gradS g x⟫_ℝ
  let Y x := Δu x*(η x*g x)
  let Z x := u x*(g x*lapS η x)
  have hA : Integrable A μ := by
    simpa only [A,mul_comm] using integrable_round_weak_mul
      (integrable_round_weak_inner hu.2.1 (contDiff_gradS hg).continuous) hη.continuous
  have hB : Integrable B μ := by
    simpa only [B,mul_comm] using integrable_round_weak_mul
      (integrable_round_weak_inner hu.2.1 (contDiff_gradS hη).continuous) hg.continuous
  have hC : Integrable C μ := integrable_round_weak_mul (hu.1.integrable (by norm_num))
    ((contDiff_gradS hη).continuous.inner (contDiff_gradS hg).continuous)
  have hY : Integrable Y μ := integrable_round_weak_mul hΔu (hη.continuous.mul hg.continuous)
  have hZ : Integrable Z μ := integrable_round_weak_mul (hu.1.integrable (by norm_num))
    (hg.continuous.mul (Geometry.contDiff_lapS hη).continuous)
  have h₁ := volumeHOne_round_green hn (volumeHOne_mul_smooth hu hη) hg
  have h₂ := (hWeak (η*g) (hη.mul hg)).symm.trans (volumeHOne_round_green hn hu (hη.mul hg))
  have h₃ := volumeHOne_round_green hn (volumeHOne_mul_smooth hu hg) hη
  simp only [Pi.mul_apply,inner_add_left,real_inner_smul_left] at h₁ h₃
  have h₁' : (∫ x, (η x*u x)*lapS g x ∂μ) = -((∫ x, A x ∂μ)+(∫ x, C x ∂μ)) := by
    rw [← integral_add hA hC]
    have hLeft : (∫ x, (η x*u x)*lapS g x ∂μ) = ∫ x, (u x*η x)*lapS g x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hLeft]
    exact h₁
  have h₂' : (∫ x, Y x ∂μ) = -((∫ x,A x ∂μ)+(∫ x,B x ∂μ)) := by
    rw [← integral_add hA hB]
    change (∫ x, Δu x*(η*g) x ∂μ) = _
    rw [h₂]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [A,B,gradS_product_apply hη hg,inner_add_right,real_inner_smul_right,add_comm]
  have h₃' : (∫ x, Z x ∂μ) = -((∫ x,B x ∂μ)+(∫ x,C x ∂μ)) := by
    rw [← integral_add hB hC]
    have hInner : (∫ x, B x+C x ∂μ) =
        ∫ x, g x*⟪du x,gradS η x⟫_ℝ+u x*⟪gradS g x,gradS η x⟫_ℝ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [B,C,real_inner_comm (gradS η x) (gradS g x)])
    rw [hInner]
    simpa only [Z,mul_assoc] using h₃
  have hR : (∫ x, (η x*Δu x+u x*lapS η x+2*⟪du x,gradS η x⟫_ℝ)*g x ∂μ) =
      (∫ x,Y x ∂μ)+(∫ x,Z x ∂μ)+2*(∫ x,B x ∂μ) := by
    have hInt := integral_add (hY.add hZ) (hB.const_mul 2)
    simp only [Pi.add_apply] at hInt
    rw [integral_add hY hZ,integral_const_mul] at hInt
    rw [← hInt]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Y,Z,B]
      ring)
  rw [hR]
  linarith only [h₁',h₂',h₃']

end YauGap.Endpoint
