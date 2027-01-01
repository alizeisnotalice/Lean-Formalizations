module

public import Gap.Endpoint.BoundedWeakGreen
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

private theorem integrable_round_weak_pairing {a b : Amb n → Amb n}
    (ha : MemLp a 2 (round n)) (hb : MemLp b 2 (round n)) :
    Integrable (fun y => ⟪a y,b y⟫_ℝ) (round n) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)).congr
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- Product of two bounded weak physical functions whose round
Laplacians are only integrable. The cross term uses their L² jets. -/
theorem round_weak_laplacian_mul_bounded (hn : 0 < n)
    {u v : Amb n → ℝ} {du dv : Amb n → Amb n} {Lu Lv : Amb n → ℝ}
    (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    (hLu : Integrable Lu (round n)) (hLv : Integrable Lv (round n))
    (hWeakU : ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
      (∫ x, u x*lapS f x ∂round n) = ∫ x, Lu x*f x ∂round n)
    (hWeakV : ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
      (∫ x, v x*lapS f x ∂round n) = ∫ x, Lv x*f x ∂round n)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hUb : ∀ᵐ x ∂round n, |u x| ≤ M) (hVb : ∀ᵐ x ∂round n, |v x| ≤ N) :
    let H x := Lu x*v x+Lv x*u x+2*⟪du x,dv x⟫_ℝ
    (Integrable H (round n)) ∧ ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ x, (u x*v x)*lapS g x ∂round n) = ∫ x, H x*g x ∂round n := by
  let μ := round n
  let Y x := Lu x*v x
  let Z x := Lv x*u x
  let D x := ⟪du x,dv x⟫_ℝ
  have hY : Integrable Y μ := hLu.mul_bdd hv.1.aestronglyMeasurable
    (hVb.mono fun _ h => Real.norm_eq_abs _ ▸ h)
  have hZ : Integrable Z μ := hLv.mul_bdd hu.1.aestronglyMeasurable
    (hUb.mono fun _ h => Real.norm_eq_abs _ ▸ h)
  have hD : Integrable D μ := integrable_round_weak_pairing hu.2.1 hv.2.1
  refine ⟨(hY.add hZ).add (hD.const_mul 2),?_⟩
  intro g hg
  let J x := v x*⟪du x,gradS g x⟫_ℝ
  let K x := u x*⟪dv x,gradS g x⟫_ℝ
  have hGrad := memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous
  have hJ : Integrable J μ := (integrable_round_weak_pairing hu.2.1 hGrad).bdd_mul
    hv.1.aestronglyMeasurable (hVb.mono fun _ h => Real.norm_eq_abs _ ▸ h)
  have hK : Integrable K μ := (integrable_round_weak_pairing hv.2.1 hGrad).bdd_mul
    hu.1.aestronglyMeasurable (hUb.mono fun _ h => Real.norm_eq_abs _ ▸ h)
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hg.continuous.continuousOn
  have hB₀ : 0 ≤ B := by obtain ⟨x,hx⟩ := hB.exists; exact (norm_nonneg _).trans hx
  have huG : ∀ᵐ x ∂μ, |(u*g) x| ≤ M*B := by
    filter_upwards [hUb,hB] with x hx hb
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul hx (Real.norm_eq_abs _ ▸ hb) (abs_nonneg _) hM
  have hvG : ∀ᵐ x ∂μ, |(v*g) x| ≤ N*B := by
    filter_upwards [hVb,hB] with x hx hb
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul hx (Real.norm_eq_abs _ ▸ hb) (abs_nonneg _) hN
  have hGU := round_weak_green_bounded hn hu hLu hWeakU (volumeHOne_mul_smooth hv hg)
    (mul_nonneg hN hB₀) hvG
  have hGV := round_weak_green_bounded hn hv hLv hWeakV (volumeHOne_mul_smooth hu hg)
    (mul_nonneg hM hB₀) huG
  have hProd := volumeHOne_round_green hn (volumeHOne_mul_bounded hu hv hM hN hUb hVb) hg
  have hDg : Integrable (fun x => D x*g x) μ := hD.mul_bdd hg.continuous.aestronglyMeasurable hB
  have hYg : Integrable (fun x => Y x*g x) μ := hY.mul_bdd hg.continuous.aestronglyMeasurable hB
  have hZg : Integrable (fun x => Z x*g x) μ := hZ.mul_bdd hg.continuous.aestronglyMeasurable hB
  have hU' : (∫ x, Y x*g x ∂μ) = -((∫ x, D x*g x ∂μ)+(∫ x,J x ∂μ)) := by
    rw [← integral_add hDg hJ]
    convert hGU using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Y,Pi.mul_apply]; ring
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [D,J,inner_add_right,real_inner_smul_right]
        ring
  have hV' : (∫ x, Z x*g x ∂μ) = -((∫ x, D x*g x ∂μ)+(∫ x,K x ∂μ)) := by
    rw [← integral_add hDg hK]
    convert hGV using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Z,Pi.mul_apply]; ring
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [D,K,inner_add_right,real_inner_smul_right,real_inner_comm (dv x) (du x)]
        ring
  have hProd' : (∫ x, (u x*v x)*lapS g x ∂μ) =
      -((∫ x, J x ∂μ)+(∫ x,K x ∂μ)) := by
    rw [← integral_add hJ hK]
    convert hProd using 1
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [J,K,inner_add_left,real_inner_smul_left,add_comm]
  have hR : (∫ x, (Lu x*v x+Lv x*u x+2*⟪du x,dv x⟫_ℝ)*g x ∂μ) =
      (∫ x, Y x*g x ∂μ)+(∫ x, Z x*g x ∂μ)+2*(∫ x, D x*g x ∂μ) := by
    have hI := integral_add (hYg.add hZg) (hDg.const_mul 2)
    simp only [Pi.add_apply] at hI
    rw [integral_add hYg hZg,integral_const_mul] at hI
    rw [← hI]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Y,Z,D]; ring
  dsimp only
  rw [hR]
  linarith only [hU',hV',hProd']

end YauGap.Endpoint
