module
public import Gap.Core.Entropy.RankOne

/-! # The integrated Ricci-one inequality for a positive square root -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace YauGap.Entropy
open YauGap.Geometry
variable {n : ℕ} {x : Amb n} {g : Amb n → ℝ}

def driftCost (g : Amb n → ℝ) (x : Amb n) := ‖gradS g x‖ ^ 2 * (g x)⁻¹

theorem smooth_driftCost (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) :
    ContDiff ℝ ∞ (driftCost g) :=
  by
    unfold driftCost
    simp only [← real_inner_self_eq_norm_sq]
    exact ((contDiff_gradS hg).inner ℝ (contDiff_gradS hg)).mul (hg.inv (fun z => (hp z).ne'))

theorem grad_pair (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (g f : Amb n → ℝ) :
    ⟪gradS g x,gradS f x⟫_ℝ = fderiv ℝ f x (gradS g x) := by
  rw [← inner_gradient_left,real_inner_comm (gradS g x),gradS,gradS,← inner_proj_both hn hx]

theorem driftCost_pointwise (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (hg : ContDiff ℝ ∞ g) (hp : 0 < g x) :
    ⟪gradS g x,gradS (driftCost g) x⟫_ℝ ≤ hsSq (hessS g x) := by
  let v := gradS g x
  have hd := ((contDiff_gradS hg).differentiable (by simp) x).hasFDerivAt.norm_sq
  have hi := ((hasDerivAt_id' (g x)).inv hp.ne').comp_hasFDerivAt x
    (hg.differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (driftCost g) x v =
      ‖v‖^2 * ((-1 / (g x)^2) * fderiv ℝ g x v) +
        (g x)⁻¹ * (2 * ⟪v,fderiv ℝ (gradS g) x v⟫_ℝ) := by
    have hm := DFunLike.congr_fun (hd.mul hi).fderiv v
    convert hm using 1
    · rfl
    · simp [v,smul_eq_mul]
  have hv : proj x v = v := proj_idempotent hn hx _
  have hf : fderiv ℝ g x v = ‖v‖^2 := by
    rw [← grad_pair hn hx g g,real_inner_self_eq_norm_sq]
  have ht : ⟪v,hessS g x v⟫_ℝ = ⟪v,fderiv ℝ (gradS g) x v⟫_ℝ := by
    change ⟪v,proj x (fderiv ℝ (gradS g) x (proj x v))⟫_ℝ = _
    rw [← proj_inner_swap,hv]
  have hb := energy_cost (hessS g x) v (g x)⁻¹
  rw [ht] at hb
  rw [grad_pair hn hx,he,hf]
  exact le_trans (le_of_eq (by ring)) hb

theorem round_int (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f) : Integrable f (round n) :=
  (isotropic_round_stress hn).integrable hf

theorem hs_continuous (hg : ContDiff ℝ ∞ g) : Continuous (fun x => hsSq (hessS g x)) := by
  have h : Continuous (hessS g) := continuous_proj.clm_comp
    (((contDiff_gradS hg).continuous_fderiv (by simp)).clm_comp continuous_proj)
  exact ((tensorCoordinates (n := n)).continuous_of_finiteDimensional.comp h).norm.pow 2

theorem fisher_square (hn : 0 < n) (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) :
    (∫ x, ‖gradS g x‖ ^ 2 ∂round n) ≤
      (∫ x, lapS g x ^ 2 ∂round n) + ∫ x, driftCost g x * lapS g x ∂round n := by
  have hb := smooth_driftCost hg hp
  have h := integral_mono_ae
    (round_int hn ((contDiff_gradS hg).continuous.inner (contDiff_gradS hb).continuous))
    (round_int hn (hs_continuous hg))
    ((round_support n).mono fun x hx => driftCost_pointwise hn hx hg (hp x))
  rw [round_green hn hg hb] at h
  linarith only [round_bochner hn hg,h]

end YauGap.Entropy
