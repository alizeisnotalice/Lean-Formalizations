module
public import Gap.Core.Entropy.FisherSquare
public import Gap.Geometry.HeatTraceCommutation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Fisher information and its Ricci-one dissipation -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace YauGap.Entropy
open YauGap.Geometry
variable {n : ℕ} {u g v : Amb n → ℝ} {x : Amb n}

def fisherPair (u v : Amb n → ℝ) : ℝ := -(∫ x, Real.log (u x) * v x ∂round n)
def heatLoss (u v : Amb n → ℝ) : ℝ :=
  ∫ x, (v x ^ 2 / u x + lapS v x * Real.log (u x)) ∂round n

theorem fisherPair_eq (hn : 0 < n) (hu : ContDiff ℝ ∞ u) (hp : ∀ z, 0 < u z)
    (hv : ∀ x, ‖x‖ = Real.sqrt n → v x = lapS u x) :
    fisherPair u v = ∫ x, ‖gradS u x‖^2 / u x ∂round n := by
  have he : (∫ x, Real.log (u x)*v x ∂round n) =
      ∫ x, Real.log (u x)*lapS u x ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [hv x hx]
  rw [fisherPair,he,← round_green hn hu (hu.log fun z => (hp z).ne')]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [grad_log hu (hp z),real_inner_smul_right,real_inner_self_eq_norm_sq,div_eq_inv_mul]

theorem square_fisherPair (hn : 0 < n) (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z)
    (hv : ∀ x, ‖x‖ = Real.sqrt n → v x = lapS (fun z => g z ^ 2) x) :
    fisherPair (fun z => g z ^ 2) v = 4*(∫ x, ‖gradS g x‖^2 ∂round n) := by
  rw [fisherPair_eq hn (hg.pow 2) (fun z => sq_pos_of_pos (hp z)) hv,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [grad_square hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h := hp z
  field_simp
  ring

theorem loss_square_point (hn : 0 < n) (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z)
    (hx : ‖x‖ = Real.sqrt n) (hv : v x = lapS (fun z => g z ^ 2) x) :
    v x ^ 2 / (g x)^2 + v x*lapS (fun z => Real.log (g z^2)) x =
      8*(lapS g x ^ 2 + driftCost g x * lapS g x) := by
  rw [lap_log hn hx (hg.pow 2) (fun z => sq_pos_of_pos (hp z)),hv,
    grad_square hg,lap_square hn hx hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold driftCost
  have h := hp x
  field_simp
  ring

theorem square_loss (hn : 0 < n) (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z)
    (hv : ContDiff ℝ ∞ v) (he : ∀ x, ‖x‖ = Real.sqrt n → v x = lapS (fun z => g z ^ 2) x) :
    2*fisherPair (fun z => g z ^ 2) v ≤ heatLoss (fun z => g z ^ 2) v := by
  have hl := (hg.pow 2).log (fun z => (sq_pos_of_pos (hp z)).ne')
  have hd := (contDiff_lapS hg).continuous
  have hi := round_int hn ((hv.continuous.pow 2).div (hg.continuous.pow 2)
    (fun z => (sq_pos_of_pos (hp z)).ne'))
  have hEq : heatLoss (fun z => g z^2) v =
      8*((∫ x, lapS g x ^ 2 ∂round n) + ∫ x, driftCost g x * lapS g x ∂round n) := by
    erw [heatLoss,integral_add hi (round_int hn ((contDiff_lapS hv).continuous.mul hl.continuous)),
      round_lap_pair_symm hn hv hl,← integral_add hi
        (round_int hn (hv.continuous.mul (contDiff_lapS hl).continuous)),
      ← integral_add (round_int hn (hd.pow 2))
        (round_int hn ((smooth_driftCost hg hp).continuous.mul hd)),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    exact loss_square_point hn hg hp hx (he x hx)
  rw [hEq,square_fisherPair hn hg hp he]
  linarith only [fisher_square hn hg hp]

theorem fisher_dissipation (hn : 0 < n) (hu : ContDiff ℝ ∞ u) (hp : ∀ z, 0 < u z)
    (hv : ContDiff ℝ ∞ v) (he : ∀ x, ‖x‖ = Real.sqrt n → v x = lapS u x) :
    2*fisherPair u v ≤ heatLoss u v := by
  let g := fun x => Real.sqrt (u x)
  have hsq : (fun x => g x^2) = u := funext fun x => Real.sq_sqrt (hp x).le
  have he' : ∀ x, ‖x‖ = Real.sqrt n → v x = lapS (fun z => g z^2) x := by rw [hsq]; exact he
  have h := square_loss hn (hu.sqrt (fun z => (hp z).ne'))
    (fun z => Real.sqrt_pos.mpr (hp z)) hv he'
  change 2*fisherPair (fun z => g z ^ 2) v ≤ heatLoss (fun z => g z ^ 2) v at h
  rwa [hsq] at h

end YauGap.Entropy

