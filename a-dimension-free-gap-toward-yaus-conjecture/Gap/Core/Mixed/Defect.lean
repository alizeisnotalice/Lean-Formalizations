module
public import Gap.Core.Mixed.Hodge
public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Core.SmoothResolvent

/-! # Bilinearity of the global defect and the true charge graph -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def B (ρ : Amb n → ℝ) (A : Amb n → End n) (f g : Amb n → ℝ) :=
  mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2

def D (ρ : Amb n → ℝ) (A : Amb n → End n) (f : Amb n → ℝ) :=
  defectFormValue (weighted ρ) A f

def err (ρ : Amb n → ℝ) (A : Amb n → End n) (a b : Amb n → ℝ) :=
  D ρ A a + D ρ A b + energy (weighted ρ) A (a-b)

def Charge (ρ : Amb n → ℝ) (s : ℝ) (f g : Amb n → ℝ) :=
  ∀ x, ‖x‖ = Real.sqrt n → ρ x * g x = -s * lapS f x

theorem charge_iff (h : SmoothPair ρ A) : Charge ρ s f g ↔
    ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ f x = g x := by
  unfold Charge Xop
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [div_eq_iff (h.2.2.2 x hx).1.ne',mul_comm (g x),neg_mul,eq_comm]

theorem D_nonneg (hn : 2 ≤ n) (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) :
    0 ≤ D ρ A f :=
  sub_nonneg.mpr (by simpa only [add_zero] using regularHalfBound n hn ρ A h f hf)

theorem B_diag (ρ : Amb n → ℝ) (A : Amb n → End n) (f : Amb n → ℝ) :
    B ρ A f f = D ρ A f := by
  have he : stressCovariance (weighted ρ) f f = variance (weighted ρ) f := by
    simp only [stressCovariance,variance,sq]
  unfold B D defectFormValue
  rw [he,one_div,div_eq_inv_mul]
  rfl

theorem mixed_comm (h : SmoothPair ρ A) :
    mixedEnergy (weighted ρ) A f g = mixedEnergy (weighted ρ) A g f := by
  apply integral_congr_ae
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  rw [hx.2.1,real_inner_comm]

theorem B_comm (h : SmoothPair ρ A) (f g : Amb n → ℝ) : B ρ A f g = B ρ A g f := by
  rw [B,B,mixed_comm (f := f) (g := g) h]
  have he : stressCovariance (weighted ρ) f g = stressCovariance (weighted ρ) g f :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [he]

theorem B_linear (hn : 0 < n) (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    B ρ A f (r • g + u) = r * B ρ A f g + B ρ A f u := by
  let μ := weighted ρ
  have hs := h.2.2.1
  have hL := continuous_Lop h.2.1.continuous hf
  have he : mixedEnergy μ A f (r • g + u) = r*mixedEnergy μ A f g + mixedEnergy μ A f u := by
    unfold μ
    rw [mixedEnergy_eq_integral_Lop hn h hf (g := r • g + u) ((hg.const_smul r).add hu),
      mixedEnergy_eq_integral_Lop hn h hf hg,mixedEnergy_eq_integral_Lop hn h hf hu]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
    have hi : Integrable (fun x => g x * Lop A f x) μ := hs.integrable (hg.continuous.mul hL)
    have hj : Integrable (fun x => u x * Lop A f x) μ := hs.integrable (hu.continuous.mul hL)
    rw [integral_add (hi.const_mul _) hj,integral_const_mul]
  let c := fun (v : Amb n → ℝ) (x : Amb n) => v x - ∫ y, v y ∂μ
  have hc (x : Amb n) : c (r • g + u) x = r*c g x + c u x := by
    unfold c
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [integral_add ((hs.integrable hg.continuous).const_mul r) (hs.integrable hu.continuous),
      integral_const_mul]
    ring
  have hv : stressCovariance μ f (r • g + u) =
      r*stressCovariance μ f g + stressCovariance μ f u := by
    have hI (v : Amb n → ℝ) (hv : Continuous v) : Integrable (fun x => c f x * c v x) μ :=
      hs.integrable ((hf.continuous.sub continuous_const).mul (hv.sub continuous_const))
    change (∫ x, c f x * c (r • g + u) x ∂μ) =
      r * (∫ x, c f x * c g x ∂μ) + ∫ x, c f x * c u x ∂μ
    simp only [hc,mul_add,mul_left_comm (c f _) r]
    rw [integral_add ((hI g hg.continuous).const_mul r) (hI u hu.continuous),integral_const_mul]
  unfold B
  rw [he,hv]
  ring

end YauGap.Mixed
