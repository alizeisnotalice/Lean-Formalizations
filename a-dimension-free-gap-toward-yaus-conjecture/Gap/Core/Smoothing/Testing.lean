module
public import Gap.Core.Smoothing.Density

/-! # Moment identities for simultaneous smoothing -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace YauGap.Smoothing
variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem haar_param (n : ℕ) : CompactParam (H n) (fun U => U) :=
  ⟨aestronglyMeasurable_id, univ, isCompact_univ, ae_of_all _ mem_univ⟩

def massTest (f : Amb n → ℝ) (p : Amb n × End n) (U : Orth n) : ℝ := f (op U p.1)

def tensorTest (f : Amb n → End n →L[ℝ] ℝ) (p : Amb n × End n) (U : Orth n) : ℝ :=
  f (op U p.1) (push (op U) p.2)

theorem continuous_massTest {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (massTest f)) :=
  hf.comp (((continuous_op n).comp continuous_snd).clm_apply continuous_fst.fst)

theorem continuous_tensorTest {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (tensorTest f)) :=
  (hf.comp (((continuous_op n).comp continuous_snd).clm_apply continuous_fst.fst)).clm_apply
    (continuous_push ((continuous_op n).comp continuous_snd) continuous_fst.snd)

def alongMass (τ : Measure (Amb n)) (f : Amb n → ℝ) (U : Orth n) : ℝ :=
  ∫ x, f (op U x) ∂τ

def alongTensor (τ : Measure (Amb n)) (A : Amb n → End n) (f : Amb n → End n →L[ℝ] ℝ)
    (U : Orth n) : ℝ := ∫ x, f (op U x) (push (op U) (A x)) ∂τ

theorem continuous_alongMass (h : IsStress τ A) {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (alongMass τ f) := by
  have := h.1
  exact (input_param h).continuous_integral (f := fun U p => massTest f p U)
    ((continuous_massTest hf).comp continuous_swap)

theorem continuous_alongTensor (h : IsStress τ A) {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    Continuous (alongTensor τ A f) := by
  have := h.1
  exact (input_param h).continuous_integral (f := fun U p => tensorTest f p U)
    ((continuous_tensorTest hf).comp continuous_swap)

theorem rawMass_test (hn : 0 < n) (h : IsStress τ A) (k : ℕ)
    {f : Amb n → ℝ} (hf : Continuous f) :
    (∫ y, rawMass τ k y * f y ∂round n) =
      orbitMass n (2*k+2) * ∫ U, peak U ^ k * alongMass τ f U ∂H n := by
  have := h.1
  let L (y : Amb n) := f y • ContinuousLinearMap.id ℝ ℝ
  have hL : Continuous L := hf.smul continuous_const
  have hp := paired_average (input_param h) (op_param n) (round_param n)
    (smooth_scalarFun n k).continuous hL
  have he (y : Amb n) (r : ℝ) : L y r = r * f y := mul_comm _ _
  simp only [he] at hp
  refine hp.trans ?_
  refine Eq.trans ?_ (congrArg (orbitMass n (2*k+2) * ·) (swapped_average (input_param h) (haar_param n) (continuous_massTest hf)
    ((continuous_peak n).pow k)))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.2.1] with x hx
  exact transfer_mass hn k hx hf

theorem rawTensor_test (hn : 0 < n) (h : IsStress τ A) (k : ℕ)
    {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    (∫ y, f y (rawTensor τ A k y) ∂round n) =
      orbitMass n (2*k+2) * ∫ U, peak U ^ k * alongTensor τ A f U ∂H n := by
  have := h.1
  have hp := paired_average (input_param h) (op_param n) (round_param n)
    (smooth_tensorFun n k).continuous hf
  refine hp.trans ?_
  refine Eq.trans ?_ (congrArg (orbitMass n (2*k+2) * ·) (swapped_average (input_param h) (haar_param n) (continuous_tensorTest hf)
    ((continuous_peak n).pow k)))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.2.1] with x hx
  exact transfer_tensor hn k hx (A x) hf

end YauGap.Smoothing
