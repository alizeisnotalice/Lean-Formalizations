module
public import Gap.Core.Transfer.QuadraticLine

/-! # The two unrestricted target integrals with their exact error densities -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {l Q : ℝ} {J : Amb n → ℝ}

/-- The two heat bounds are allowed to vary with the target. -/
def Window (ρ w : Amb n → ℝ) (l : ℝ) (J : Amb n → ℝ) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ∃ Q d, LocalDensity ρ w l Q d x ∧ 1536*l*Q*d ≤ J x

theorem cont_angle (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A) (hw : ContDiff ℝ ∞ w) :
    Continuous (heatAngle hn l ρ A w) :=
  angle_cont h (heat_symmetric hn _ (normal_symmetric hn h hw))
    (scalarRotationHeat_contDiff hn _ (h.1.mul hw))

theorem cont_direction (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A) (hw : Continuous w)
    (hf : ContDiff ℝ ∞ F) :
    Continuous (fun x => directionCost hn l ρ A w x (gradS F x)) := by
  have hT : Continuous (stressSource ρ A w) := (h.1.continuous.mul hw).smul h.2.1.continuous
  have hd := (contDiff_gradS hf).continuous
  exact ((tensorRotationHeat_continuous hn _ hT).clm_apply hd).inner hd

def volumeWedge (n : ℕ) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w F : Amb n → ℝ) :=
  ∫ x, wedgeCost n l ρ A w x (gradS F x) ∂round n

theorem integral_replace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b v c : X → ℝ} (ha : Integrable (fun x => v x*a x) μ)
    (hb : Integrable (fun x => v x*b x) μ) (hc : Cost μ (fun x => v x*c x) K)
    (he : ∀ᵐ x ∂μ, 0 ≤ v x ∧ a x ≤ 2*b x + c x) :
    (∫ x, v x*a x ∂μ) ≤ 2*(∫ x, v x*b x ∂μ) + K := by
  apply (le_trans _ (add_le_add le_rfl hc.le))
  rw [← integral_const_mul,← integral_add (hb.const_mul _) hc.int]
  apply integral_mono_ae ha ((hb.const_mul _).add hc.int)
  filter_upwards [he] with x hx
  have hh := mul_le_mul_of_nonneg_left hx.2 hx.1
  rwa [mul_add,mul_left_comm _ (2:ℝ)] at hh

theorem normal_replace (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (hF : Continuous F) (hc : Window ρ w l J)
    (hk : Cost (weighted ρ) (fun x => F x^2*J x) K) :
    RoundNormal.angularIHat n hn ρ A l ((fun x => F x^2) ∘ radial n) (w ∘ radial n) ≤
      2*heatNormal hn l ρ A w F + K := by
  rw [← round_normal_trace_angle_kernel_eq_angularIHat hn h hl (F := fun x => F x^2) (hF.pow 2) hw.continuous]
  apply integral_replace (a := normalCost n l ρ A w) (b := heatAngle hn l ρ A w)
    (h.2.2.1.integrable ((hF.pow 2).mul (cont_normalCost hn hl h hw.continuous)))
    (h.2.2.1.integrable ((hF.pow 2).mul (cont_angle hn l h hw))) hk
  filter_upwards [h.2.2.1.2.1] with x hx
  obtain ⟨Q,d,hd,he⟩ := hc x hx
  exact ⟨sq_nonneg _,(normal_bound hn hl h hx hw hd).trans (add_le_add le_rfl he)⟩

theorem wedge_replace (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Continuous w) (hF : ContDiff ℝ ∞ F) (hc : Window ρ w l J)
    (hk : Cost (round n) (fun x => ‖gradS F x‖^2*J x) K) :
    volumeWedge n l ρ A w F ≤ 2*heatProjection hn l ρ A w F + K := by
  have hω := isotropic_round_stress hn
  have ha : Integrable (fun x => wedgeCost n l ρ A w x (gradS F x)) (round n) := by
    apply (hω.integrable (cont_wedgeDensity hn hl h hw (contDiff_gradS hF).continuous)).congr
    filter_upwards [round_support n] with x hx
    exact (wedgeCost_eq hn hx (proj_tangent hn hx _)).symm
  have hb := hω.integrable (cont_direction hn l h hw hF)
  apply (le_trans _ (add_le_add le_rfl hk.le))
  change _ ≤ 2*(∫ x, directionCost hn l ρ A w x (gradS F x) ∂round n) +
    ∫ x, ‖gradS F x‖^2*J x ∂round n
  rw [← integral_const_mul,← integral_add (hb.const_mul _) hk.int]
  apply integral_mono_ae ha ((hb.const_mul _).add hk.int)
  filter_upwards [round_support n] with x hx
  obtain ⟨Q,d,hd,he⟩ := hc x hx
  exact (wedge_bound hn hl h hx (proj_tangent hn hx _) hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

end YauGap.Transfer
