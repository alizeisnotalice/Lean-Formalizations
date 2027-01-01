module
public import Gap.Core.Mixed.Pair
public import Gap.Core.Mixed.CoClosed

/-! # The projected resolvent has a dimension-independent energy bound -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def J (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ) (α : Amb n → Amb n) :=
  Real.sqrt (intrinsic ρ A α) + 2 * (Real.sqrt s * Real.sqrt (curlSq α))

theorem J_nonneg (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ) (α : Amb n → Amb n) :
    0 ≤ J ρ A s α := by unfold J; positivity

theorem split (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s) (hu : ContDiff ℝ ∞ u) :
    ∃ w z : Amb n → ℝ, ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ z ∧
      u = w + z ∧ Charge ρ s w z := by
  obtain ⟨p⟩ := Moving.exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  obtain ⟨w,hw⟩ := smooth_resolvent_exists hn h p hs ⟨u,hu⟩
  have hl := (smooth_resolvent_iff hn h p hs w ⟨u,hu⟩).mp hw
  have hs' := Limit.SmoothSphereTests.smooth w
  exact ⟨w.val,u-w.val,hs',hu.sub hs',(add_sub_cancel _ _).symm,(charge_iff h).mpr hl⟩

theorem energy_sum_charge (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) (hwz : Charge ρ s w z) (hu : u=w+z) :
    energy (weighted ρ) A z + B ρ A w z ≤ mixedEnergy (weighted ρ) A z u := by
  have h1 : mixedEnergy (weighted ρ) A z u =
      mixedEnergy (weighted ρ) A z w + energy (weighted ρ) A z := by
    rw [hu,← intrinsic_grad h z (w+z),Moving.gradS_add hw hz,← intrinsic_grad h z w]
    change _ = _ + mixedEnergy (weighted ρ) A z z
    rw [← intrinsic_grad h z z]
    unfold mixedStressPair
    simp only [Pi.add_apply,inner_add_right]
    exact integral_add (pair_integrable h hz (contDiff_gradS hw).continuous)
      (pair_integrable h hz (contDiff_gradS hz).continuous)
  rw [h1,mixed_comm (f := z) (g := w) h,B,chargeCovariance_eq_gradient hn h hw hz hwz]
  have h2 : 0 ≤ ∫ x, ‖gradS w x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  linarith only [mul_nonneg hs.le h2]

theorem energy_of_split (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hα : ContDiff ℝ ∞ α) (hu : ContDiff ℝ ∞ u) (hη : CoClosed η)
    (he : α = gradS u + η) (hc : covMass η + formMass η = curlSq α)
    (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (hwz : Charge ρ s w z) (hu' : u=w+z) :
    Real.sqrt (energy (weighted ρ) A z) ≤ J ρ A s α ∧
    Real.sqrt (B ρ A w z) ≤ J ρ A s α := by
  let H := mixedEnergy (weighted ρ) A z u
  have h1 := energy_sum_charge hn h hs hw hz hwz hu'
  have h2 := hwz.nonneg hn h hs hw hz
  have h3 := h.2.2.1.energy_nonneg z
  have h4 : energy (weighted ρ) A z ≤ H := (le_add_of_nonneg_right h2).trans h1
  have h5 : B ρ A w z ≤ H := (le_add_of_nonneg_left h3).trans h1
  have h6 := h3.trans h4
  have h7 := (stress_cs h hz hα.continuous).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _))
  have h8 := (hη.pair_bound hn h hs hw hz hwz hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h5) zero_le_two) (by positivity))
  have h9 : H ≤ Real.sqrt H * J ρ A s α := by
    have hi := paired_sum h hz hu hη he
    change _ = H + _ at hi
    unfold J
    linarith only [(abs_le.mp h7).2,(abs_le.mp h8).1,hi]
  have h10 : Real.sqrt H ≤ J ρ A s α := by
    rcases h6.eq_or_lt with he0|hp
    · rw [← he0,Real.sqrt_zero]; exact J_nonneg _ _ _ _
    · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
      rwa [← sq,Real.sq_sqrt h6]
  exact ⟨(Real.sqrt_le_sqrt h4).trans h10,(Real.sqrt_le_sqrt h5).trans h10⟩

end YauGap.Mixed
