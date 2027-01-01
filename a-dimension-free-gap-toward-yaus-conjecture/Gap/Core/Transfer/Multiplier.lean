module
public import Gap.Core.Transfer.Test

/-! # Weighted multiplier on the marker and its gradient -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem Marker.scalar (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) (hF : Bounded M F) (hu : ContDiff ℝ ∞ u) :
    (∫ x, (F x)^2*(u x)^2 ∂weighted ρ) +
      s*(∫ x, ‖gradS F x‖^2*(u x)^2 ∂round n) ≤
      (∫ x, (G x)^2*(u x)^2 ∂weighted ρ) + 4*s*M^2*volE u := by
  let v := F*(u*u)
  have hv : ContDiff ℝ ∞ v := hm.smooth.mul (hu.mul hu)
  have hω := isotropic_round_stress hn
  have hdf := (contDiff_gradS hm.smooth).continuous
  have hdu := (contDiff_gradS hu).continuous
  have h1 : Integrable (fun x => ‖gradS F x‖^2*(u x)^2) (round n) :=
    hω.integrable ((hdf.norm.pow 2).mul (hu.continuous.pow 2))
  have h2 : Integrable (fun x => ⟪gradS F x,gradS v x⟫_ℝ) (round n) :=
    hω.integrable (hdf.inner (contDiff_gradS hv).continuous)
  have h3 : Integrable (fun x => ‖gradS u x‖^2) (round n) := hω.integrable (hdu.norm.pow 2)
  have hv' := integral_mono_ae h1 ((h2.const_mul 2).add (h3.const_mul (4*M^2)))
    ((round_support n).mono fun x hx => test_lower hm.smooth hu x (hF x hx))
  simp only [Pi.add_apply] at hv'
  rw [integral_add (h2.const_mul 2) (h3.const_mul _),integral_const_mul,integral_const_mul] at hv'
  have hτ := h.2.2.1
  have h4 : Integrable (fun x => (F x)^2*(u x)^2) (weighted ρ) :=
    hτ.integrable ((hm.smooth.continuous.pow 2).mul (hu.continuous.pow 2))
  have h5 : Integrable (fun x => (G x-F x)*v x) (weighted ρ) :=
    hτ.integrable (hm.residual.continuous.mul hv.continuous)
  have h6 : Integrable (fun x => (G x)^2*(u x)^2) (weighted ρ) :=
    hτ.integrable ((hm.source.continuous.pow 2).mul (hu.continuous.pow 2))
  have hw := integral_mono (h4.add (h5.const_mul 2)) h6 (by
    intro x
    simp only [v,Pi.add_apply,Pi.mul_apply]
    linarith only [sq_nonneg ((G x-F x)*u x)])
  simp only [Pi.add_apply] at hw
  rw [integral_add h4 (h5.const_mul _),integral_const_mul,hm.green hn h hv] at hw
  unfold volE
  linarith only [mul_le_mul_of_nonneg_left hv' hs.le,hw]

end YauGap.Transfer
