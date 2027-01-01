module
public import Gap.Core.Entropy.Derivatives
public import Gap.Core.Entropy.Limit

/-! # Exponential Fisher decay and the sharp entropy inequality -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

theorem fisher_decay (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ shell n, 0 < f z) (ht : 0 ≤ t) :
    J f t ≤ Real.exp (-2*t) * J f 0 := by
  let F := fun r => Real.exp (2*r)*J f r
  let D := fun r => Real.exp (2*r)*(2*J f r-loss f r)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt F (D r) r := by
    have he : HasDerivAt (fun s => Real.exp (2*s)) (Real.exp (2*r)*2) r := by
      simpa using! ((hasDerivAt_id' r).const_mul 2).exp
    convert he.mul (J_deriv hn hf hp hr) using 1
    unfold D
    ring
  have ha : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (J_continuous hn hf hp))
    · intro r hr
      rw [interior_Ici] at hr
      exact (hd r hr).hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
        (J_le_loss hn hf hp (mem_Ioi.mp hr).le))
  have h := ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [F,mul_zero,Real.exp_zero,one_mul] at h
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact h

theorem entropy_of_positive (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    entropy (round n) f ≤ (∫ x, ‖gradS f x‖^2 / f x ∂round n) / 2 := by
  have hj : J f 0 = ∫ x, ‖gradS f x‖^2 / f x ∂round n := by
    rw [J,U_zero,U_zero,fisherPair_eq hn hf hp (fun _ _ => rfl)]
  have h0 : 0 ≤ J f 0 := hj.symm ▸ integral_nonneg fun x => div_nonneg (sq_nonneg _) (hp x).le
  have hps : ∀ z ∈ shell n, 0 < f z := fun z _ => hp z
  have hh := entropy_le_half_fisher (fun t => entropy (round n) (U f t)) (J f) h0
    (U_entropy_continuous hn hf) (fun _ ht => entropy_deriv hn hf hps ht)
    (fun _ ht => fisher_decay hn hf hps ht.le) (U_entropy_limit hn hf)
  simpa only [U_zero,hj] using hh

theorem entropy_of_square (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    entropy (round n) (fun x => f x^2) ≤ 2*(∫ x, ‖gradS f x‖^2 ∂round n) := by
  have h := entropy_of_positive hn (hf.pow 2) (fun x => sq_pos_of_pos (hp x))
  have hi : (∫ x, ‖gradS (fun z => f z ^ 2) x‖^2 / (f x)^2 ∂round n) =
      4*(∫ x, ‖gradS f x‖^2 ∂round n) :=
    (fisherPair_eq hn (hf.pow 2) (fun x => sq_pos_of_pos (hp x))
      (v := lapS (fun z => f z ^ 2)) (fun _ _ => rfl)).symm.trans
      (square_fisherPair hn hf hp (fun _ _ => rfl))
  change entropy (round n) (fun x => f x^2) ≤
    (∫ x, ‖gradS (fun z => f z ^ 2) x‖^2 / (f x)^2 ∂round n) / 2 at h
  linarith only [h,hi]

end YauGap.Entropy
