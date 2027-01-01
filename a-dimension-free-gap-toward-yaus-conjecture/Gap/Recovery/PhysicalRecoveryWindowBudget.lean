module

public import Gap.Recovery.PhysicalRecoveryWindowJet
public import Gap.Recovery.VolumeHOneZeroSet

@[expose] public noncomputable section

namespace YauGap.Recovery

open Geometry Moving Endpoint Selection MeasureTheory Filter Set
open scoped ContDiff Topology

variable {n : ℕ}

theorem recovery_norm_add_sq {u v : Amb n} :
    ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
  linarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem RecoveryFactorJet.mul_gradient_bound (u v : RecoveryFactorJet n) (x : Amb n) :
    ‖(u.mul v).gradient x‖^2 ≤ 2*(‖u.gradient x‖^2+‖v.gradient x‖^2) := by
  change ‖v.value x • u.gradient x+u.value x • v.gradient x‖^2 ≤ _
  refine recovery_norm_add_sq.trans ?_
  have hu : ‖u.value x • v.gradient x‖ ≤ ‖v.gradient x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.bounds x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (u.bounds x).2
  have hv : ‖v.value x • u.gradient x‖ ≤ ‖u.gradient x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (v.bounds x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (v.bounds x).2
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (by norm_num)

theorem recovery_smul_gradient_bound (a : ℝ) (x : Amb n) {D : ℝ} (ha : |a|≤D) :
    ‖a • x‖^2 ≤ D^2*‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)

theorem recovery_plateau_deriv_bound {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ D ≥ 0, ∀ x, |deriv (activationPlateau a b c d) x|≤D := by
  have hf := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (activationPlateau a b c d) by
    simpa using activationPlateau_smooth a b c d).deriv').continuous
  exact exists_abs_bound_of_compact_support hf (activationPlateau_compact hab hcd).deriv

/-- Dimension-independent pointwise first-jet cost of the exact nested
cutoff, with coefficient chosen before the physical dimension and jets. -/
theorem RecoveryWindow.jet_gradient_budget (w : RecoveryWindow) (hw : w.Valid) :
    ∃ C > 0, ∀ {n : ℕ} (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
      (hC : ∀ i,VolumeHOne (fun x => c x i) (fun x => dc x i)) (x : Amb n),
      ‖(w.jet hw c dc hC).gradient x‖^2 ≤
        C*(‖dc x 0‖^2+‖dc x 1‖^2+‖dc x 2‖^2+‖dc x 3‖^2+‖dc x 4‖^2) := by
  obtain ⟨D₀,hD₀,hA⟩ := recovery_plateau_deriv_bound hw.1 hw.2.1
  obtain ⟨D₁,hD₁,hB⟩ := risingCutoff_deriv_bound hw.2.2.1
  obtain ⟨D₂,hD₂,hM⟩ := risingCutoff_deriv_bound hw.2.2.2.1
  obtain ⟨D₃,hD₃,hT⟩ := recovery_plateau_deriv_bound hw.2.2.2.2.1 hw.2.2.2.2.2
  let D := 1+D₀^2+D₁^2+D₂^2+D₃^2
  refine ⟨64*D,by unfold D; positivity,?_⟩
  intro n c dc hC x
  let u := RecoveryFactorJet.plateau (hC 0) hw.1 hw.2.1
  let v := RecoveryFactorJet.rising (hC 1) hw.2.2.1
  let z := RecoveryFactorJet.rising (hC 2) hw.2.2.1
  let m := RecoveryFactorJet.descending (hC 3) hw.2.2.2.1
  let t := RecoveryFactorJet.plateau (hC 4) hw.2.2.2.2.1 hw.2.2.2.2.2
  have hu : ‖u.gradient x‖^2 ≤ D₀^2*‖dc x 0‖^2 :=
    recovery_smul_gradient_bound _ _ (hA _)
  have hv : ‖v.gradient x‖^2 ≤ D₁^2*‖dc x 1‖^2 :=
    recovery_smul_gradient_bound _ _ (hB _)
  have hz : ‖z.gradient x‖^2 ≤ D₁^2*‖dc x 2‖^2 :=
    recovery_smul_gradient_bound _ _ (hB _)
  have hm : ‖m.gradient x‖^2 ≤ D₂^2*‖dc x 3‖^2 := by
    apply recovery_smul_gradient_bound
    rw [(((risingCutoff_smooth w.m₀ w.m₁).differentiable (by simp) (c x 3)).hasDerivAt.const_sub (1:ℝ)).deriv,abs_neg]
    exact hM _
  have ht : ‖t.gradient x‖^2 ≤ D₃^2*‖dc x 4‖^2 :=
    recovery_smul_gradient_bound _ _ (hT _)
  let W := u.mul (v.mul v)
  let Y := W.mul (z.mul z)
  let Q := Y.mul (m.mul m)
  have hvv := v.mul_gradient_bound v x
  have hzz := z.mul_gradient_bound z x
  have hmm := m.mul_gradient_bound m x
  have hW := u.mul_gradient_bound (v.mul v) x
  have hY := W.mul_gradient_bound (z.mul z) x
  have hQ := Y.mul_gradient_bound (m.mul m) x
  have hFinal := Q.mul_gradient_bound t x
  change ‖(Q.mul t).gradient x‖^2 ≤ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hd₀ : D₀^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₁,sq_nonneg D₂,sq_nonneg D₃]
  have hd₁ : D₁^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₂,sq_nonneg D₃]
  have hd₂ : D₂^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₃]
  have hd₃ : D₃^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₂]
  nlinarith only [hvv,hzz,hmm,hW,hY,hQ,hFinal,hu,hv,hz,hm,ht,
    mul_le_mul_of_nonneg_right hd₀ (sq_nonneg ‖dc x 0‖),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg ‖dc x 1‖),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg ‖dc x 2‖),
    mul_le_mul_of_nonneg_right hd₂ (sq_nonneg ‖dc x 3‖),
    mul_le_mul_of_nonneg_right hd₃ (sq_nonneg ‖dc x 4‖),
    mul_nonneg hD (sq_nonneg ‖dc x 0‖),mul_nonneg hD (sq_nonneg ‖dc x 1‖),
    mul_nonneg hD (sq_nonneg ‖dc x 2‖),mul_nonneg hD (sq_nonneg ‖dc x 3‖),mul_nonneg hD (sq_nonneg ‖dc x 4‖)]

end YauGap.Recovery
