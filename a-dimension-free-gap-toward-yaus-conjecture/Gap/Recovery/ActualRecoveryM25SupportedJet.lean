module

public import Gap.Recovery.PhysicalRecoveryWindowBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- Integrating the exact five-factor cutoff derivative may be restricted
to its own positive support: the actual weak first derivative vanishes
on the zero level set. The coefficient is independent of dimension. -/
theorem RecoveryWindow.jet_supported_volume_cost (w : RecoveryWindow) (hw : w.Valid) :
    ∃ D > 0, ∀ {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0≤s)
      (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
      (hc : ∀ k, Measurable (fun x=>c x k)) (hdc : ∀ k, Measurable (fun x=>dc x k))
      (hJ : ∀ k, VolumeHOne (fun x=>c x k) (fun x=>dc x k)),
      let η := fun x => w.value (c x)
      let g := (w.jet hw c dc hJ).gradient
      (∫⁻ x,ENNReal.ofReal (s*‖g x‖^2) ∂round n) ≤
        ENNReal.ofReal D *
          (∑ k : Fin 5, ∫⁻ x in {x | 0<η x},ENNReal.ofReal (s*‖dc x k‖^2) ∂round n) := by
  obtain ⟨D,hD,hBound⟩ := w.jet_gradient_budget hw
  refine ⟨D,hD,?_⟩
  intro n hn s hs c dc hc hdc hJ η g
  let U := {x | 0<η x}
  let F (k : Fin 5) x := ENNReal.ofReal (s*‖dc x k‖^2)
  have hcM : Measurable c := Measurable.of_eval hc
  have hη : Measurable η := w.value_smooth.continuous.measurable.comp hcM
  have hgJ : VolumeHOne η g := by
    apply volumeHOne_congr_ae (w.jet hw c dc hJ).isJet
    · exact ae_of_all _ (w.jet_value hw c dc hJ)
    · exact EventuallyEq.rfl
  have hZero := volumeHOne_gradient_zero_on_value_zero hn hgJ hη
  have hU : MeasurableSet U := measurableSet_lt measurable_const hη
  have hF (k : Fin 5) : Measurable (F k) :=
    (((hdc k).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hSum : Measurable (fun x => ∑ k : Fin 5,F k x) :=
    Finset.measurable_sum _ (fun k _ => hF k)
  have hCost : ∀ᵐ x ∂round n, ENNReal.ofReal (s*‖g x‖^2) ≤
      U.indicator (fun x => ENNReal.ofReal D * (∑ k : Fin 5,F k x)) x := by
    filter_upwards [hZero] with x hx
    by_cases hp : 0 < η x
    · rw [indicator_of_mem hp]
      have hB := hBound c dc hJ x
      have he : ∑ k : Fin 5, s*‖dc x k‖^2 =
          s*(‖dc x 0‖^2+‖dc x 1‖^2+‖dc x 2‖^2+‖dc x 3‖^2+‖dc x 4‖^2) := by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
        change s*‖dc x 0‖^2 + (s*‖dc x 1‖^2 + (s*‖dc x 2‖^2 +
          (s*‖dc x 3‖^2 + s*‖dc x 4‖^2))) = _
        ring
      rw [show (∑ k : Fin 5,F k x) = ENNReal.ofReal (∑ k : Fin 5,s*‖dc x k‖^2) by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hs (sq_nonneg _))],he,← ENNReal.ofReal_mul hD.le]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hB hs).trans_eq (by ring)
    · have hz : η x = 0 := le_antisymm (le_of_not_gt hp) (w.value_between (c x)).1
      rw [hx hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero,ENNReal.ofReal_zero,
        indicator_of_notMem hp]
  refine (lintegral_mono_ae hCost).trans_eq ?_
  rw [lintegral_indicator hU,lintegral_const_mul _ hSum,lintegral_finsetSum _ (fun k _ => hF k)]

end YauGap.Recovery
