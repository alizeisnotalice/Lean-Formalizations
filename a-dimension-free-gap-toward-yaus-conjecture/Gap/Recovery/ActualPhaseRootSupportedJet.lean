module

public import Gap.Recovery.ActualPhaseMarkerRoot

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

theorem RecoveryWindow.rootJet_supported_intrinsic_cost (w : RecoveryWindow) (hw : w.Valid) :
    ∃ D > 0, ∀ {n : ℕ} (hn : 0<n) {ρ : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
      (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
      (hc : ∀ k, Measurable (fun x=>c x k)) (hdc : ∀ k, Measurable (fun x=>dc x k))
      (hJ : ∀ k, VolumeHOne (fun x=>c x k) (fun x=>dc x k)),
      let η := fun x => w.rootValue (c x)
      let g := (w.rootJet hw c dc hJ).gradient
      (∫⁻ x,ENNReal.ofReal ⟪A x (g x),g x⟫_ℝ ∂weighted ρ) ≤
        ENNReal.ofReal D *
          (∑ k : Fin 5, ∫⁻ x in {x | 0<η x},ENNReal.ofReal ⟪A x (dc x k),dc x k⟫_ℝ ∂weighted ρ) := by
  obtain ⟨D,hD,hBound⟩ := w.rootJet_stress_gradient_budget hw
  refine ⟨D,hD,?_⟩
  intro n hn ρ A pair c dc hc hdc hJ η g
  let U := {x | 0<η x}
  let F (k : Fin 5) x := ENNReal.ofReal ⟪A x (dc x k),dc x k⟫_ℝ
  have hcM : Measurable c := Measurable.of_eval hc
  have hη : Measurable η := w.rootValue_smooth.continuous.measurable.comp hcM
  have hgJ : VolumeHOne η g := by
    apply volumeHOne_congr_ae (w.rootJet hw c dc hJ).isJet
    · exact ae_of_all _ (w.rootJet_value hw c dc hJ)
    · exact EventuallyEq.rfl
  have hZero := volumeHOne_gradient_zero_on_value_zero hn hgJ hη
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hZeroW : ∀ᵐ x ∂weighted ρ,η x=0 → g x=0 :=
    (withDensity_absolutelyContinuous _ _).ae_le hZero
  have hU : MeasurableSet U := measurableSet_lt measurable_const hη
  have hF (k : Fin 5) : Measurable (F k) :=
    ((((continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable.comp
      (pair.2.1.continuous.measurable.prodMk (hdc k))).inner (hdc k))).ennreal_ofReal
  have hSum : Measurable (fun x => ∑ k : Fin 5,F k x) :=
    Finset.measurable_sum _ (fun k _ => hF k)
  have hCost : ∀ᵐ x ∂weighted ρ, ENNReal.ofReal ⟪A x (g x),g x⟫_ℝ ≤
      U.indicator (fun x => ENNReal.ofReal D * (∑ k : Fin 5,F k x)) x := by
    filter_upwards [hZeroW,pair.2.2.1.2.1] with x hx hSphere
    by_cases hp : 0 < η x
    · rw [indicator_of_mem hp]
      have hA := (pair.2.2.2 x hSphere).2.1
      have hB := hBound c dc hJ x (A x) hA
      have he : ∑ k : Fin 5,⟪A x (dc x k),dc x k⟫_ℝ =
          ⟪A x (dc x 0),dc x 0⟫_ℝ+⟪A x (dc x 1),dc x 1⟫_ℝ+⟪A x (dc x 2),dc x 2⟫_ℝ+
          ⟪A x (dc x 3),dc x 3⟫_ℝ+⟪A x (dc x 4),dc x 4⟫_ℝ := by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
        change ⟪A x (dc x 0),dc x 0⟫_ℝ + (⟪A x (dc x 1),dc x 1⟫_ℝ+
          (⟪A x (dc x 2),dc x 2⟫_ℝ+(⟪A x (dc x 3),dc x 3⟫_ℝ+⟪A x (dc x 4),dc x 4⟫_ℝ)))=_
        ring
      rw [show (∑ k : Fin 5,F k x) = ENNReal.ofReal (∑ k : Fin 5,⟪A x (dc x k),dc x k⟫_ℝ) by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hA.2.2.1 _) ],he,← ENNReal.ofReal_mul hD.le]
      exact ENNReal.ofReal_le_ofReal hB
    · have hz : η x = 0 := le_antisymm (le_of_not_gt hp) (w.rootValue_nonneg (c x))
      rw [hx hz,map_zero,inner_zero_right,ENNReal.ofReal_zero,
        indicator_of_notMem hp]
  refine (lintegral_mono_ae hCost).trans_eq ?_
  rw [lintegral_indicator hU,lintegral_const_mul _ hSum,lintegral_finsetSum _ (fun k _ => hF k)]


end YauGap.Recovery
