module

public import Gap.Angular.RotationHeatSymmetry
public import Gap.Angular.CoordinateRotation
public import Gap.Angular.RotationMovement

open MeasureTheory Filter InnerProductSpace NormedSpace
open scoped Topology RealInnerProductSpace MeasureTheory

@[expose] public section

namespace YauGap

noncomputable abbrev RoundRotationGroup (n : ℕ) := unitary (End n)

noncomputable def roundRotationHeatProbability (n : ℕ) (hn : 0 < n) (t : NNReal) :
    ProbabilityMeasure (RoundRotationGroup n) :=
  rotationHeatProbability (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n (by exact_mod_cast hn) t

/-- Genuine compact probability convolution acting by orthogonal maps on the
ambient Euclidean space and preserving the sphere of radius `sqrt n`. -/
noncomputable def roundRotationHeatLaw (n : ℕ) (hn : 0 < n) : HalfTimeRotationLaw (RoundRotationGroup n) (Amb n) where
  law t := roundRotationHeatProbability n hn (Real.toNNReal t)
  rotation := Unitary.linearIsometryEquiv
  measurableAction := by
    have h : Continuous (fun p : RoundRotationGroup n × Amb n ↦ ((p.1 : End n)) p.2) := by fun_prop
    exact h.measurable
  rotation_mul a b x := by rw [map_mul]; rfl
  probability _ _ := inferInstance
  halfTime t ht := by
    have ht' : Real.toNNReal t = Real.toNNReal (t/2) + Real.toNNReal (t/2) := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (by positivity)]
      ring
    rw [ht', roundRotationHeatProbability, rotationHeatProbability_convolution]
    let μ : Measure (RoundRotationGroup n) := roundRotationHeatProbability n hn (Real.toNNReal (t/2))
    have hμ : IsProbabilityMeasure μ := inferInstance
    have hFin : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
    have hσ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
    have hfin : SFinite μ := inferInstance
    change (μ.prod μ).map (fun p : RoundRotationGroup n × RoundRotationGroup n ↦ p.1*p.2) =
      (μ.prod μ).map (fun p : RoundRotationGroup n × RoundRotationGroup n ↦ p.2*p.1)
    calc
      _ = ((μ.prod μ).map Prod.swap).map (fun p : RoundRotationGroup n × RoundRotationGroup n ↦ p.1*p.2) :=
        congrArg _ (Measure.prod_swap (μ := μ) (ν := μ)).symm
      _ = _ := by rw [Measure.map_map measurable_mul measurable_swap]; rfl

theorem roundRotationHeatLaw_map_inv {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((roundRotationHeatLaw n hn).law t).map Inv.inv = (roundRotationHeatLaw n hn).law t :=
  rotationHeatProbability_map_inv (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
    (by exact_mod_cast hn) (Real.toNNReal t)

theorem roundRotationHeat_integral_end {n : ℕ} (hn : 0 < n) (t : NNReal) :
    (∫ g : RoundRotationGroup n, (g : End n) ∂(roundRotationHeatProbability n hn t : Measure (RoundRotationGroup n))) =
      Real.exp (-(((n : ℝ)+1)/(n : ℝ)) * (t : ℝ)) • (1 : End n) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let step : Fin (n+2) × Fin (n+2) → ℝ → RoundRotationGroup n := fun p ↦ coordinateRotation (b p.1) (b p.2)
  let m : RoundRotationGroup n →* End n :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hm : Continuous m := continuous_subtypeVal
  have hD : ∀ p s, m (step p s) = exp (s • planeKilling (b p.1) (b p.2)) := by intros; rfl
  have hlim := poissonRotationApprox_moment_tendsto step m hm
    (fun p ↦ planeKilling (b p.1) (b p.2)) (show 0 < (n : ℝ) by exact_mod_cast hn)
    t.2 hD
  have hν := poissonRotationApprox_tendsto_rotationHeatProbability b
    (show 0 < (n : ℝ) by exact_mod_cast hn) t
  have hlim' := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hm hν
  have he := tendsto_nhds_unique hlim' hlim
  have hgen : (1 / (2*(n : ℝ))) • ∑ p : Fin (n+2) × Fin (n+2),
      (planeKilling (b p.1) (b p.2))^2 =
        (-(((n : ℝ)+1)/(n : ℝ))) • (1 : End n) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [Fintype.sum_prod_type]
    let L := ContinuousLinearMap.apply ℝ (Amb n) x
    change L ((1 / (2 * (n : ℝ))) •
      ∑ i, ∑ j, (planeKilling (b i) (b j))^2) = L ((-(((n : ℝ)+1)/(n : ℝ))) • 1)
    simp only [map_smul, map_sum, pow_two]
    exact normalized_coordinate_rotation_generator hn x
  change (∫ g, m g ∂(roundRotationHeatProbability n hn t : Measure (RoundRotationGroup n))) = _
  refine he.trans ?_
  rw [hgen]
  let a : ℝ := -(((n : ℝ)+1)/(n : ℝ))
  let s : ℝ := t
  change exp (s • (a • (1 : End n))) = Real.exp (a*s) • 1
  have heb : s • (a • (1 : End n)) = algebraMap ℝ (End n) (a*s) := by
    rw [smul_smul, mul_comm s a, Algebra.algebraMap_eq_smul_one]
  rw [heb, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]

theorem roundRotationHeat_coordinate_moment {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n} (hw : ‖w‖ = 1) :
    (∫ g, ⟪(roundRotationHeatLaw n hn).rotation g w, w⟫ ∂(roundRotationHeatLaw n hn).law t) =
      Real.exp (-(((n : ℝ)+1)/(n : ℝ)) * t) := by
  let ev : End n →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (Amb n) w)
  have := (roundRotationHeatLaw n hn).probability t ht
  have hInt : Integrable (fun g : RoundRotationGroup n ↦ (g : End n)) ((roundRotationHeatLaw n hn).law t) :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := ev.integral_comp_comm hInt
  change (∫ g : RoundRotationGroup n, ⟪w, (g : End n) w⟫ ∂(roundRotationHeatLaw n hn).law t) =
    ev (∫ g : RoundRotationGroup n, (g : End n) ∂(roundRotationHeatLaw n hn).law t) at he
  change (∫ g : RoundRotationGroup n, ⟪(g : End n) w,w⟫ ∂(roundRotationHeatLaw n hn).law t) = _
  simp_rw [real_inner_comm w _]
  rw [he]
  change ev (∫ g : RoundRotationGroup n, (g : End n) ∂(roundRotationHeatProbability n hn (Real.toNNReal t) : Measure (RoundRotationGroup n))) = _
  rw [roundRotationHeat_integral_end hn, Real.coe_toNNReal _ ht.le, map_smul]
  change Real.exp _ * ⟪w,w⟫ = _
  rw [real_inner_self_eq_norm_sq, hw, one_pow, mul_one]

end YauGap
