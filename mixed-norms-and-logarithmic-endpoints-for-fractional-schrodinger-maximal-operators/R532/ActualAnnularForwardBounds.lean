module
public import R532.ActualAnnularColorIntegrable
public import R532.ActualAnnularWeightedReceiver

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem fixedForward_bound (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(lo hi u:ℝ):
    ‖annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2))
      (P.intervalTest G χ (fun _=>lo) (fun _=>hi)) g u‖≤
      B*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖):=
  annularForward_bound _ _ _ B hB (P.intervalTest_bound G χ _ _ B hB hχB)
    (fun u=>(P.intervalTest_measurable G χ _ _ hχ hφ measurable_const measurable_const).comp
      (measurable_const.prodMk measurable_id)) ((Lp.memLp g).integrable (by norm_num)) u

theorem dyadicMax_bound (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j:ℕ)(u:ℝ):
    P.dyadicMax G χ g j u≤B*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖):=by
  unfold dyadicMax
  apply Finset.sup'_le
  intro k hk
  exact P.fixedForward_bound G χ hχ hφ B hB hχB g _ _ u

theorem broadNarrowSum_bound (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(K β ζ:ℝ)(N:ℕ)(u:ℝ):
    P.broadNarrowSum G χ g K β ζ N u≤
      (∑j∈(Finset.range N).filter (fun j=>K^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤K^(-β)),
        (annularFreqWidth j)^(-ζ))*(B*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖)):=by
  unfold broadNarrowSum
  rw[Finset.sum_mul]
  exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (P.dyadicMax_bound G χ hχ hφ B hB hχB g j u)
    (Real.rpow_nonneg (annularFreqWidth_pos _).le _)

theorem broadNarrowSum_measurable (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(K β ζ:ℝ)(N:ℕ):
    Measurable (P.broadNarrowSum G χ g K β ζ N):=
  Finset.measurable_sum _ fun j _=>measurable_const.mul (P.dyadicMax_measurable G χ hχ hφ g j)

theorem fullForward_norm_memLp (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(μ:Measure ℝ)[IsFiniteMeasure μ](p:ℝ≥0∞):
    MemLp (fun u=>‖P.fullForward G χ g u‖) p μ:=
  (memLp_const (B*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖))).mono'
    ((P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm.aestronglyMeasurable)
    (ae_of_all _ fun u=>by rw[Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)];exact P.fixedForward_bound G χ hχ hφ B hB hχB g _ _ u)
end
end R532.AnnularPhase
