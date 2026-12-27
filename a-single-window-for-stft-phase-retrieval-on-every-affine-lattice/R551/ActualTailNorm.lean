module
public import R551.ActualTwoFrequency
public import R551.ActualMixtureNorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

def inside {d : ℕ} (R : ℝ) : Set (Space d) := {t | ‖t‖≤R}
def outside {d : ℕ} (R : ℝ) : Set (Space d) := {t | R<‖t‖}

theorem inside_measurable {d : ℕ} (R : ℝ) : MeasurableSet (inside (d:=d) R) :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem outside_measurable {d : ℕ} (R : ℝ) : MeasurableSet (outside (d:=d) R) :=
  measurableSet_lt measurable_const continuous_norm.measurable

theorem outside_compl {d : ℕ} (R : ℝ) : (inside (d:=d) R)ᶜ=outside R := by
  ext t
  simp [inside,outside]

def eL2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (f : X→E) (μ : Measure X) :=
  eLpNorm f 2 μ

def timeTailClass {d : ℕ} (ε : ℕ→ℝ) (f : Space d→ℂ) : Prop :=
  MemLp f 2 volume ∧ ∃ C s : ℝ, 0<C ∧ 0<s ∧ ∀ R : ℕ,
    (eL2 f (volume.restrict (outside R))).toReal≤C*(ε R)^s

theorem tail_eL2_tendsto {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Space d→E} (hf : MemLp f 2 volume) :
    Tendsto (fun R : ℕ => eL2 f (volume.restrict (outside R))) atTop (𝓝 0) := by
  have hfin : (∫⁻t, ‖f t‖ₑ ^ (2:ℝ))≠⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hf.eLpNorm_lt_top).ne
  have h := tendsto_lintegral_of_dominated_convergence' (μ:=volume)
    (bound:=fun t=>‖f t‖ₑ ^ (2:ℝ))
    (F:=fun R : ℕ => (outside (d:=d) R).indicator (fun t=>‖f t‖ₑ ^ (2:ℝ)))
    (f:=fun _=>0)
    (fun i => (hf.aestronglyMeasurable.eNorm.pow_const _).indicator (outside_measurable _))
    (fun n => ae_of_all _ (fun t => by
      by_cases ht : t∈outside (d:=d) n
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]; exact bot_le))
    hfin
    (ae_of_all _ (fun t => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt ‖t‖
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_notMem]
      exact not_lt_of_ge (hN.le.trans (by exact_mod_cast hn))))
  have he (R : ℕ) : eL2 f (volume.restrict (outside R)) =
      (∫⁻t, (outside (d:=d) R).indicator (fun t=>‖f t‖ₑ ^ (2:ℝ)) t) ^ (1/2:ℝ) := by
    rw [eL2,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num),
      lintegral_indicator (outside_measurable _)]
    · norm_num
    · exact hf.aestronglyMeasurable.restrict
  simp only [lintegral_zero] at h
  have h' := h.ennrpow_const (1/2:ℝ)
  simpa [he] using h'

theorem eL2_shift {d : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Space d→E}
    (hf : AEStronglyMeasurable f volume) (x : Space d) :
    eL2 (fun t=>f (t-x)) volume=eL2 f volume := by
  unfold eL2
  simpa [Function.comp_def,sub_eq_add_neg] using
    eLpNorm_comp_measurePreserving (p:=2) hf (measurePreserving_add_right volume (-x))

theorem eL2_inside_shift_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Space d→E}
    (hf : AEStronglyMeasurable f volume) {R L : ℝ} {x : Space d} (hx : R+L<‖x‖) :
    eL2 (fun t=>f (t-x)) (volume.restrict (inside R))≤eL2 f (volume.restrict (outside L)) := by
  unfold eL2
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict (inside_measurable R).nullMeasurableSet,
    ←eLpNorm_indicator_eq_eLpNorm_restrict (outside_measurable L).nullMeasurableSet]
  have hm : AEStronglyMeasurable (fun t=>f (t-x)) volume := by
    simpa [Function.comp_def,sub_eq_add_neg] using hf.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (-x)).quasiMeasurePreserving
  calc
    _ ≤ eLpNorm (fun t=>(outside L).indicator f (t-x)) 2 volume := by
      apply eLpNorm_mono_ae (hm.indicator (inside_measurable _))
      filter_upwards with t
      by_cases ht : t∈inside (d:=d) R
      · have htx : t-x∈outside (d:=d) L := by
          have hn := norm_sub_norm_le x t
          rw [norm_sub_rev] at hn
          change ‖t‖≤R at ht
          change L<‖t-x‖
          linarith
        rw [indicator_of_mem ht,indicator_of_mem htx]
      · simp [indicator_of_notMem ht]

    _ = _ := eL2_shift (hf.indicator (outside_measurable _)) x

theorem eL2_norm_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X→ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ t, f t*g t ∂μ‖ ≤ (eL2 f μ).toReal*(eL2 g μ).toReal := by
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_mul]
  have h := integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff])
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  change _ ≤ lpNorm f 2 μ * lpNorm g 2 μ
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simpa using h

end R551
