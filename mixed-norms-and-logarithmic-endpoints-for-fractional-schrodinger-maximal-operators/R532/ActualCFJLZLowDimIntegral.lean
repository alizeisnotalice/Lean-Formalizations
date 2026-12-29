module
public import R532.ActualCFJLZLowDimBroad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem actualPhaseEvolution_one_norm_bound (φ h) (z:Plane):
    ‖actualPhaseEvolution φ h (fun _=>1) z‖≤∫ξ,‖h ξ‖/(2*Real.pi):=by
  unfold actualPhaseEvolution
  calc
    _≤∫ξ,‖(1:ℂ)*physicalPhaseDensity φ h z ξ‖:=norm_integral_le_integral_norm _
    _=_:=by simp_rw [one_mul,physicalPhaseDensity_norm]

theorem actualPhaseEvolution_cube_integrable (φ:ℝ→ℝ)(h:ℝ→ℂ)
    (hφ:Measurable φ)(hh:Measurable h)(hInt:Integrable h)
    (μ:Measure Plane)[IsFiniteMeasure μ]:
    Integrable (fun z=>‖actualPhaseEvolution φ h (fun _=>1) z‖^3) μ:=by
  let C:=∫ξ,‖h ξ‖/(2*Real.pi)
  have hC:0≤C:=integral_nonneg (fun _=>div_nonneg (norm_nonneg _) (by positivity))
  have hCon:=actualPhaseEvolution_continuous φ h hφ hh hInt (fun _=>1) measurable_const (D:=1) (by norm_num) (by simp)
  apply (integrable_const (C^3)).mono' (hCon.norm.pow 3).aestronglyMeasurable
  exact ae_of_all _ (fun z=>by change ‖‖actualPhaseEvolution φ h (fun _=>1) z‖^3‖≤C^3;rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)];exact pow_le_pow_left₀ (norm_nonneg _) (actualPhaseEvolution_one_norm_bound φ h z) _)

theorem finite_cover_power_integral {α:Type*}(S:Finset α)(μ:Measure Plane)[IsFiniteMeasure μ]
    (A:Set Plane)(hA:MeasurableSet A)(Ω:α→Set Plane)(F:α→Plane→ℝ)(b:ℝ)(hb:0≤b)
    (hΩ:∀i∈S,MeasurableSet (Ω i))(hF:∀i∈S,Integrable (F i) μ)
    (hPos:∀i∈S,∀z,0≤F i z)
    (hCov:∀z∈A,∃i∈S,z∈Ω i∧b≤F i z):
    b*μ.real A≤∑i∈S,∫z in Ω i,F i z ∂μ:=by
  have hI:∀i∈S,Integrable ((Ω i).indicator (F i)) μ:=fun i hi=>(hF i hi).indicator (hΩ i hi)
  have hPoint:∀z,A.indicator (fun _=>b) z≤∑i∈S,(Ω i).indicator (F i) z:=by
    intro z
    by_cases hz:z∈A
    · obtain ⟨i,hi,hzi,hbF⟩:=hCov z hz
      rw [indicator_of_mem hz]
      exact hbF.trans (by
        rw [←indicator_of_mem hzi (F i)]
        exact Finset.single_le_sum (fun j hj=>indicator_nonneg (fun _ _=>hPos j hj _) _) hi)
    · rw [indicator_of_notMem hz]
      exact Finset.sum_nonneg (fun j hj=>indicator_nonneg (fun _ _=>hPos j hj _) _)
  calc
    _=∫z,A.indicator (fun _=>b) z ∂μ:=by rw [integral_indicator hA,integral_const];simp [Measure.real,smul_eq_mul,mul_comm]
    _≤∫z,∑i∈S,(Ω i).indicator (F i) z ∂μ:=
      integral_mono ((integrable_const b).indicator hA) (integrable_finsetSum _ hI) hPoint
    _=_:=by rw [integral_finsetSum _ hI];apply Finset.sum_congr rfl;intro i hi;rw [integral_indicator (hΩ i hi)]

theorem finite_sum_rpow_two_thirds {α:Type*}(S:Finset α)(f:α→ℝ)(hf:∀i∈S,0≤f i):
    (∑i∈S,f i)^(2/3:ℝ)≤∑i∈S,(f i)^(2/3:ℝ):=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hfa:=hf a (Finset.mem_insert_self _ _)
    have hfs:∀i∈s,0≤f i:=fun i hi=>hf i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow hfa (Finset.sum_nonneg hfs) (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)).trans (add_le_add le_rfl (ih hfs))

end R532.CFJLZSelection
