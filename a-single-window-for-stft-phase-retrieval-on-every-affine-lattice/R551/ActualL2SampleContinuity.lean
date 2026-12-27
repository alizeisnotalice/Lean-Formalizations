module
public import R551.ActualTailDensity
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

def shiftMap {d : ℕ} (x : Space d) : C(Space d,Space d) :=
  ⟨fun t=>t-x,continuous_id.sub continuous_const⟩

theorem shiftMap_continuous {d : ℕ} : Continuous (shiftMap (d:=d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.sub continuous_fst

theorem shiftMap_preserving {d : ℕ} (x : Space d) :
    MeasurePreserving (shiftMap x) volume volume := by
  simpa [shiftMap,sub_eq_add_neg] using measurePreserving_add_right volume (-x)

def shiftLp {d : ℕ} (w : ComplexL2 d) (x : Space d) : ComplexL2 d :=
  Lp.compMeasurePreserving (shiftMap x) (shiftMap_preserving x) w

theorem shiftLp_coe {d : ℕ} (w : ComplexL2 d) (x : Space d) :
    (shiftLp w x:Space d→ℂ)=ᵐ[volume] fun t=>w (t-x) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem shiftLp_continuous {d : ℕ} :
    Continuous (fun p : ComplexL2 d×Space d=>shiftLp p.1 p.2) :=
  continuous_fst.compMeasurePreservingLp (shiftMap_continuous.comp continuous_snd)
    (fun p=>shiftMap_preserving p.2) (by simp)

def modLp {d : ℕ} (w : ComplexL2 d) (η : Space d) : ComplexL2 d :=
  (modulatedSignal_memLp (Lp.memLp w) η).toLp (modulatedSignal w η)

theorem modLp_coe {d : ℕ} (w : ComplexL2 d) (η : Space d) :
    (modLp w η:Space d→ℂ)=ᵐ[volume] modulatedSignal w η := MemLp.coeFn_toLp _

theorem modLp_isometry {d : ℕ} (η : Space d) :
    Isometry (fun w : ComplexL2 d=>modLp w η) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [Lp.coeFn_sub (modLp f η) (modLp g η), Lp.coeFn_sub f g,
    modLp_coe f η,modLp_coe g η] with t h1 h2 h3 h4
  rw [h1,h2]
  simp only [Pi.sub_apply]
  rw [h3,h4]
  simp only [modulatedSignal]
  rw [←sub_mul,norm_mul,angularModulation_norm,mul_one]

theorem modLp_continuous_fixed {d : ℕ} (w : ComplexL2 d) : Continuous (modLp w) := by
  rw [continuous_iff_continuousAt]
  intro η
  unfold modLp
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  let F (v : Space d) (t : Space d) := modulatedSignal w v t-modulatedSignal w η t
  have hf (v : Space d) : MemLp (F v) 2 volume :=
    (modulatedSignal_memLp (Lp.memLp w) v).sub (modulatedSignal_memLp (Lp.memLp w) η)
  have he (v : Space d) : eLpNorm (F v) 2 volume=(∫⁻ t, ‖F v t‖ₑ^(2:ℝ))^(1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hf v).aestronglyMeasurable]
    norm_num
  have hfin : (∫⁻ t : Space d, ‖((2:ℂ)*w t)‖ₑ^(2:ℝ))≠⊤ := by
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      ((Lp.memLp w).const_mul (2:ℂ)).eLpNorm_lt_top).ne
  have hbound (v : Space d) (t : Space d) : ‖F v t‖≤‖(2:ℂ)*w t‖ := by
    calc
      _ ≤ ‖modulatedSignal w v t‖+‖modulatedSignal w η t‖ := norm_sub_le _ _
      _ = _ := by simp [modulatedSignal,norm_mul,angularModulation_norm]; ring
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (μ:=volume) (l:=𝓝 η) (F:=fun v t=>‖F v t‖ₑ^(2:ℝ)) (f:=fun _=>0)
    (bound:=fun t=>‖((2:ℂ)*w t)‖ₑ^(2:ℝ))
    (Eventually.of_forall (fun v => (hf v).aestronglyMeasurable.eNorm.pow_const _))
    (Eventually.of_forall (fun v => ae_of_all _ (fun t=>ENNReal.rpow_le_rpow
      (eNorm_le_iff_norm_le.mpr (hbound v t)) (by norm_num))))
    hfin
    (ae_of_all _ (fun t=>by
      have hc : Continuous fun v : Space d => angularModulation v t := by unfold angularModulation; fun_prop
      have hct : Continuous fun v=>F v t := by unfold F modulatedSignal; fun_prop
      have ht := (ENNReal.continuous_rpow_const (y:=2)).comp hct.eNorm |>.continuousAt.tendsto (x:=η)
      change Tendsto (fun v => ‖F v t‖ₑ^(2:ℝ)) (𝓝 η) (𝓝 (‖F η t‖ₑ^(2:ℝ))) at ht
      simpa [F] using ht))
  simp only [lintegral_zero] at h
  have h' := h.ennrpow_const (1/2:ℝ)
  change Tendsto (fun v=>eLpNorm (F v) 2 volume) (𝓝 η) (𝓝 0)
  simpa [he] using h'

theorem modLp_continuous {d : ℕ} :
    Continuous (fun p : ComplexL2 d×Space d=>modLp p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 modLp_continuous_fixed
    (fun η=>(modLp_isometry η).lipschitzWith)

def conjLp {d : ℕ} (w : ComplexL2 d) : ComplexL2 d :=
  Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compLp w

theorem conjLp_continuous {d : ℕ} : Continuous (conjLp (d:=d)) :=
  (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compLpL (p:=2) (μ:=volume)).continuous

theorem sampleLp_eq {d : ℕ} (w : ComplexL2 d) (z : Space d×Space d) :
    conjLp (modLp (shiftLp w z.1) z.2) =
      (sample_memLp (Lp.memLp w) z).toLp (actualSampleFunction w z) := by
  apply Lp.ext
  filter_upwards [Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
      (modLp (shiftLp w z.1) z.2),modLp_coe (shiftLp w z.1) z.2,
      shiftLp_coe w z.1,MemLp.coeFn_toLp (sample_memLp (Lp.memLp w) z)] with t h1 h2 h3 h4
  change conjLp (modLp (shiftLp w z.1) z.2) t=_ at h1
  rw [h1,h2,h4]
  change star ((shiftLp w z.1) t*angularModulation z.2 t)=_
  rw [h3]
  rfl

def sampleLp {d : ℕ} (w : ComplexL2 d) (z : Space d×Space d) : ComplexL2 d :=
  (sample_memLp (Lp.memLp w) z).toLp (actualSampleFunction w z)

theorem sampleLp_continuous {d : ℕ} :
    Continuous (fun p : ComplexL2 d×(Space d×Space d)=>sampleLp p.1 p.2) := by
  simp_rw [sampleLp,←sampleLp_eq]
  exact conjLp_continuous.comp (modLp_continuous.comp
    ((shiftLp_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)))

theorem actualSTFT_inner {d : ℕ} (w f : ComplexL2 d) (z : Space d×Space d) :
    actualSTFT w f z=⟪sampleLp w z,f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  unfold actualSTFT sampleLp
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (sample_memLp (Lp.memLp w) z)] with t ht
  rw [ht]
  simp [actualSampleFunction,RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm]

end R551
