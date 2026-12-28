module
public import R552.ActualToothBoundaryExtension
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def radialParameters (w : ℂ) : ℝ × ℂ := (‖w‖, w/(‖w‖:ℂ))

theorem radialParameters_unit {w : ℂ} (hw : ‖w‖=1) : radialParameters w=(1,w) := by
  simp [radialParameters,hw]

theorem radialParameters_continuousAt {w : ℂ} (hw : w≠0) : ContinuousAt radialParameters w := by
  unfold radialParameters
  exact continuous_norm.continuousAt.prodMk (continuousAt_id.div
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by exact_mod_cast norm_ne_zero_iff.mpr hw))

theorem radialParameters_mem {w : ℂ} (hlo : 1/2≤‖w‖) (hhi : ‖w‖≤1) :
    radialParameters w∈radialParameterSet := by
  have hp : 0<‖w‖ := by linarith
  refine ⟨⟨hlo,hhi⟩,mem_sphere_zero_iff_norm.mpr ?_⟩
  change ‖w/(‖w‖:ℂ)‖=1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']

theorem actual_toothBoundaryValue_limit {n : ℕ} (p : StrictExponent) {s : ℂ} (hs : ‖s‖=1) :
    Tendsto (diskToothHerglotz n p) (𝓝[Metric.ball 0 1] s) (𝓝 (toothBoundaryValue n p s)) := by
  obtain ⟨L,hL⟩ := actual_toothWeight_lipschitz (n:=n) p
  have hC := radialHerglotzRegularized_continuous (toothWeight_continuous n p) hL
  have hs0 : s≠0 := by intro he; rw [he,norm_zero] at hs; norm_num at hs
  have hq : ((1:ℝ),s)∈radialParameterSet := ⟨by norm_num,mem_sphere_zero_iff_norm.mpr hs⟩
  have hparam : Tendsto radialParameters (𝓝[Metric.ball 0 1] s) (𝓝[radialParameterSet] ((1:ℝ),s)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [←radialParameters_unit hs]
      exact (radialParameters_continuousAt hs0).continuousWithinAt
    · have hl : ∀ᶠ w : ℂ in 𝓝[Metric.ball 0 1] s, 1/2<‖w‖ :=
        (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Ioi_mem_nhds (show (1/2:ℝ)<‖s‖ by rw [hs]; norm_num))
      filter_upwards [hl,self_mem_nhdsWithin] with w hlow hw
      exact radialParameters_mem hlow.le (mem_ball_zero_iff.mp hw).le
  have h := (hC ((1:ℝ),s) hq).tendsto.comp hparam
  apply h.congr'
  have hl : ∀ᶠ w : ℂ in 𝓝[Metric.ball 0 1] s, 1/2<‖w‖ :=
    (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (show (1/2:ℝ)<‖s‖ by rw [hs]; norm_num))
  filter_upwards [hl,self_mem_nhdsWithin] with w hlo hw
  have hhi := mem_ball_zero_iff.mp hw
  have hp : 0<‖w‖ := by linarith
  have hpC : (‖w‖:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hu : ‖w/(‖w‖:ℂ)‖=1 := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  change radialHerglotzRegularized (toothWeight n p) (‖w‖,w/(‖w‖:ℂ))=diskToothHerglotz n p w
  rw [actual_tooth_radialRegularized_inside p hlo.le hhi hu]
  congr 1
  field_simp

theorem actual_toothBoundaryValue_continuous {n : ℕ} (p : StrictExponent) :
    ContinuousOn (toothBoundaryValue n p) (Metric.sphere 0 1) := by
  obtain ⟨L,hL⟩ := actual_toothWeight_lipschitz (n:=n) p
  apply (radialHerglotzRegularized_continuous (toothWeight_continuous n p) hL).comp
    (continuous_const.prodMk continuous_id).continuousOn
  intro s hs
  exact ⟨by norm_num,hs⟩

end R552
