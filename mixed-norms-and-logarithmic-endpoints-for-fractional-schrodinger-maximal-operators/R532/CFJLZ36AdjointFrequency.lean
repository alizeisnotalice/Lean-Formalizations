module
public import R532.CFJLZ36AdjointLayer
public import R532.MixedNecessityPhysical
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def adjointPhase (α:ℝ)(T:ℝ→ℝ)(y η:ℝ):ℝ:=
  (2*Real.pi*η)*y+T y*|2*Real.pi*η|^α

def adjointRaw (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  ∫y,Complex.exp ((-adjointPhase α T y η:ℝ)*Complex.I)*g y

def adjointFrequency (α σ:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  ((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)*adjointRaw α T g η

theorem adjointPhase_measurable (α:ℝ){T:ℝ→ℝ}(hT:Measurable T):
    Measurable (fun z:ℝ×ℝ=>adjointPhase α T z.1 z.2):=by
  unfold adjointPhase
  have hη:Measurable (fun z:ℝ×ℝ=>2*Real.pi*z.2):=measurable_const.mul measurable_snd
  exact (hη.mul measurable_fst).add ((hT.comp measurable_fst).mul ((continuous_abs.measurable.comp hη).pow_const _))

theorem adjointRaw_integrable (α:ℝ){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}
    (hg:Measurable g)(hI:Integrable g)(η:ℝ):
    Integrable (fun y=>Complex.exp ((-adjointPhase α T y η:ℝ)*Complex.I)*g y):=by
  have hm:Measurable (fun y:ℝ=>adjointPhase α T y η):=
    (adjointPhase_measurable α hT).comp (measurable_id.prodMk measurable_const)
  apply hI.bdd_mul (c:=1)
  · exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hm.neg).mul measurable_const)).aestronglyMeasurable
  · exact ae_of_all _ (fun y=>by rw [Complex.norm_exp_ofReal_mul_I])

theorem adjointRaw_continuous {α:ℝ}(hα:0<α){T:ℝ→ℝ}(hT:Measurable T)
    {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):Continuous (adjointRaw α T g):=by
  unfold adjointRaw
  apply continuous_of_dominated (bound:=fun y=>‖g y‖)
  · intro η
    exact (adjointRaw_integrable α hT hg hI η).aestronglyMeasurable
  · intro η
    exact ae_of_all _ (fun y=>by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])
  · exact hI.norm
  · exact ae_of_all _ (fun y=>by
      have H:Continuous (fun η:ℝ=>adjointPhase α T y η):=by
        unfold adjointPhase
        exact ((continuous_const.mul continuous_id).mul continuous_const).add
          (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp ((continuous_const.mul continuous_id).abs)))
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp H.neg).mul continuous_const)).mul continuous_const)

theorem adjointFrequency_continuous {α:ℝ}(hα:0<α)(σ:ℝ){T:ℝ→ℝ}(hT:Measurable T)
    {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):Continuous (adjointFrequency α σ T g):=by
  unfold adjointFrequency
  have hJ:Continuous (fun η:ℝ=>actualJapanese (2*Real.pi*η)^(-σ)):=
    ((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous).comp
      (continuous_const.mul continuous_id)
  exact (Complex.continuous_ofReal.comp hJ).mul (adjointRaw_continuous hα hT hg hI)

theorem adjointFrequency_bound {α σ:ℝ}(hσ:0≤σ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):
    ‖adjointFrequency α σ T g η‖≤∫y,‖g y‖:=by
  unfold adjointFrequency adjointRaw
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (actualJapanese_ge_one _)).le _)]
  have H:‖∫y,Complex.exp ((-adjointPhase α T y η:ℝ)*Complex.I)*g y‖≤∫y,‖g y‖:=by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hN:0≤(∫y,‖g y‖):=by apply integral_nonneg;intro y;exact norm_nonneg _
  exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (by linarith)) H
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem adjointFrequency_conj (α σ:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):
    starRingEnd ℂ (adjointFrequency α σ T g η)=
      ((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)*
        (∫y,Complex.exp ((adjointPhase α T y η:ℝ)*Complex.I)*(starRingEnd ℂ (g y))):=by
  unfold adjointFrequency adjointRaw
  rw [map_mul,Complex.conj_ofReal,←integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    dsimp only
    rw [map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring)

/-- Exact equality between the manuscript's physical angular frequency
integral and the actual normalized Schwartz Fourier inverse. -/
theorem adjointForward_integral (α σ t x:ℝ)(v:GlideSchwartz):
    actualEndpointMultiplier α σ 0 0 0 t x (𝓕⁻ v)=
      ∫η,((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)*
        Complex.exp ((adjointPhase α (fun _=>t) x η:ℝ)*Complex.I)*v η:=by
  unfold actualEndpointMultiplier
  let F:=fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 σ 0 0 0 t x ξ*actualEndpointFourier (𝓕⁻ v) ξ
  have hπ:0<2*Real.pi:=by positivity
  change (∫ξ,F ξ)/(2*(Real.pi:ℂ))=_
  calc
    _=∫η,F ((2*Real.pi)*η):=by
      rw [Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr hπ),Complex.real_smul]
      push_cast
      ring
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        unfold F actualEndpointFourier actualFractionalPhysicalRayIntegrand actualPhaseExp adjointPhase actualLogWeight
        dsimp only
        rw [fourier_fourierInv_eq,show (2*Real.pi*η)/(2*Real.pi)=η by field_simp]
        simp only [Real.rpow_zero,mul_one,div_one,one_mul]
        congr 2
        congr 1
        push_cast
        ring)

end
end R532.CFJLZ36
