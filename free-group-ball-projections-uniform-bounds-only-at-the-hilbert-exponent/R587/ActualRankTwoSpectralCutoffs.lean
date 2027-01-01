module
public import R587.PublicPaperVocabulary
public import R587.ActualRankTwoSpectralCFC
@[expose] public section
noncomputable section
namespace R587
open scoped Topology InnerProductSpace
open Filter Set MeasureTheory

-- R587.radialCutoff is defined in the literal public mathematical vocabulary.

theorem radialCutoff_cont (c:ℝ)(m:ℕ):Continuous (radialCutoff c m):=by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_range (c:ℝ)(m:ℕ)(x:ℝ):radialCutoff c m x∈Icc (0:ℝ) 1:=by
  unfold radialCutoff
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def radialCutoffMap (c:ℝ)(m:ℕ):C(gppwSpectrumInterval,ℝ):=
  ⟨radialCutoff c m ∘ Subtype.val,(radialCutoff_cont c m).comp continuous_subtype_val⟩

def radialCutIndicator (c:ℝ)(x:ℝ):ℝ:=if c≤x then 1 else 0

theorem radialCutIndicator_range (c x:ℝ):radialCutIndicator c x∈Icc (0:ℝ) 1:=by
  unfold radialCutIndicator
  split <;> norm_num

theorem radialCutIndicator_measurable (c:ℝ):Measurable (radialCutIndicator c):=by
  exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

theorem radialCutoff_tendsto (c x:ℝ):
    Tendsto (fun m:ℕ=>radialCutoff c m x) atTop (𝓝 (radialCutIndicator c x)):=by
  apply tendsto_const_nhds.congr'
  by_cases h:c≤x
  · apply Eventually.of_forall
    intro m
    unfold radialCutIndicator radialCutoff
    change (if c≤x then 1 else 0) = max 0 (min 1 (1+(m:ℝ)*(x-c)))
    have hn:0≤(m:ℝ)*(x-c):=mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h)
    rw [if_pos h,min_eq_left (show (1:ℝ)≤1+(m:ℝ)*(x-c) by linarith),max_eq_right (by norm_num)]
  · have hcx:0<c-x:=by linarith
    obtain ⟨M,hM⟩:=exists_nat_ge (1/(c-x))
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm':(M:ℝ) ≤ (m:ℝ) :=by exact_mod_cast hm
    have hh:1≤(m:ℝ)*(c-x):=(div_le_iff₀ hcx).mp (hM.trans hm')
    unfold radialCutoff radialCutIndicator
    rw [if_neg h,max_eq_left]
    exact (min_le_right _ _).trans (by nlinarith)

def radialCutoffOp (c:ℝ)(m:ℕ):GPPWOp:=gppwCFC (radialCutoffMap c m)

theorem radialCutoffOp_mem (c:ℝ)(m:ℕ):radialCutoffOp c m∈groupVN FreeRankTwo:=
  rankTwo_CFC_mem _

theorem radialCutoffOp_selfadjoint (c:ℝ)(m:ℕ):IsSelfAdjoint (radialCutoffOp c m):=
  rankTwo_CFC_selfadjoint _

theorem radialCutoffOp_cfc (c:ℝ)(m:ℕ):radialCutoffOp c m=cfc (radialCutoff c m) gppwAdjacency:=by
  unfold radialCutoffOp gppwCFC
  rw [cfc_apply _ _ (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star) (radialCutoff_cont c m).continuousOn]
  rfl

theorem radialCutoffOp_norm (c:ℝ)(m:ℕ):‖radialCutoffOp c m‖≤1:=by
  rw [radialCutoffOp_cfc]
  apply norm_cfc_le (by norm_num)
  intro x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (radialCutoff_range c m x).1]
  exact (radialCutoff_range c m x).2

theorem radialCutoff_L2_error (c:ℝ):
    Tendsto (fun m:ℕ=>∫ x:gppwSpectrumInterval,
      (radialCutoff c m x-radialCutIndicator c x)^2 ∂gppwKestenMeasure) atTop (𝓝 0):=by
  have H:=tendsto_integral_of_dominated_convergence (μ:=gppwKestenMeasure)
    (F:=fun m (x:gppwSpectrumInterval)=>(radialCutoff c m x-radialCutIndicator c x)^2)
    (f:=fun _=>0) (fun _=>1)
    (fun m=>(((radialCutoff_cont c m).comp continuous_subtype_val).measurable.sub
      ((radialCutIndicator_measurable c).comp measurable_subtype_coe) |>.pow_const 2).aestronglyMeasurable)
    (integrable_const _)
    (fun m=>Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h₁:=radialCutoff_range c m x
      have h₂:=radialCutIndicator_range c x
      have ha:-(1:ℝ)≤radialCutoff c m x-radialCutIndicator c x:=by linarith [h₁.1,h₂.2]
      have hb:radialCutoff c m x-radialCutIndicator c x≤1:=by linarith [h₁.2,h₂.1]
      nlinarith [mul_nonneg (by linarith : 0≤1+(radialCutoff c m x-radialCutIndicator c x)) (by linarith : 0≤1-(radialCutoff c m x-radialCutIndicator c x))]))
    (Eventually.of_forall (fun x=>by
      have H:=(radialCutoff_tendsto c x).sub (tendsto_const_nhds (x:=radialCutIndicator c x))
      simpa using H.pow 2))
  simpa using H

theorem radialCutoff_column_cauchy (c:ℝ):CauchySeq (fun m=>radialCutoffOp c m deltaIdentity):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he:=Metric.tendsto_nhds.mp (radialCutoff_L2_error c) (ε^2/8) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp he
  refine ⟨N,?_⟩
  intro n hn m hm
  have hn':=(hN n hn)
  have hm':=(hN m hm)
  rw [dist_eq_norm,sub_zero,Real.norm_eq_abs] at hn' hm'
  rw [dist_eq_norm]
  have hd:‖radialCutoffOp c n deltaIdentity-radialCutoffOp c m deltaIdentity‖^2=
      ∫ x:gppwSpectrumInterval,(radialCutoff c n x-radialCutoff c m x)^2 ∂gppwKestenMeasure:=
    rankTwo_CFC_difference_sq _ _
  have hi (j:ℕ) : Integrable (fun x:gppwSpectrumInterval=>(radialCutoff c j x-radialCutIndicator c x)^2)
      gppwKestenMeasure:=by
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact (((radialCutoff_cont c j).comp continuous_subtype_val).measurable.sub
          ((radialCutIndicator_measurable c).comp measurable_subtype_coe) |>.pow_const 2).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h₁:=radialCutoff_range c j x
      have h₂:=radialCutIndicator_range c x
      have ha:-(1:ℝ)≤radialCutoff c j x-radialCutIndicator c x:=by linarith [h₁.1,h₂.2]
      have hb:radialCutoff c j x-radialCutIndicator c x≤1:=by linarith [h₁.2,h₂.1]
      nlinarith [mul_nonneg (by linarith : 0≤1+(radialCutoff c j x-radialCutIndicator c x)) (by linarith : 0≤1-(radialCutoff c j x-radialCutIndicator c x))]
  have hh: (∫ x:gppwSpectrumInterval,(radialCutoff c n x-radialCutoff c m x)^2 ∂gppwKestenMeasure)≤
      ∫ x:gppwSpectrumInterval,2*(radialCutoff c n x-radialCutIndicator c x)^2+
        2*(radialCutoff c m x-radialCutIndicator c x)^2 ∂gppwKestenMeasure:=by
    apply integral_mono
    · exact (((radialCutoff_cont c n).comp continuous_subtype_val).sub
        ((radialCutoff_cont c m).comp continuous_subtype_val) |>.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · exact (hi n |>.const_mul 2).add (hi m |>.const_mul 2)
    · intro x
      nlinarith [sq_nonneg (radialCutoff c n x+radialCutoff c m x-2*radialCutIndicator c x)]
  rw [integral_add (hi n |>.const_mul 2) (hi m |>.const_mul 2),integral_const_mul,integral_const_mul] at hh
  have hh₁:= (abs_lt.mp hn').2
  have hh₂:= (abs_lt.mp hm').2
  by_contra! h
  nlinarith [norm_nonneg (radialCutoffOp c n deltaIdentity-radialCutoffOp c m deltaIdentity)]

end R587
