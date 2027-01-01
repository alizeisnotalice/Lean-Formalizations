module
public import R587.ActualGapProbability
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
variable {Ω:Type*}[MeasurableSpace Ω]

def realUpperTail (μ:Measure Ω)(f:Ω→ℝ)(t:ℝ):ℝ:=μ.real {x|t < f x}

theorem realUpperTail_measurable (μ:Measure Ω)[IsFiniteMeasure μ](f:Ω→ℝ):
    Measurable (realUpperTail μ f):=by
  apply Antitone.measurable
  intro x y hxy
  exact measureReal_mono (fun z hz=>lt_of_le_of_lt hxy hz)

theorem realUpperTail_intervalIntegrable (μ:Measure Ω)[IsProbabilityMeasure μ](f:Ω→ℝ)(a b:ℝ):
    IntervalIntegrable (realUpperTail μ f) volume a b:=by
  apply intervalIntegrable_iff.mpr
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)):=⟨by rw [Measure.restrict_apply_univ,Real.volume_uIoc];exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound (realUpperTail_measurable μ f).aestronglyMeasurable 1
    (Eventually.of_forall (fun x=>by
      unfold realUpperTail
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one))

/-- Actual finite interval version of layer cake for a bounded
nonnegative variable. All tails are true measure probabilities. -/
theorem bounded_layercake_interval (μ:Measure Ω)[IsProbabilityMeasure μ](f:Ω→ℝ)
    (hf:Measurable f){T:ℝ}(hT:0≤T)(hbound:∀x,f x∈Icc 0 T):
    (∫x,f x ∂μ)=∫ t in (0:ℝ)..T,realUpperTail μ f t:=by
  have hi:Integrable f μ:=Integrable.of_bound hf.aestronglyMeasurable T
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hbound x).1];exact (hbound x).2))
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall (fun x=>(hbound x).1))]
  change (∫ t in Ioi 0,realUpperTail μ f t)=_
  rw [intervalIntegral.integral_of_le hT]
  let S:=Iic T
  have he:∀t,realUpperTail μ f t=S.indicator (realUpperTail μ f) t:=by
    intro t
    by_cases h:t ≤ T
    · simp [S,h]
    · have hh:{x|t < f x}=∅:=by
        ext x
        simp
        linarith [(hbound x).2]
      simp [S,h,realUpperTail,hh]
  simp_rw [he] 
  -- use original tail as integrand on the retained interval
  rw [MeasureTheory.integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs:Iic T∩Ioi 0=Ioc 0 T:=by ext t; simp [and_comm]
  rw [hs]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp [S,ht.2]

def truncLength (f:Ω→ℝ)(T:ℝ)(x:Ω):ℝ:=min (f x) T

theorem truncLength_measurable {f:Ω→ℝ}(hf:Measurable f)(T:ℝ):
    Measurable (truncLength f T):=hf.min measurable_const

theorem truncLength_range {f:Ω→ℝ}(hf:∀x,0≤f x){T:ℝ}(hT:0≤T)(x:Ω):
    truncLength f T x∈Icc 0 T:=⟨le_min (hf x) hT,min_le_right _ _⟩

theorem truncLength_integrable (μ:Measure Ω)[IsProbabilityMeasure μ]{f:Ω→ℝ}(hf:Measurable f)
    (hn:∀x,0≤f x){T:ℝ}(hT:0≤T):Integrable (truncLength f T) μ:=
  Integrable.of_bound (truncLength_measurable hf T).aestronglyMeasurable T
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (truncLength_range hn hT x).1];exact (truncLength_range hn hT x).2))

theorem truncLength_tail_le (μ:Measure Ω)[IsFiniteMeasure μ](f:Ω→ℝ)(T t:ℝ):
    realUpperTail μ (truncLength f T) t≤realUpperTail μ f t:=
  measureReal_mono (fun x hx=>by exact (show t < truncLength f T x from hx).trans_le (min_le_left _ _))

/-- Exact first truncated moment with the logarithm from the paper,
using the true tail bound and elementary integration on [R,T]. -/
theorem truncated_first_moment (μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(hf:Measurable f)(hn:∀x,0≤f x){B R T:ℝ}
    (hB:0≤B)(hR:0 < R)(hT:R≤T)
    (htail:∀t>0,realUpperTail μ f t≤B*min 1 (R/t)):
    (∫x,truncLength f T x ∂μ)≤B*R*(1+Real.log (T/R)):=by
  rw [show (fun x=>truncLength f T x)=truncLength f T from rfl,
    bounded_layercake_interval μ _ (truncLength_measurable hf T) (hR.le.trans hT) (truncLength_range hn (hR.le.trans hT))]
  have h₀:=realUpperTail_intervalIntegrable μ (truncLength f T) 0 R
  have h₁:=realUpperTail_intervalIntegrable μ (truncLength f T) R T
  have hsplit:=intervalIntegral.integral_add_adjacent_intervals h₀ h₁
  rw [←hsplit]
  have h₂:(∫ t in (0:ℝ)..R,realUpperTail μ (truncLength f T) t)≤∫_ in (0:ℝ)..R,B:=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le h₀ intervalIntegrable_const
    intro t ht
    exact (truncLength_tail_le μ f T t).trans ((htail t ht.1).trans
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hB).trans_eq (by ring)))
  have hnot: (0:ℝ)∉uIcc R T:=by rw [uIcc_of_le hT];simp [hR.not_ge]
  have hi : IntervalIntegrable (fun t:ℝ=>B*R*t⁻¹) volume R T:=
    (intervalIntegral.intervalIntegrable_inv (f:=fun x:ℝ=>x) (fun x hx=>by intro h;subst x;exact hnot hx) continuous_id.continuousOn).const_mul _
  have h₃:(∫ t in R..T,realUpperTail μ (truncLength f T) t)≤∫ t in R..T,B*R*t⁻¹:=by
    apply intervalIntegral.integral_mono_on hT h₁ hi
    intro t ht
    have ht':0 < t:=hR.trans_le ht.1
    exact (truncLength_tail_le μ f T t).trans ((htail t ht').trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans_eq (by ring)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₂
  rw [intervalIntegral.integral_const_mul,integral_inv hnot] at h₃
  calc
    _≤R*B+B*R*Real.log (T/R):=add_le_add h₂ h₃
    _=_:=by ring

/-- Uniform second truncated moment O(BRT), obtained by the actual
layer cake of the square, integration of t^(-1/2), and no estimate by
the (too large) deterministic bound T². -/
theorem truncated_second_moment (μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(hf:Measurable f)(hn:∀x,0≤f x){B R T:ℝ}
    (hB:0≤B)(hR:0 < R)(hT:0 < T)
    (htail:∀t>0,realUpperTail μ f t≤B*min 1 (R/t)):
    (∫x,(truncLength f T x)^2 ∂μ)≤2*B*R*T:=by
  have hr (x:Ω):(truncLength f T x)^2∈Icc 0 (T^2):=
    ⟨sq_nonneg _,pow_le_pow_left₀ (truncLength_range hn hT.le x).1 (truncLength_range hn hT.le x).2 _⟩
  rw [bounded_layercake_interval μ _ ((truncLength_measurable hf T).pow_const 2) (sq_nonneg _) hr]
  have hi : IntervalIntegrable (fun t:ℝ=>B*R*t^(-1/2:ℝ)) volume 0 (T^2):=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1<(-1/2:ℝ))).const_mul _
  have H:(∫ t in (0:ℝ)..T^2,realUpperTail μ (fun x=>(truncLength f T x)^2) t)≤
      ∫ t in (0:ℝ)..T^2,B*R*t^(-1/2:ℝ):=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg _) (realUpperTail_intervalIntegrable μ _ _ _) hi
    intro t ht
    have hs:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht.1
    have hset:{x|t < (truncLength f T x)^2}⊆{x|Real.sqrt t < f x}:=by
      intro x hx
      have H:Real.sqrt t < truncLength f T x:=by
        apply (pow_lt_pow_iff_left₀ hs.le (truncLength_range hn hT.le x).1 (by norm_num : (2:ℕ)≠0)).mp
        rw [Real.sq_sqrt ht.1.le]
        exact hx
      exact H.trans_le (min_le_left _ _)
    calc
      _≤realUpperTail μ f (Real.sqrt t):=measureReal_mono hset
      _≤B*min 1 (R/Real.sqrt t):=htail _ hs
      _≤B*(R/Real.sqrt t):=mul_le_mul_of_nonneg_left (min_le_right _ _) hB
      _=_:=by rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg ht.1.le];ring
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num : -1<(-1/2:ℝ)))] at H
  have he:(-1/2:ℝ)+1=1/2:=by norm_num
  rw [he,Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),sub_zero,←Real.sqrt_eq_rpow,Real.sqrt_sq hT.le] at H
  exact H.trans_eq (by ring)

end R587
