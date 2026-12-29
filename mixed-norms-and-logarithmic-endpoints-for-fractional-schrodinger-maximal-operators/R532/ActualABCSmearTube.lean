module
public import R532.ActualABCSmearProduct
public import R532.ActualOSWThinCrosswalk

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000

theorem abcProductSmear_strip_true {ι κ:Type*}{d s A:ℝ}(hd:0<d)
    (hs : 0 ≤ s)(hs1 : s ≤ 1)(hA : 0 ≤ A)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (hf:abcSlopeNC d s A S f)(a b r:ℝ)(hr:0<r):
    abcProductSmear d S T f g (abcStrip true a b r)≤ENNReal.ofReal (4*A*r^s):=by
  let μ:=abcSmear d S f
  let ν:=abcSmear d T g
  letI : IsProbabilityMeasure μ :=abcSmear_probability hd S hS f
  letI : IsProbabilityMeasure ν :=abcSmear_probability hd T hT g
  unfold abcProductSmear
  rw [Measure.map_apply abcComplex_measurable (abcStrip_measurable _ _ _ _)]
  change μ.prod ν _≤_
  rw [Measure.prod_apply_symm ((abcStrip_measurable _ _ _ _).preimage abcComplex_measurable)]
  have hSect(y:ℝ):(fun x:ℝ=>(x,y)) ⁻¹' (abcComplex ⁻¹' abcStrip true a b r)=Icc (a*y+b-r) (a*y+b+r):=by
    ext x
    change |x-a*y-b|≤r ↔ a*y+b-r≤x ∧ x≤a*y+b+r
    rw [abs_le]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simp_rw [hSect]
  have hBound:=lintegral_mono (μ:=ν) (fun y=>abcSmear_frostman hd hs hs1 hA S hS f hf (a*y+b) r hr)
  refine hBound.trans_eq ?_
  simp only [lintegral_const,measure_univ,mul_one]

theorem abcStrip_eq_osw (v:Bool)(a b r:ℝ):abcStrip v a b r=oswStrip v a b r:=by
  cases v <;> rfl

/-- True all-scale tube bound for the actual rectangular product. The
smaller exponent applies to either of the two chart integrations. -/
theorem abcProductSmear_tube {ι κ:Type*}{d s t A B:ℝ}(hd:0<d)
    (hs : 0 ≤ s)(hs1:s≤1)(ht : 0 ≤ t)(ht1:t≤1)(hA:1≤A)(hB:1≤B)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (hf:abcSlopeNC d s A S f)(hg:abcSlopeNC d t B T g)
    (x:ℂ)(hx:x∈oswBox)(p u:ℂ)(hu:u≠0)(r:ℝ)(hr:0<r)(hxT:x∈oswPhysicalTube p u r):
    abcProductSmear d S T f g (oswPhysicalTube p u r)≤ENNReal.ofReal (8*A*B*r^(min s t)):=by
  let μ:=abcProductSmear d S T f g
  letI := abcProductSmear_probability hd S T hS hT f g
  by_cases hr1:r≤1
  · obtain ⟨v,a,b,ha,hb,hSub⟩:=oswPhysicalTube_chart_cover p u hu hr.le hr1 x hxT hx
    refine (measure_mono hSub).trans ?_
    rw [←abcStrip_eq_osw]
    have hS2 : (2:ℝ)^s≤2:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) hs1
    have hT2 : (2:ℝ)^t≤2:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) ht1
    cases v
    · apply (abcProductSmear_strip_false hd ht ht1 (zero_le_one.trans hB) S T hS hT f g hg a b _ (by positivity)).trans
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le]
      have hPower:r^t≤r^(min s t):=Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_right _ _)
      have hM:=mul_le_mul hT2 hPower (Real.rpow_nonneg hr.le t) (by norm_num : 0≤(2:ℝ))
      have hL:=mul_le_mul_of_nonneg_left hM (show 0≤4*B by positivity)
      have hAB:=mul_le_mul_of_nonneg_right hA (show 0≤8*B*r^(min s t) by positivity)
      nlinarith only [hL,hAB]
    · apply (abcProductSmear_strip_true hd hs hs1 (zero_le_one.trans hA) S T hS hT f g hf a b _ (by positivity)).trans
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le]
      have hPower:r^s≤r^(min s t):=Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)
      have hM:=mul_le_mul hS2 hPower (Real.rpow_nonneg hr.le s) (by norm_num : 0≤(2:ℝ))
      have hL:=mul_le_mul_of_nonneg_left hM (show 0≤4*A by positivity)
      have hAB:=mul_le_mul_of_nonneg_right hB (show 0≤8*A*r^(min s t) by positivity)
      nlinarith only [hL,hAB]
  · have hP:1≤r^(min s t):=Real.one_le_rpow (le_of_not_ge hr1) (le_min hs ht)
    have hAB:1≤8*A*B:=by
      have H:=one_le_mul_of_one_le_of_one_le hA hB
      linarith only [H,show 8*A*B=8*(A*B) by ring]
    have hu:1≤8*A*B*r^(min s t):=one_le_mul_of_one_le_of_one_le hAB hP
    exact (measure_mono (Set.subset_univ _)).trans (by
      rw [measure_univ,←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hu)

/-- Full initial relation inherits the product tube bound, before
any genuine bootstrap or exceptional-set pruning. -/
theorem abcProductSmear_initialThin {ι κ:Type*}{d s t A B:ℝ}(hd:0<d)
    (hs : 0 ≤ s)(hs1:s≤1)(ht : 0 ≤ t)(ht1:t≤1)(hA:1≤A)(hB:1≤B)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (hf:abcSlopeNC d s A S f)(hg:abcSlopeNC d t B T g)(G : Set (ℂ × ℂ)):
    oswPhysicalThin (abcProductSmear d S T f g) G (8*A*B) (min s t):=by
  intro x hx p u hu r hr hxT
  exact (measure_mono (show oswSection G (oswPhysicalTube p u r) x⊆oswPhysicalTube p u r from fun y hy=>hy.2)).trans
    (abcProductSmear_tube hd hs hs1 ht ht1 hA hB S T hS hT f g hf hg x hx p u hu r hr hxT)

end
end R532.OS29
