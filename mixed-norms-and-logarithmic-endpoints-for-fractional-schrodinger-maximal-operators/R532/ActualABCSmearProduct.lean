module
public import R532.ActualABCSmearFrost
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000

def abcComplex (p:ℝ×ℝ):ℂ:=⟨p.1,p.2⟩

theorem abcComplex_measurable:Measurable abcComplex:=by
  have hc:Continuous abcComplex:=by
    have he : abcComplex = (fun p:ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) := by funext p; apply Complex.ext <;> simp [abcComplex]
    rw [he]
    fun_prop
  exact hc.measurable

def abcProductSmear {ι κ:Type*}(d:ℝ)(S:Finset ι)(T:Finset κ)(f:ι→ℝ)(g:κ→ℝ):Measure ℂ :=
  Measure.map abcComplex ((abcSmear d S f).prod (abcSmear d T g))

theorem abcProductSmear_probability {ι κ:Type*}{d:ℝ}(hd:0<d)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ):
    IsProbabilityMeasure (abcProductSmear d S T f g):=by
  letI := abcSmear_probability hd S hS f
  letI := abcSmear_probability hd T hT g
  unfold abcProductSmear
  exact (Measure.isProbabilityMeasure_map_iff abcComplex_measurable.aemeasurable).2 inferInstance

/-- All-r>0 Euclidean Frostman estimate for the actual normalized
rectangular mixture. -/
theorem abcProductSmear_frostman {ι κ:Type*}{d s t A B:ℝ}(hd:0<d)
    (hs : 0 ≤ s)(hs1 : s ≤ 1)(ht : 0 ≤ t)(ht1 : t ≤ 1)(hA : 0 ≤ A)(hB : 0 ≤ B)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (hf:abcSlopeNC d s A S f)(hg:abcSlopeNC d t B T g)(z:ℂ)(r:ℝ)(hr:0<r):
    abcProductSmear d S T f g (ball z r)≤ENNReal.ofReal (16*A*B*r^(s+t)):=by
  letI := abcSmear_probability hd S hS f
  letI := abcSmear_probability hd T hT g
  let U:=Icc (z.re-r) (z.re+r)
  let V:=Icc (z.im-r) (z.im+r)
  have hSub:abcComplex ⁻¹' (ball z r)⊆U×ˢV:=by
    intro p hp
    have h:‖abcComplex p-z‖<r:=by
      change abcComplex p∈ball z r at hp
      simpa only [Metric.mem_ball,dist_eq_norm] using hp
    have hx:=Complex.abs_re_le_norm (abcComplex p-z)
    have hy:=Complex.abs_im_le_norm (abcComplex p-z)
    change |p.1-z.re|≤‖abcComplex p-z‖ at hx
    change |p.2-z.im|≤‖abcComplex p-z‖ at hy
    obtain ⟨h1,h2⟩:=abs_le.mp (hx.trans h.le)
    obtain ⟨h3,h4⟩:=abs_le.mp (hy.trans h.le)
    change (z.re-r≤p.1 ∧ p.1≤z.re+r) ∧ (z.im-r≤p.2 ∧ p.2≤z.im+r)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  unfold abcProductSmear
  rw [Measure.map_apply abcComplex_measurable Metric.isOpen_ball.measurableSet]
  refine (measure_mono hSub).trans ?_
  rw [Measure.prod_prod]
  have h1:=abcSmear_frostman hd hs hs1 hA S hS f hf z.re r hr
  have h2:=abcSmear_frostman hd ht ht1 hB T hT g hg z.im r hr
  refine (mul_le_mul' h1 h2).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity),Real.rpow_add hr]
  congr 1
  ring

/-- Actual axis chart strip. Either coordinate may act as the free
variable; the integrated conditional interval has width 2r. -/
def abcStrip (v:Bool)(a b r:ℝ):Set ℂ:=
  if v then {z| |z.re-a*z.im-b|≤r} else {z| |z.im-a*z.re-b|≤r}

theorem abcStrip_measurable (v:Bool)(a b r:ℝ):MeasurableSet (abcStrip v a b r):=by
  cases v <;> unfold abcStrip <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals apply measurableSet_le _ measurable_const;fun_prop

theorem abcProductSmear_strip_false {ι κ:Type*}{d t B:ℝ}(hd:0<d)
    (ht:0≤t)(ht1:t≤1)(hB:0≤B)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (hg:abcSlopeNC d t B T g)(a b r:ℝ)(hr:0<r):
    abcProductSmear d S T f g (abcStrip false a b r)≤ENNReal.ofReal (4*B*r^t):=by
  let μ:=abcSmear d S f
  let ν:=abcSmear d T g
  letI : IsProbabilityMeasure μ :=abcSmear_probability hd S hS f
  letI : IsProbabilityMeasure ν :=abcSmear_probability hd T hT g
  unfold abcProductSmear
  rw [Measure.map_apply abcComplex_measurable (abcStrip_measurable _ _ _ _)]
  change μ.prod ν _≤_
  rw [Measure.prod_apply ((abcStrip_measurable _ _ _ _).preimage abcComplex_measurable)]
  have hSect(x:ℝ):(Prod.mk x) ⁻¹' (abcComplex ⁻¹' abcStrip false a b r)=Icc (a*x+b-r) (a*x+b+r):=by
    ext y
    change |y-a*x-b|≤r ↔ a*x+b-r≤y ∧ y≤a*x+b+r
    rw [abs_le]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simp_rw [hSect]
  have hBound:=lintegral_mono (μ:=μ) (fun x=>abcSmear_frostman hd ht ht1 hB T hT g hg (a*x+b) r hr)
  refine hBound.trans_eq ?_
  simp only [lintegral_const,measure_univ,mul_one]

end
end R532.OS29
