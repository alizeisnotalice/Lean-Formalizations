module
public import R532.ActualTimeLorentzFamily
public import R532.ActualAnnularForwardSchur
public import R532.ActualAnnularLpCross
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- A true Borel bounded kernel with finite spatial and frequency
support. These are purely support and size conditions, not any
oscillatory estimate or adjoint premise. -/
structure ActualCrossingFiniteKernel where
  E:Set ℝ
  F:Set ℝ
  hE:MeasurableSet E
  hF:MeasurableSet F
  hEV:volume E≠⊤
  hFV:volume F≠⊤
  k:ℝ→ℝ→ℂ
  hk:Measurable (uncurry k)
  B:ℝ
  hB:0≤B
  bounded:∀x ξ,‖k x ξ‖≤B
  offE:∀x∉E,∀ξ,k x ξ=0
  offF:∀ξ∉F,∀x,k x ξ=0

namespace ActualCrossingFiniteKernel

theorem memLp_supported (S:Set ℝ)(hS:MeasurableSet S)(hV:volume S≠⊤)
    (g:ℝ→ℂ)(hg:Measurable g){B:ℝ}(hB:0≤B)(hBound:∀x,‖g x‖≤B)(hOff:∀x∉S,g x=0):MemLp g 2 volume:=by
  let μ:=volume.restrict S
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  have hR:MemLp g 2 μ:=(memLp_const (B:ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg hB] using hBound x)
  have hEq:S.indicator g=g:=by
    funext x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hOff x hx]
  rw [←hEq,memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact hR

theorem normLp_supported (S:Set ℝ)(hS:MeasurableSet S)(hV:volume S≠⊤)
    (g:ℝ→ℂ)(hg:Measurable g){B:ℝ}(hB:0≤B)(hBound:∀x,‖g x‖≤B)(hOff:∀x∉S,g x=0):
    ‖(memLp_supported S hS hV g hg hB hBound hOff).toLp g‖≤B*Real.sqrt (volume.real S):=by
  let h:=memLp_supported S hS hV g hg hB hBound hOff
  rw [←Real.sqrt_sq (norm_nonneg (h.toLp g)),annularLp_norm_square]
  have hEq:∫x:ℝ,‖g x‖^2=∫x in S,‖g x‖^2:=by
    rw [←integral_indicator hS]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by by_cases hx:x∈S <;> simp [hx,hOff]
  rw [hEq]
  haveI:IsFiniteMeasure (volume.restrict S):=⟨by simpa using hV.lt_top⟩
  have h2:(∫x in S,‖g x‖^2)≤ B^2*volume.real S:=by
    have H:=integral_mono_ae (h.norm.integrable_sq.integrableOn : IntegrableOn (fun x=>‖g x‖^2) S volume)
      (integrable_const (B^2)) (ae_of_all _ fun x=>pow_le_pow_left₀ (norm_nonneg _) (hBound x) 2)
    rwa [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,univ_inter,mul_comm] at H
  exact (Real.sqrt_le_sqrt h2).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB])

def row (D:ActualCrossingFiniteKernel)(x:ℝ):ActualL2:=
  (memLp_supported D.F D.hF D.hFV (fun ξ=>conj (D.k x ξ))
    (Complex.continuous_conj.measurable.comp (D.hk.comp (measurable_const.prodMk measurable_id)))
    D.hB (fun ξ=>by rw [Complex.norm_conj];exact D.bounded x ξ)
    (fun ξ hξ=>by rw [D.offF ξ hξ x,map_zero])).toLp (fun ξ=>conj (D.k x ξ))

theorem row_ae (D:ActualCrossingFiniteKernel)(x:ℝ):
    (D.row x:ℝ→ℂ)=ᵐ[volume] fun ξ=>conj (D.k x ξ):=MemLp.coeFn_toLp _

theorem row_norm (D:ActualCrossingFiniteKernel)(x:ℝ):‖D.row x‖≤D.B*Real.sqrt (volume.real D.F):=
  normLp_supported D.F D.hF D.hFV (fun ξ=>conj (D.k x ξ))
    (Complex.continuous_conj.measurable.comp (D.hk.comp (measurable_const.prodMk measurable_id)))
    D.hB (fun ξ=>by rw [Complex.norm_conj];exact D.bounded x ξ)
    (fun ξ hξ=>by rw [D.offF ξ hξ x,map_zero])

def forward (D:ActualCrossingFiniteKernel)(f:ActualL2)(x:ℝ):ℂ:=⟪D.row x,f⟫_ℂ

theorem forward_integral (D:ActualCrossingFiniteKernel)(f:ActualL2)(x:ℝ):
    D.forward f x=∫ξ:ℝ,D.k x ξ*f ξ:=by
  unfold forward
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.row_ae x] with ξ hξ
  simp [hξ,mul_comm]

theorem forward_measurable (D:ActualCrossingFiniteKernel)(f:ActualL2):Measurable (D.forward f):=by
  rw [show D.forward f=(fun x=>∫ξ:ℝ,D.k x ξ*f ξ) from funext (D.forward_integral f)]
  exact (D.hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem forward_bound (D:ActualCrossingFiniteKernel)(f:ActualL2)(x:ℝ):
    ‖D.forward f x‖≤(D.B*Real.sqrt (volume.real D.F))*‖f‖:=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.row_norm x) (norm_nonneg _))

theorem forward_off (D:ActualCrossingFiniteKernel)(f:ActualL2){x:ℝ}(hx:x∉D.E):D.forward f x=0:=by
  rw [D.forward_integral]
  simp [D.offE x hx]

theorem forward_memLp (D:ActualCrossingFiniteKernel)(f:ActualL2):MemLp (D.forward f) 2 volume:=
  memLp_supported D.E D.hE D.hEV _ (D.forward_measurable f) (mul_nonneg (mul_nonneg D.hB (Real.sqrt_nonneg _)) (norm_nonneg _)) (D.forward_bound f)
    (fun x hx=>D.forward_off f hx)

def frequencyLinear (D:ActualCrossingFiniteKernel):ActualL2→ₗ[ℂ]ActualL2 where
  toFun f:=(D.forward_memLp f).toLp (D.forward f)
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [(D.forward_memLp (f+g)).coeFn_toLp,(D.forward_memLp f).coeFn_toLp,
      (D.forward_memLp g).coeFn_toLp,Lp.coeFn_add ((D.forward_memLp f).toLp (D.forward f)) ((D.forward_memLp g).toLp (D.forward g))] with x h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3]
    exact inner_add_right _ _ _
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [(D.forward_memLp (c•f)).coeFn_toLp,(D.forward_memLp f).coeFn_toLp,
      Lp.coeFn_smul c ((D.forward_memLp f).toLp (D.forward f))] with x h1 h2 h3
    rw [RingHom.id_apply,h1,h3,Pi.smul_apply,h2,smul_eq_mul]
    exact inner_smul_right _ _ _

theorem frequencyLinear_bound (D:ActualCrossingFiniteKernel)(f:ActualL2):
    ‖D.frequencyLinear f‖≤(D.B*Real.sqrt (volume.real D.F)*Real.sqrt (volume.real D.E))*‖f‖:=by
  have H:=normLp_supported D.E D.hE D.hEV (D.forward f) (D.forward_measurable f)
    (B:=(D.B*Real.sqrt (volume.real D.F))*‖f‖) (mul_nonneg (mul_nonneg D.hB (Real.sqrt_nonneg _)) (norm_nonneg _)) (D.forward_bound f)
      (fun x hx=>D.forward_off f hx)
  exact H.trans_eq (by ring)

def frequencyOperator (D:ActualCrossingFiniteKernel):ActualL2Operator:=
  D.frequencyLinear.mkContinuous _ D.frequencyLinear_bound

def physicalOperator (D:ActualCrossingFiniteKernel):ActualL2Operator:=
  D.frequencyOperator.comp (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem frequencyOperator_ae (D:ActualCrossingFiniteKernel)(f:ActualL2):
    (D.frequencyOperator f:ℝ→ℂ)=ᵐ[volume] D.forward f:=(D.forward_memLp f).coeFn_toLp

theorem physicalOperator_ae (D:ActualCrossingFiniteKernel)(f:ActualL2):
    (D.physicalOperator f:ℝ→ℂ)=ᵐ[volume] D.forward (𝓕 f):=D.frequencyOperator_ae _

end ActualCrossingFiniteKernel
end
end R532
