module
public import R587.ActualToeplitzWeighted
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

theorem toeplitzWeighted_measurable {ι:Type*}[Countable ι](k:ℕ)(r a:ι→ℤ)(w:ι→ℝ):
    Measurable (toeplitzWeightedIm k r a w):=by
  unfold toeplitzWeightedIm
  apply Measurable.tsum
  intro i
  exact measurable_const.mul (Complex.continuous_im.comp (toeplitzKernel_continuous k (r i) (a i))).measurable

theorem toeplitzWeighted_norm {ι:Type*}{k:ℕ}(hk:0<k)(r a:ι→ℤ)(w:ι→ℝ)
    (hw:∀i,0≤w i)(hws:Summable w)(hsum:∑' i,w i=1)
    {h u:ℝ}(hh:0<h)(hmax:h≤1/100)(hu:h≤u)(hu':u≤5*h)(hkh:1600≤(k:ℝ)*h):
    ‖toeplitzWeightedIm k r a w u‖≤3/h:=by
  have hbound:∀i,‖w i*(toeplitzKernel k (r i) (a i) (toeplitzPhase u)).im‖≤w i*(3/h):=by
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      (toeplitzKernel_norm_bound hk (r i) (a i) hh hmax hu hu' hkh)) (hw i)
  have hN:=Summable.of_nonneg_of_le (fun i=>norm_nonneg _) hbound (hws.mul_right (3/h))
  unfold toeplitzWeightedIm
  calc
    _≤_:=norm_tsum_le_tsum_norm hN
    _≤_:=hN.tsum_le_tsum hbound (hws.mul_right (3/h))
    _=_:=by rw [tsum_mul_right,hsum,one_mul]

/-- The actual normalized double integral of the imaginary pairing
kernel, with Haar measure dt/(2*pi) on both variables. -/
def toeplitzPairingIntegral {ι:Type*}(k:ℕ)(r a:ι→ℤ)(w:ι→ℝ)(I J:Set ℝ):ℝ:=
    (∫ z in I×ˢJ,toeplitzWeightedIm k r a w (z.2-z.1) ∂(volume.prod volume))/(2*Real.pi)^2

theorem toeplitzPairingIntegral_lower {ι:Type*}[Countable ι]{k:ℕ}(hk:0<k)
    (r a:ι→ℤ)(w:ι→ℝ)(hw:∀i,0≤w i)(hws:Summable w)(hsum:∑' i,w i=1)
    {h η:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη':η≤1/1000)(hbad:∑' i,(toeplitzBadSet k h η r a).indicator w i≤η)
    (I J:Set ℝ)(hI:MeasurableSet I)(hJ:MeasurableSet J)
    (hIf:volume I<⊤)(hJf:volume J<⊤)(hsep:∀s∈I,∀t∈J,h≤t-s∧t-s≤5*h):
    ((volume.real I)*(volume.real J))/(50*h*(2*Real.pi)^2)≤toeplitzPairingIntegral k r a w I J:=by
  let μ:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod volume
  let R:=I×ˢJ
  have hR:MeasurableSet R:=hI.prod hJ
  have hRf:μ R<⊤:=by
    change (volume.prod volume) (I×ˢJ)<⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hIf hJf
  haveI:IsFiniteMeasure (μ.restrict R):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hRf⟩
  let F:ℝ×ℝ→ℝ:=fun z=>toeplitzWeightedIm k r a w (z.2-z.1)
  have hf:Measurable F:=(toeplitzWeighted_measurable k r a w).comp (measurable_snd.sub measurable_fst)
  have hF:Integrable F (μ.restrict R):=by
    apply Integrable.of_bound hf.aestronglyMeasurable (3/h)
    rw [ae_restrict_iff' hR]
    exact Eventually.of_forall (fun z hz=>toeplitzWeighted_norm hk r a w hw hws hsum hh hmax
      (hsep z.1 hz.1 z.2 hz.2).1 (hsep z.1 hz.1 z.2 hz.2).2 hkh)
  have hAE:∀ᵐ z ∂μ.restrict R,1/(50*h)≤F z:=by
    rw [ae_restrict_iff' hR]
    exact Eventually.of_forall (fun z hz=>toeplitzWeighted_good hk r a w hw hws hsum hh hmax
      (hsep z.1 hz.1 z.2 hz.2).1 (hsep z.1 hz.1 z.2 hz.2).2 hkh hη hη' hbad)
  have hInt:=integral_mono_ae (integrable_const (1/(50*h):ℝ)) hF hAE
  rw [integral_const] at hInt
  change ((μ.restrict R) univ).toReal*(1/(50*h))≤_ at hInt
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hInt
  have hProd:μ.real R=(volume.real I)*(volume.real J):=by
    change ((volume.prod volume) (I×ˢJ)).toReal=(volume I).toReal*(volume J).toReal
    rw [Measure.prod_prod,ENNReal.toReal_mul]
  change μ.real R*(1/(50*h))≤∫ z in R,F z ∂μ at hInt
  rw [hProd] at hInt
  unfold toeplitzPairingIntegral
  calc
    _=((volume.real I)*(volume.real J)*(1/(50*h)))/(2*Real.pi)^2:=by ring
    _≤_:=div_le_div_of_nonneg_right hInt (by positivity)

end R587
