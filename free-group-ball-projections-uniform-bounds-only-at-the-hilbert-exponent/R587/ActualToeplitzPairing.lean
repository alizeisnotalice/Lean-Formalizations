module
public import R587.ActualToeplitzScalarPair
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators Topology

/-- The actual normalized sum of coefficient contributions, allowing
arbitrary countable orthogonal labels with their true squared weights. -/
def toeplitzScalarWeightedPair {ι:Type*}(k:ℕ)(r a:ι→ℤ)(w:ι→ℝ)(I J:Set ℝ):ℝ:=
  ∑' i,w i*(toeplitzScalarEntryPair k (r i) (a i) I J).im

theorem toeplitzScalarWeightedPair_integral {ι:Type*}[Countable ι]{k:ℕ}(hk:0<k)
    (r a:ι→ℤ)(w:ι→ℝ)(hw:∀i,0≤w i)(hws:Summable w)
    {h:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (I J:Set ℝ)(hI:MeasurableSet I)(hJ:MeasurableSet J)
    (hIf:volume I<⊤)(hJf:volume J<⊤)(hsep:∀s∈I,∀t∈J,h≤t-s∧t-s≤5*h):
    toeplitzScalarWeightedPair k r a w I J=toeplitzPairingIntegral k r a w I J:=by
  let μ:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod volume
  let R:=I×ˢJ
  let ν:=μ.restrict R
  have hR:MeasurableSet R:=hI.prod hJ
  have hRf:μ R<⊤:=by change (volume.prod volume) (I×ˢJ)<⊤;rw [Measure.prod_prod];exact ENNReal.mul_lt_top hIf hJf
  haveI:IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hRf⟩
  let F:ι→ℝ×ℝ→ℂ:=fun i z=>toeplitzKernel k (r i) (a i) (toeplitzPhase (z.2-z.1))
  let G:ι→ℝ×ℝ→ℝ:=fun i z=>w i*(F i z).im
  have hF:∀i,Integrable (F i) ν:=by
    intro i
    apply Integrable.of_bound ((toeplitzKernel_continuous k (r i) (a i)).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable (3/h)
    rw [ae_restrict_iff' hR]
    exact Eventually.of_forall (fun z hz=>toeplitzKernel_norm_bound hk (r i) (a i) hh hmax
      (hsep z.1 hz.1 z.2 hz.2).1 (hsep z.1 hz.1 z.2 hz.2).2 hkh)
  have hG:∀i,Integrable (G i) ν:=fun i=>(hF i).im.const_mul _
  have hbound:∀i,∀ᵐ z ∂ν,‖G i z‖≤w i*(3/h):=by
    intro i
    rw [ae_restrict_iff' hR]
    refine Eventually.of_forall (fun z hz=>?_)
    dsimp [G]
    rw [abs_mul,abs_of_nonneg (hw i)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact (Complex.abs_im_le_norm _).trans (toeplitzKernel_norm_bound hk (r i) (a i) hh hmax
      (hsep z.1 hz.1 z.2 hz.2).1 (hsep z.1 hz.1 z.2 hz.2).2 hkh)
  have hsum:Summable (fun i=>∫ z,‖G i z‖ ∂ν):=by
    apply Summable.of_nonneg_of_le (fun i=>integral_nonneg (fun _=>norm_nonneg _)) _
      ((hws.mul_right (3/h)).mul_left (ν.real univ))
    intro i
    have hInt:=integral_mono_ae (hG i).norm (integrable_const (w i*(3/h))) (hbound i)
    rwa [integral_const,smul_eq_mul] at hInt
  have hEq:∀i,w i*(toeplitzScalarEntryPair k (r i) (a i) I J).im=
      (∫ z,G i z ∂ν)/(2*Real.pi)^2:=by
    intro i
    rw [toeplitzScalarEntryPair_integral hk _ _ I J hI hJ hIf hJf]
    change w i*((∫ z,F i z ∂ν)/((2*Real.pi:ℝ)^2)).im=_
    rw [←Complex.ofReal_pow,Complex.div_ofReal_im]
    have him:=integral_im (hF i)
    change (∫ z,(F i z).im ∂ν)=(∫ z,F i z ∂ν).im at him
    rw [←him]
    unfold G
    rw [integral_const_mul]
    ring
  unfold toeplitzScalarWeightedPair toeplitzPairingIntegral
  simp_rw [hEq]
  rw [tsum_div_const,integral_tsum_of_summable_integral_norm hG hsum]
  rfl

/-- The actual coefficient-level Lemma 5.1 pairing inequality (5.2),
including arbitrary countable refined labels. -/
theorem actual_toeplitz_coefficient_pairing {ι:Type*}[Countable ι]{k M:ℕ}(hk:0<k)(hM:0<M)
    (r a:ι→ℤ)(w:ι→ℝ)(hw:∀i,0≤w i)(hws:Summable w)(hsum:∑' i,w i=1)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη':η≤1/1000)(hκ₀:0<κ)(hκ:κ<1/2)
    (hbad:∑' i,(toeplitzBadSet k h η r a).indicator w i≤η):
    (κ/(25*(2*Real.pi)^2))*h≤toeplitzScalarWeightedPair k r a w (paperTimeI h) (paperTimeJ M h κ):=by
  have hsub:=paperTimeJ_subset hM hh hκ.le
  have hIf:volume (paperTimeI h)<⊤:=by unfold paperTimeI; rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
  have hJf:volume (paperTimeJ M h κ)<⊤:=(measure_mono hsub).trans_lt (by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)
  have hsep:∀s∈paperTimeI h,∀t∈paperTimeJ M h κ,h≤t-s ∧ t-s≤5*h:=by
    intro s hs t ht
    obtain ⟨ht₁,ht₂⟩:=hsub ht
    obtain ⟨hs₁,hs₂⟩:=hs
    constructor <;> linarith
  rw [toeplitzScalarWeightedPair_integral hk r a w hw hws hh hmax hkh (paperTimeI h) (paperTimeJ M h κ) measurableSet_Icc
    (paperTimeJ_measurable ..) hIf hJf hsep]
  exact toeplitz_literal_time_pairing hk hM r a w hw hws hsum hh hmax hkh hη hη' hκ₀ hκ hbad

end R587
