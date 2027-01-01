module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzPointwise
@[expose] public section
noncomputable section
namespace R587
open Set Filter Complex MeasureTheory
open scoped BigOperators Topology

theorem toeplitzPhase_continuous:Continuous toeplitzPhase:=by
  unfold toeplitzPhase
  fun_prop

theorem toeplitzKernel_continuous (k:ℕ)(r a:ℤ):
    Continuous (fun u:ℝ=>toeplitzKernel k r a (toeplitzPhase u)):=by
  obtain ⟨l,v,h⟩:=toeplitzTrunc_finite k r a
  have hEq:∀u:ℝ,toeplitzKernel k r a (toeplitzPhase u)=
      ∑ b ∈ Finset.Icc l v,(toeplitzTrunc k r a b:ℂ)*toeplitzPhase ((b:ℝ)*u):=by
    intro u
    unfold toeplitzKernel toeplitzSeries
    rw [tsum_eq_sum (s:=Finset.Icc l v)]
    · simp_rw [toeplitzPhase_pow]
    · intro b hb
      rw [h b (by simpa only [Finset.mem_Icc,not_and_or,not_le] using hb),Complex.ofReal_zero,zero_mul]
  simp_rw [hEq]
  apply continuous_finsetSum _ (fun b hb=>?_)
  exact continuous_const.mul (toeplitzPhase_continuous.comp (continuous_const.mul continuous_id))

/-- The exact real imaginary kernel average over arbitrary summable
orthogonal coefficient masses. -/
def toeplitzWeightedIm {ι:Type*}(k:ℕ)(r a:ι→ℤ)(w:ι→ℝ)(u:ℝ):ℝ:=
  ∑' i,w i*(toeplitzKernel k (r i) (a i) (toeplitzPhase u)).im

-- R587.toeplitzBadSet is defined in the literal public mathematical vocabulary.

theorem toeplitzWeighted_summable {ι:Type*}{k:ℕ}(hk:0<k)(r a:ι→ℤ)(w:ι→ℝ)
    (hw:∀i,0≤w i)(hws:Summable w){h u:ℝ}
    (hh:0<h)(hmax:h≤1/100)(hu:h≤u)(hu':u≤5*h)(hkh:1600≤(k:ℝ)*h):
    Summable (fun i=>w i*(toeplitzKernel k (r i) (a i) (toeplitzPhase u)).im):=by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i=>norm_nonneg _) _ (hws.mul_right (3/h))
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (toeplitzKernel_norm_bound hk (r i) (a i) hh hmax hu hu' hkh)) (hw i)

theorem toeplitzWeighted_good {ι:Type*}{k:ℕ}(hk:0<k)(r a:ι→ℤ)(w:ι→ℝ)
    (hw:∀i,0≤w i)(hws:Summable w)(hsum:∑' i,w i=1)
    {h u η:ℝ}(hh:0<h)(hmax:h≤1/100)(hu:h≤u)(hu':u≤5*h)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη':η≤1/1000)(hbad:∑' i,(toeplitzBadSet k h η r a).indicator w i≤η):
    1/(50*h)≤toeplitzWeightedIm k r a w u:=by
  classical
  let B:=toeplitzBadSet k h η r a
  have hBs:Summable (B.indicator w):=hws.indicator _
  have hs₁:=hws.mul_right (1/(40*h))
  have hs₂:=hBs.mul_right (4/h)
  have hsK:=toeplitzWeighted_summable hk r a w hw hws hh hmax hu hu' hkh
  have hpoint:∀i,w i*(1/(40*h))-B.indicator w i*(4/h)≤
        w i*(toeplitzKernel k (r i) (a i) (toeplitzPhase u)).im:=by
    intro i
    by_cases hi:i∈B
    · rw [indicator_of_mem hi,←mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have H:-(3/h)≤(toeplitzKernel k (r i) (a i) (toeplitzPhase u)).im:=
        (neg_le_neg ((Complex.abs_im_le_norm _).trans
          (toeplitzKernel_norm_bound hk (r i) (a i) hh hmax hu hu' hkh))).trans (neg_abs_le _)
      refine le_trans ?_ H
      field_simp [hh.ne']
      norm_num
    · rw [indicator_of_notMem hi,zero_mul,sub_zero]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      change ¬((k:ℝ)/4 < |(r i:ℝ)| ∨ η < h * |(a i:ℝ)|) at hi
      push_neg at hi
      exact toeplitzKernel_good_im hk (r i) (a i) hh hmax hu hu' hkh hη hη' hi.1 hi.2
  have hsum' :=(hs₁.sub hs₂).tsum_le_tsum hpoint hsK
  unfold toeplitzWeightedIm
  rw [hs₁.tsum_sub hs₂,tsum_mul_right,tsum_mul_right,hsum,one_mul] at hsum'
  have hnum:1/(50*h)≤1/(40*h)-η*(4/h):=by
    field_simp [hh.ne']
    linarith
  exact hnum.trans (le_trans (by
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right hbad (by positivity)) hsum')

end R587
