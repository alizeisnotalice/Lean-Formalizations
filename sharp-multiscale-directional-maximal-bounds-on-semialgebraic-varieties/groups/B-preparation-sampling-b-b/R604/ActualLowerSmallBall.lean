module
public import R604.ActualLowerGridBoxes
public import R604.ActualHilbertBad

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem gridSmallBall_hit {k m:ℕ} (hm:0<m) {δ:ℝ} (hδ:0<δ)
    (q:Fin k→Fin m) {x:Ambient (k+1)} (hx:x∈gridOutputBox q δ)
    {t:ℝ} (ht:t∈Ioo (x 0-δ) (x 0+δ)):
    x-t • gridDirection q∈cubeSet (k+1) (3*δ) := by
  have hT:|x 0-t|<δ:=abs_lt.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  intro i
  induction i using Fin.cases with
  | zero=>
    change |x 0-t*1|<3*δ
    rw [mul_one]
    linarith
  | succ i=>
    change |x i.succ-t*gridSlope q i|<3*δ
    have hV:=hx.2.2 i
    have hG:0≤gridSlope q i:=gridSlope_nonneg q i
    have hG':gridSlope q i≤1:=(gridSlope_lt_one hm q i).le
    have H:=abs_add_le (x i.succ-x 0*gridSlope q i) ((x 0-t)*gridSlope q i)
    rw [show x i.succ-x 0*gridSlope q i+(x 0-t)*gridSlope q i=x i.succ-t*gridSlope q i by ring,
      abs_mul,abs_of_nonneg hG] at H
    have hB:|x 0-t| *gridSlope q i≤|x 0-t|:=mul_le_of_le_one_right (abs_nonneg _) hG'
    linarith

theorem gridSmallBall_pos_lower {k m:ℕ} (hm:0<m) {δ:ℝ} (hδ:0<δ) (hsmall:δ≤1/10)
    (q:Fin k→Fin m) {x:Ambient (k+1)} (hx:x∈gridOutputBox q δ):
    δ/3≤lineAverage (gridDirection q) 3 (cubeTest (k+1) (3*δ)) x:=by
  let f:=cubeTest (k+1) (3*δ)
  let g:ℝ→ℝ:=fun t=>‖f (x-t • gridDirection q)‖
  have hg:Measurable g:=((cubeTest_measurable _ _).comp (by fun_prop)).norm
  have hn:∀t,0≤g t:=fun _=>norm_nonneg _
  have hb:∀t,g t≤1:=by
    intro t
    rw [show g t=‖cubeTest (k+1) (3*δ) (x-t • gridDirection q)‖ from rfl,cubeTest_norm]
    exact indicator_le_self' (fun _=>by norm_num) _
  let A:=Ioo (x 0-δ) (x 0+δ)
  have hA:A⊆Ioc (-3:ℝ) 3:=by
    rintro t ht
    exact ⟨by linarith [ht.1,hx.1],by linarith [ht.2,hx.2.1]⟩
  have hI:IntegrableOn g (Ioc (-3:ℝ) 3):=by
    apply (integrableOn_const (C:=(1:ℝ)) (by finiteness)).mono' hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hn t)];exact hb t
  have hE:(∫t in A,g t)=2*δ:=by
    rw [show (∫t in A,g t)=∫t in A,(1:ℝ) from setIntegral_congr_fun measurableSet_Ioo (fun t ht=>by
      change ‖cubeTest (k+1) (3*δ) (x-t • gridDirection q)‖=1
      rw [cubeTest_norm,indicator_of_mem (gridSmallBall_hit hm hδ q hx ht)])]
    rw [setIntegral_const,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul,mul_one]
    ring
  have hLower:2*δ≤∫ t in Ioc (-3:ℝ) 3,g t:=by
    rw [←hE]
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hA)
  unfold lineAverage
  change δ/3≤(2*(3:ℝ))⁻¹*∫t in -(3:ℝ)..3,g t
  rw [intervalIntegral.integral_of_le (by norm_num)]
  linarith

/-- The same physical test gives a positive, one-sided contribution to
the genuinely maximally truncated Hilbert integral. -/
theorem gridSmallBall_hilbert_lower {k m:ℕ} (hm:0<m) {δ:ℝ} (hδ:0<δ) (hsmall:δ≤1/10)
    (q:Fin k→Fin m) {x:Ambient (k+1)} (hx:x∈gridOutputBox q δ):
    (2*δ)/(3*Real.pi)≤‖lineHilbertTruncation (gridDirection q) (1/4) (cubeTest (k+1) (3*δ)) x‖ := by
  let A:=Ioo (x 0-δ) (x 0+δ)
  let B:=cubeSet (k+1) (3*δ)
  let h:ℝ→ℝ:=fun t=>if (1/4:ℝ)< |t| then (Real.pi*t)⁻¹*(B.indicator (fun _=>1) (x-t • gridDirection q)) else 0
  have hB:MeasurableSet B:=cubeSet_measurable _ _
  have hmH:Measurable h:=by
    unfold h
    exact ((by fun_prop : Measurable (fun t:ℝ=>(Real.pi*t)⁻¹)).mul
      ((measurable_const.indicator hB).comp (by fun_prop))).ite
        (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have hSupport:∀t,x-t • gridDirection q∈B→ t∈Ioo (0:ℝ) 3:=by
    intro t ht
    have H:=ht 0
    change |x 0-t*1|<3*δ at H
    rw [mul_one] at H
    have H':=abs_lt.mp H
    exact ⟨by linarith [H'.2,hx.1],by linarith [H'.1,hx.2.1]⟩
  have hNon:∀t,0≤h t:=by
    intro t
    by_cases ht:(1/4:ℝ)< |t|
    · by_cases hMem:x-t • gridDirection q∈B
      · have hPos:0<t:=(hSupport t hMem).1
        simp only [h,if_pos ht,indicator_of_mem hMem,mul_one]
        positivity
      · simp [h,ht,hMem]
    · unfold h
      rw [if_neg ht]
  have hBound:∀t,‖h t‖≤4:=by
    intro t
    by_cases ht:(1/4:ℝ)< |t|
    · by_cases hMem:x-t • gridDirection q∈B
      · have hPos:0<t:=(hSupport t hMem).1
        have ht':1/4<t:=by simpa [abs_of_pos hPos] using ht
        simp only [h,if_pos ht,indicator_of_mem hMem,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos hPos))]
        have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
        have ht4:1/4≤Real.pi*t:=ht'.le.trans (by simpa using mul_le_mul_of_nonneg_right hp hPos.le)
        have H: (Real.pi*t)⁻¹≤((1/4:ℝ))⁻¹:=(inv_le_inv₀ (mul_pos Real.pi_pos hPos) (by norm_num)).mpr ht4
        norm_num at H ⊢
        exact H
      · simp [h,ht,hMem]
    · unfold h
      rw [if_neg ht,norm_zero]
      norm_num
  have hI:Integrable h :=by
    have hBig:Integrable ((Ioo (0:ℝ) 3).indicator (fun _=> (4:ℝ))):=
      integrable_indicator_iff measurableSet_Ioo |>.mpr (integrableOn_const (by finiteness))
    apply hBig.mono' hmH.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t=>by
      by_cases ht:t∈Ioo (0:ℝ) 3
      · rw [indicator_of_mem ht]
        exact hBound t
      · have hn:x-t • gridDirection q∉B:=fun H=>ht (hSupport t H)
        simp [h,hn,indicator_of_notMem ht]
  have hAt:lineHilbertTruncation (gridDirection q) (1/4) (cubeTest (k+1) (3*δ)) x =
      (∫t,h t:ℝ):=by
    unfold lineHilbertTruncation
    rw [←integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
      ←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht:(1/4:ℝ)< |t|
    · rw [indicator_of_mem (show t∈{t:ℝ|(1/4:ℝ)< |t|} from ht)]
      unfold h cubeTest
      rw [if_pos ht]
      by_cases hM:x-t • gridDirection q∈B
      · rw [indicator_of_mem hM,indicator_of_mem hM,Complex.real_smul,mul_one,mul_one]
      · rw [indicator_of_notMem hM,indicator_of_notMem hM,smul_zero,mul_zero,Complex.ofReal_zero]
    · rw [indicator_of_notMem (show t∉{t:ℝ|(1/4:ℝ)< |t|} from ht)]
      unfold h
      rw [if_neg ht,Complex.ofReal_zero]
  have hA:∀t∈A,1/(3*Real.pi)≤h t:=by
    intro t ht
    have hM:=gridSmallBall_hit hm hδ q hx ht
    have hPos:0<t:=(hSupport t hM).1
    have ht':(1/4:ℝ)< |t|:=by
      rw [abs_of_pos hPos]
      linarith [hx.1,ht.1]
    change x-t • gridDirection q∈B at hM
    unfold h
    rw [if_pos ht',indicator_of_mem hM,mul_one,one_div]
    exact (inv_le_inv₀ (show 0<3*Real.pi by positivity) (mul_pos Real.pi_pos hPos)).mpr (by
      have H: t≤3:=by linarith [ht.2,hx.2.1]
      nlinarith [mul_le_mul_of_nonneg_left H Real.pi_pos.le])
  rw [hAt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hNon)]
  have H:(∫t in A,1/(3*Real.pi))≤∫t,h t:=by
    apply (setIntegral_mono_on (integrableOn_const (by finiteness)) hI.integrableOn measurableSet_Ioo hA).trans
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall hNon)
  rw [setIntegral_const,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith),smul_eq_mul] at H
  calc _= (x 0+δ-(x 0-δ))*(1/(3*Real.pi)):=by ring
       _≤_:=H

end
end R604
