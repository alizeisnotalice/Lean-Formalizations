module

public import R136.StepSubball
public import R136.BVFullLocality
public import R136.BVLipschitzCutoff
public import R136.DensityEndpoint
public import R136.ActualBlowupContradiction

/-! ## R136.BVLevelModels -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

inductive LevelShape (d:ℕ)
  | zero
  | one
  | half (e:BVSpace d) (he:‖e‖=1)

def levelShapeFun {d:ℕ} :LevelShape d→BVSpace d→ℝ
  | .zero => fun _=>0
  | .one => fun _=>1
  | .half e _=>setIndicator (highHalf 0 e)

def levelShapeAt {d:ℕ} (x:BVSpace d) :LevelShape d→BVSpace d→ℝ
  | .zero => fun _=>0
  | .one => fun _=>1
  | .half e _=>setIndicator (highHalf x e)

lemma levelShapeAt_rescale {d:ℕ} (m:LevelShape d) (x y:BVSpace d) {r:ℝ} (hr:0< r):
    levelShapeAt x m (rescaleHomeo x r hr.ne' y)=levelShapeFun m y:=by
  cases m with
  | zero=>rfl
  | one=>rfl
  | half e he=>
    have H:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
      unfold highHalf
      simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
      exact mul_pos_iff_of_pos_left hr
    change setIndicator (highHalf x e) (rescaleHomeo x r hr.ne' y)=setIndicator (highHalf 0 e) y
    unfold setIndicator
    by_cases h:y∈highHalf (0:BVSpace d) e <;> simp [h,H]

lemma levelShapeFun_local {d:ℕ} (m:LevelShape d):LocallyIntegrable (levelShapeFun m) volume:=by
  cases m with
  | zero=>exact locallyIntegrable_const _
  | one=>exact locallyIntegrable_const _
  | half e he=>exact setIndicator_localIntegrable (measurableSet_highHalf 0 e)

lemma levelShapeAt_local {d:ℕ} (m:LevelShape d) (x:BVSpace d):LocallyIntegrable (levelShapeAt x m) volume:=by
  cases m with
  | zero=>exact locallyIntegrable_const _
  | one=>exact locallyIntegrable_const _
  | half e he=>exact setIndicator_localIntegrable (measurableSet_highHalf x e)

lemma levelShapeFun_values {d:ℕ} (m:LevelShape d) (y:BVSpace d):levelShapeFun m y=0∨levelShapeFun m y=1:=by
  cases m with
  | zero=>exact Or.inl rfl
  | one=>exact Or.inr rfl
  | half e he=>change setIndicator (highHalf 0 e) y=0∨setIndicator (highHalf 0 e) y=1
               unfold setIndicator;by_cases h:y∈highHalf (0:BVSpace d) e <;> simp [h]

def levelShapeError {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (m:LevelShape d) (r:ℝ):ℝ≥0∞:=
  posBallAvg (fun y=>ENNReal.ofReal |u y-levelShapeAt x m y|) x r

lemma levelShapeError_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a< b→∃ i:RationalInterval,a< t i ∧ t i< b) ∧
      ∀ᵐ x ∂μH[(n:ℝ)],∀ i:RationalInterval,∃ m:LevelShape (n+1),
        Tendsto (levelShapeError (superlevelIndicator u (t i)) x m) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨t,hD,hT⟩:=actualBV_dense_level_traces_ae hn hm hu G
  refine ⟨t,hD,?_⟩
  filter_upwards [hT] with x hx
  intro i
  rcases hx i with h|h|⟨e,he,h⟩
  · exact ⟨.zero,h⟩
  · exact ⟨.one,h⟩
  · refine ⟨.half e he,?_⟩
    convert h using 2
    unfold levelShapeError stepError
    congr 1

/-- The normalized BV model error is the literal rescaled L1 error, with
exact volume normalization, in any fixed rescaled ball. -/
lemma levelShapeError_rescale {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (m:LevelShape d) {r s:ℝ} (hr:0< r) (hs:0< s):
    ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x r hr.ne' y)-levelShapeFun m y‖)
      =volume (ball (0:BVSpace d) s)*levelShapeError u x m (r*s):=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr hs (fun y=>ENNReal.ofReal |u y-levelShapeAt x m y|)
  rw [rescaleHomeo_apply,smul_zero,add_zero] at H
  simp_rw [levelShapeAt_rescale m x _ hr] at H
  change posBallAvg _ 0 s=levelShapeError u x m (r*s) at H
  have hEq:=posAvg_mul_vol (fun y:BVSpace d=>ENNReal.ofReal |u (rescaleHomeo x r hr.ne' y)-levelShapeFun m y|) 0 hs
  rw [H] at hEq
  rw [mul_comm,hEq]
  simp only [Real.norm_eq_abs]
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 s).sub
      (localIntegrable_ball (levelShapeFun_local m) 0 s)).abs (Eventually.of_forall fun _=>abs_nonneg _)

theorem levelShapeError_rescale_seq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (m:LevelShape d) (hT:Tendsto (levelShapeError u x m) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0< s):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-levelShapeFun m y‖)
      atTop (𝓝 0):=by
  have hR':Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using hR.mul_const s,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
  have H:=((ENNReal.continuous_const_mul (a:=volume (ball (0:BVSpace d) s)) measure_ball_lt_top.ne).continuousAt.tendsto.comp (hT.comp hR'))
  have hF:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,
    ‖u (rescaleHomeo x (r j) (hr j).ne' y)-levelShapeFun m y‖)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,←levelShapeError_rescale hu x m (hr _) hs] using H
  have HT:= (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_zero] using HT

end
end R136

end

/-! ## R136.BVLevelLimit -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma clippedPos_nonneg (x:ℝ):0 ≤ min 1 (max 0 x):=le_min (by norm_num) (le_max_left _ _)
lemma clippedPos_le_one (x:ℝ):min 1 (max 0 x)≤1:=min_le_left _ _
lemma clippedPos_le_abs_sub {w v t:ℝ} (hv:v≤ t):min 1 (max 0 (w-t))≤|w-v|:=by
  apply (min_le_right _ _).trans
  exact max_le (abs_nonneg _) (by linarith [le_abs_self (w-v)])

theorem level_limit_compatibility {d:ℕ} {D:Set (BVSpace d)} (hDf:volume D<⊤)
    {v:ℕ→BVSpace d→ℝ} {w m:BVSpace d→ℝ} (hw:IntegrableOn w D volume)
    (hv:∀ j,IntegrableOn (v j) D volume) (hm:IntegrableOn m D volume)
    (hm01:∀ y,m y=0∨m y=1)
    (hV:Tendsto (fun j=>∫ y in D,‖v j y-w y‖) atTop (𝓝 0))
    (t:ℝ) (hT:Tendsto (fun j=>∫ y in D,‖superlevelIndicator (v j) t y-m y‖) atTop (𝓝 0))
    (hI:∀j,IntegrableOn (superlevelIndicator (v j) t) D volume):
    ∀ᵐ y ∂volume.restrict D,(m y=0→w y≤ t) ∧ (m y=1→t≤ w y):=by
  let μ:=volume.restrict D
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact hDf⟩
  let A:=fun y=>min 1 (max 0 (w y-t))*(1-m y)
  let B:=fun y=>min 1 (max 0 (t-w y))*m y
  have hA0(y:BVSpace d):0≤ A y:=mul_nonneg (clippedPos_nonneg _) (by rcases hm01 y with h|h <;> simp [h])
  have hB0(y:BVSpace d):0≤ B y:=mul_nonneg (clippedPos_nonneg _) (by rcases hm01 y with h|h <;> simp [h])
  have hA1(y:BVSpace d):A y≤1:=by
    unfold A
    rcases hm01 y with h|h
    · simpa [h] using clippedPos_le_one (w y-t)
    · simp [h]
  have hB1(y:BVSpace d):B y≤1:=by
    unfold B
    rcases hm01 y with h|h
    · simp [h]
    · simpa [h] using clippedPos_le_one (t-w y)
  have hAi:Integrable A μ:=by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hA0 y)];exact hA1 y)
    unfold A
    apply AEStronglyMeasurable.mul
    · exact (aemeasurable_const.min (aemeasurable_const.max (hw.aestronglyMeasurable.aemeasurable.sub aemeasurable_const))).aestronglyMeasurable
    · exact aestronglyMeasurable_const.sub hm.aestronglyMeasurable
  have hBi:Integrable B μ:=by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hB0 y)];exact hB1 y)
    unfold B
    exact ((aemeasurable_const.min (aemeasurable_const.max (aemeasurable_const.sub hw.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable).mul hm.aestronglyMeasurable
  have hPtA (j:ℕ) (y:BVSpace d):A y≤‖v j y-w y‖+‖superlevelIndicator (v j) t y-m y‖:=by
    rcases hm01 y with h|h
    · unfold A
      rw [h,sub_zero,mul_one]
      by_cases hy:t< v j y
      · have h':superlevelIndicator (v j) t y=1:=if_pos hy
        rw [h',sub_zero,norm_one]
        linarith [clippedPos_le_one (w y-t),norm_nonneg (v j y-w y)]
      · rw [Real.norm_eq_abs,abs_sub_comm (v j y)]
        exact (clippedPos_le_abs_sub (le_of_not_gt hy)).trans (le_add_of_nonneg_right (norm_nonneg _))
    · unfold A;rw [h,_root_.sub_self,mul_zero];positivity
  have hPtB (j:ℕ) (y:BVSpace d):B y≤‖v j y-w y‖+‖superlevelIndicator (v j) t y-m y‖:=by
    rcases hm01 y with h|h
    · unfold B;rw [h,mul_zero];positivity
    · unfold B;rw [h,mul_one]
      by_cases hy:t< v j y
      · rw [Real.norm_eq_abs]
        apply (min_le_right _ _).trans
        exact (max_le (abs_nonneg _) (by linarith [le_abs_self (v j y-w y)])).trans (le_add_of_nonneg_right (norm_nonneg _))
      · have h':superlevelIndicator (v j) t y=0:=if_neg hy
        rw [h',_root_.zero_sub,norm_neg,norm_one]
        linarith [clippedPos_le_one (t-w y),norm_nonneg (v j y-w y)]
  have hBoundA(j:ℕ):(∫ y,A y ∂μ)≤(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ:=by
    change _≤(∫ y,‖(v j-w) y‖ ∂(volume.restrict D))+∫ y,‖(superlevelIndicator (v j) t-m) y‖ ∂(volume.restrict D)
    rw [←integral_add ((hv j).sub hw).norm ((hI j).sub hm).norm]
    exact integral_mono hAi (((hv j).sub hw).norm.add ((hI j).sub hm).norm) (hPtA j)
  have hBoundB(j:ℕ):(∫ y,B y ∂μ)≤(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ:=by
    change _≤(∫ y,‖(v j-w) y‖ ∂(volume.restrict D))+∫ y,‖(superlevelIndicator (v j) t-m) y‖ ∂(volume.restrict D)
    rw [←integral_add ((hv j).sub hw).norm ((hI j).sub hm).norm]
    exact integral_mono hBi (((hv j).sub hw).norm.add ((hI j).sub hm).norm) (hPtB j)
  have HT:Tendsto (fun j=>(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ) atTop (𝓝 0):=by simpa using hV.add hT
  have hAz:(∫ y,A y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT hBoundA) (integral_nonneg hA0)
  have hBz:(∫ y,B y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT hBoundB) (integral_nonneg hB0)
  have hAz':A=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hA0) hAi).mp hAz
  have hBz':B=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hB0) hBi).mp hBz
  filter_upwards [hAz',hBz'] with y hy hz
  constructor <;> intro h
  · change A y=0 at hy
    unfold A at hy;rw [h,sub_zero,mul_one] at hy
    exact sub_nonpos.mp (le_of_not_gt (fun hn=> (lt_min (by norm_num) (hn.trans_le (le_max_right _ _))).ne' hy))
  · change B y=0 at hz
    unfold B at hz;rw [h,mul_one] at hz
    exact sub_nonpos.mp (le_of_not_gt (fun hn=> (lt_min (by norm_num) (hn.trans_le (le_max_right _ _))).ne' hz))

end
end R136

end

/-! ## R136.BVTraceCompact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma levelShapeFun_low_mass {d:ℕ} (m:LevelShape d) (hm:m≠.one)
    {s:ℝ} (hs:0< s):
    (volume (ball (0:BVSpace d) s)).toReal - (∫ y in ball (0:BVSpace d) s,levelShapeFun m y)>0:=by
  have hV:0<(volume (ball (0:BVSpace d) s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  cases m with
  | zero=>simpa [levelShapeFun] using hV
  | one=>exact (hm rfl).elim
  | half e he=>
    let A:=ball ((0:BVSpace d)-(s/2)•e) (s/4)
    have hA:A⊆ball (0:BVSpace d) s∩(highHalf 0 e)ᶜ:=low_subball 0 e he hs
    have hV':0<(volume A).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity:s/4>0)).ne' measure_ball_lt_top.ne
    have hI:Integrable (fun y:BVSpace d=>1-setIndicator (highHalf 0 e) y) (volume.restrict (ball 0 s)):=
      (localIntegrable_ball ((locallyIntegrable_const (1:ℝ)).sub (setIndicator_localIntegrable (measurableSet_highHalf 0 e))) 0 s)
    have hInt: (volume A).toReal ≤ ∫ y in ball (0:BVSpace d) s,(1-setIndicator (highHalf 0 e) y):=by
      have hB:(∫ y in A,(1-setIndicator (highHalf 0 e) y))=(volume A).toReal:=by
        have H:(∫ y in A,(1:ℝ))=(volume A).toReal:=by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
        rw [←H]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=A) measurableSet_ball] with y hy
        rw [show setIndicator (highHalf 0 e) y=0 from indicator_of_notMem (hA hy).2 _,sub_zero]
      rw [←hB]
      exact setIntegral_mono_set hI (Eventually.of_forall fun y=>sub_nonneg.mpr (setIndicator_bounds _ y).2)
        (Eventually.of_forall fun y hy=>(hA hy).1)
    have H:(∫ y in ball (0:BVSpace d) s,(1-setIndicator (highHalf 0 e) y))=
      (volume (ball (0:BVSpace d) s)).toReal-(∫ y in ball (0:BVSpace d) s,setIndicator (highHalf 0 e) y):=by
      rw [integral_sub (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)) (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 s),
        integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
    rw [H] at hInt
    exact hV'.trans_le hInt

lemma normalizedBV_mass_bound {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x:BVSpace (n+1)) {r s C:ℝ} (hr:0< r) (hs:0< s) (hC:0< C)
    (hM:G.mass (ball x (r*s))≤ ENNReal.ofReal C*(ENNReal.ofReal (r*s))^n):
    (rescalePolarGradient hu G x hr zero_lt_one 0).mass (ball 0 s)≤ ENNReal.ofReal (C*s^n):=by
  rw [rescalePolarGradient_mass hu G x hr zero_lt_one 0 measurableSet_ball,rescaleHomeo_ball_image x 0 hr s,
    rescaleHomeo_apply,smul_zero,add_zero,mul_one]
  refine (mul_le_mul_right hM _).trans ?_
  rw [←ENNReal.ofReal_pow (mul_nonneg hr.le hs.le),←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  rw [pow_succ,mul_pow]
  field_simp [hr.ne'] <;> ring

lemma normalizedBV_osc_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {s R N:ℝ} (hs:0< s) (hR:s< R) (hN:0≤ N)
    (hM:G.mass (ball 0 R)≤ ENNReal.ofReal N):
    (∫ y in ball (0:BVSpace d) s,|u y-realBallMean u 0 s|)≤(2:ℝ)^d*(2*s)*N:=by
  have H:=bv_poincare_ball hu G 0 hs hR
  have H':(∫⁻ y in ball (0:BVSpace d) s,ENNReal.ofReal |u y-realBallMean u 0 s|)≤
    ENNReal.ofReal ((2:ℝ)^d*(2*s)*N):=by
    refine H.trans ?_
    have HH:=mul_le_mul_right hM ((2:ℝ≥0∞)^d*ENNReal.ofReal (2*s))
    refine HH.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity:(0:ℝ)≤2^d*(2*s)),ENNReal.ofReal_mul (by positivity:(0:ℝ)≤2^d),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  have hI:IntegrableOn (fun y=>|u y-realBallMean u 0 s|) (ball (0:BVSpace d) s) volume:=
    ((localIntegrable_ball hu 0 s).sub (integrableOn_const (C:=realBallMean u 0 s) (hs:=measure_ball_lt_top.ne))).abs
  have H2:=ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)
  rw [←H2] at H'
  exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp H'

lemma mean_integral_bound_from_low_fraction {d:ℕ} {v:BVSpace d→ℝ}
    (hv:LocallyIntegrable v volume) (hn:∀ y,0≤ v y) {s t δ O:ℝ}
    (hs:0< s) (hδ:0<δ)
    (hLow: (volume (ball (0:BVSpace d) s)).toReal - (∫ y in ball (0:BVSpace d) s,superlevelIndicator v t y)≥δ)
    (hOsc:(∫ y in ball (0:BVSpace d) s,|v y-realBallMean v 0 s|)≤ O):
    (∫ y in ball (0:BVSpace d) s,‖v y‖)≤
      ((max 0 t*(volume (ball (0:BVSpace d) s)).toReal+O)/δ)*(volume (ball (0:BVSpace d) s)).toReal:=by
  let μ:=volume.restrict (ball (0:BVSpace d) s)
  let V:ℝ:=(volume (ball (0:BVSpace d) s)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  let p:=realBallMean v 0 s
  have hp:0≤ p:=mul_nonneg (inv_nonneg.mpr hV.le) (integral_nonneg hn)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable v μ:=localIntegrable_ball hv 0 s
  have hE:Integrable (superlevelIndicator v t) μ:=localIntegrable_ball (superlevelIndicator_locallyIntegrable hv t) 0 s
  have hAbs:Integrable (fun y=>|v y-p|) μ:=(hI.sub (integrable_const p)).abs
  have hPt(y:BVSpace d):p ≤ max 0 t+|v y-p|+p*superlevelIndicator v t y:=by
    by_cases hy:t< v y
    · rw [show superlevelIndicator v t y=1 from if_pos hy,mul_one]
      linarith [le_max_left 0 t,abs_nonneg (v y-p)]
    · rw [show superlevelIndicator v t y=0 from if_neg hy,mul_zero,add_zero]
      linarith [le_of_not_gt hy,le_max_right 0 t,neg_abs_le (v y-p)]
  have HI:=integral_mono (integrable_const p) (((integrable_const (max 0 t)).add hAbs).add (hE.const_mul p)) hPt
  have HA:(∫ y,((fun _ :BVSpace d=>max 0 t)+(fun y:BVSpace d=>|v y-p|)) y ∂μ)=
      (∫ _y,max 0 t ∂μ)+∫ y,|v y-p| ∂μ:=integral_add (integrable_const _) hAbs
  have HB:(∫ y,(((fun _ :BVSpace d=>max 0 t)+(fun y:BVSpace d=>|v y-p|))+(fun y=>p*superlevelIndicator v t y)) y ∂μ)=
      (∫ y,((fun _ :BVSpace d=>max 0 t)+(fun y=>|v y-p|)) y ∂μ)+∫ y,p*superlevelIndicator v t y ∂μ:=
    integral_add ((integrable_const _).add hAbs) (hE.const_mul p)
  rw [HB,HA,integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul] at HI
  have hVeq:μ.real univ=V:=by unfold μ V;rw [Measure.real_def,Measure.restrict_apply_univ]
  rw [hVeq] at HI
  change V*p ≤ V*max 0 t+(∫ y,|v y-p| ∂μ)+p*(∫ y,superlevelIndicator v t y ∂μ) at HI
  have hBound:p ≤ (max 0 t*V+O)/δ:=by
    apply (le_div_iff₀ hδ).mpr
    have H:=mul_le_mul_of_nonneg_left hLow hp
    change p*δ≤ p*(V-(∫ y,superlevelIndicator v t y ∂μ)) at H
    change (∫ y,|v y-p| ∂μ)≤ O at hOsc
    linarith
  simp_rw [Real.norm_of_nonneg (hn _)]
  have hpI:p*V=(∫ y,v y ∂μ):=by
    unfold p realBallMean
    change V⁻¹*(∫ y,v y ∂μ)*V=_
    field_simp [hV.ne']
  change (∫ y,v y ∂μ)≤_
  rw [←hpI]
  exact mul_le_mul_of_nonneg_right hBound hV.le

end
end R136

end

/-! ## R136.BVTraceSubsequence -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- At finite upper codimension-one density and any genuinely non-full
threshold, unnormalized BV rescalings are L1-precompact. The non-full
threshold anchors the otherwise uncontrolled additive constants. -/
theorem actualBV_trace_compact_subsequence {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤ u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (t:ℝ) (m:LevelShape (n+1)) (hm:m≠.one)
    (hShape:Tendsto (levelShapeError (superlevelIndicator u t) x m) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hrt:Tendsto r atTop (𝓝 0)):
    ∃ w:BVSpace (n+1)→ℝ,∃ ι:ℕ→ℕ,StrictMono ι ∧
      IntegrableOn w (ball 0 1) volume ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
        ‖u (rescaleHomeo x (r (ι j)) (hr (ι j)).ne' y)-w y‖) atTop (𝓝 0):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hEq(j:ℕ)(y:BVSpace (n+1)):V j y=u (rescaleHomeo x (r j) (hr j).ne' y):=by simp [V,rescaleDatum]
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hVN(j:ℕ)(y:BVSpace (n+1)):0≤ V j y:=by rw [hEq];exact hn _
  let B:=ball (0:BVSpace (n+1)) 3
  let W:ℝ:=(volume B).toReal
  let Hm:ℝ:=∫ y in B,levelShapeFun m y
  let δ:ℝ:=(W-Hm)/2
  have hδ:0<δ:=div_pos (levelShapeFun_low_mass m hm (by norm_num:0<(3:ℝ))) (by norm_num)
  have hLimit:=levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu t) x m hShape r hr hrt (by norm_num:0<(3:ℝ))
  have hL:Tendsto (fun j=>∫ y in B,‖superlevelIndicator (V j) t y-levelShapeFun m y‖) atTop (𝓝 0):=by
    apply hLimit.congr
    intro j;congr 1;funext y
    simp only [superlevelIndicator,hEq]
  have hLev(j:ℕ):LocallyIntegrable (superlevelIndicator (V j) t) volume:=superlevelIndicator_locallyIntegrable (hVL j) t
  have hT:=localL1_integral_inner_tendsto (subset_refl B) (localIntegrable_ball (levelShapeFun_local m) 0 3)
    (fun j=>localIntegrable_ball (hLev j) 0 3) hL
  have hLow:∀ᶠ j in atTop,W-(∫ y in B,superlevelIndicator (V j) t y)≥δ:=by
    filter_upwards [hT.eventually (Iio_mem_nhds (show Hm< Hm+δ by linarith))] with j hj
    change _< Hm+δ at hj
    unfold δ at hj ⊢
    linarith
  have hSmall:∀ᶠ j in atTop,r j*4<ρ:=by
    have H:Tendsto (fun j=>r j*4) atTop (𝓝 0):=by simpa using hrt.mul_const (4:ℝ)
    exact H.eventually (Iio_mem_nhds hρ)
  let N:=C*4^n
  have hN:0≤ N:=by unfold N;positivity
  let O:ℝ:=2^(n+1)*(2*3)*N
  let M:ℝ:=((max 0 t*W+O)/δ)*W
  have hM:0≤ M:=by unfold M O W;positivity
  obtain ⟨j0,hj0⟩:=eventually_atTop.mp (hLow.and hSmall)
  have hVar(j:ℕ):(P (j+j0)).mass (ball 0 4)≤ ENNReal.ofReal N:=
    normalizedBV_mass_bound hu G x (hr _) (by norm_num) hC
      (hUpper _ (mul_pos (hr _) (by norm_num)) (hj0 _ (by omega)).2)
  have hL1(j:ℕ):(∫ y in B,‖V (j+j0) y‖)≤ M:=by
    apply mean_integral_bound_from_low_fraction (hVL _) (hVN _) (by norm_num) hδ
      (hj0 _ (by omega)).1
    exact normalizedBV_osc_bound (hVL _) (P _) (by norm_num) (by norm_num) hN (hVar j)
  obtain ⟨w,ι,hι,hw,hConv⟩:=bv_local_compactness (fun j=>V (j+j0)) (fun j=>hVL _) (fun j=>P _) 0
    (r:=1) (s:=3) (R:=4) (by norm_num) (by norm_num) hM hN hL1 hVar
  refine ⟨w,fun j=>ι j+j0,fun a b hab=>Nat.add_lt_add_right (hι hab) _,hw,?_⟩
  simpa only [hEq] using hConv

end
end R136

end

/-! ## R136.BVLevelShapeOrder -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_superlevel_order_limit {d:ℕ} {v:ℕ→BVSpace d→ℝ}
    {m m':LevelShape d} {t t':ℝ} (htt:t≤ t')
    (hv:∀ j,LocallyIntegrable (v j) volume)
    (hT:Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,
      ‖superlevelIndicator (v j) t y-levelShapeFun m y‖) atTop (𝓝 0))
    (hT':Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,
      ‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖) atTop (𝓝 0)):
    ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),levelShapeFun m' y≤ levelShapeFun m y:=by
  let D:=ball (0:BVSpace d) 1
  let μ:=volume.restrict D
  let A:=fun y=>max 0 (levelShapeFun m' y-levelShapeFun m y)
  have hA0(y:BVSpace d):0≤ A y:=le_max_left _ _
  have hAi:Integrable A μ:=by
    have hI:Integrable (fun y=>levelShapeFun m' y-levelShapeFun m y) μ:=
      (localIntegrable_ball (levelShapeFun_local m') 0 1).sub (localIntegrable_ball (levelShapeFun_local m) 0 1)
    simpa only [A,max_comm] using hI.pos_part
  have hPt(j:ℕ)(y:BVSpace d):A y≤‖superlevelIndicator (v j) t y-levelShapeFun m y‖+
      ‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖:=by
    have H:=superlevel_mono (v j) htt y
    apply max_le (by positivity)
    simp only [Real.norm_eq_abs]
    linarith [le_abs_self (superlevelIndicator (v j) t y-levelShapeFun m y),
      neg_abs_le (superlevelIndicator (v j) t' y-levelShapeFun m' y)]
  have H(j:ℕ):(∫ y,A y ∂μ)≤(∫ y,‖superlevelIndicator (v j) t y-levelShapeFun m y‖ ∂μ)+
      (∫ y,‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖ ∂μ):=by
    change _ ≤ (∫ y,‖(superlevelIndicator (v j) t-levelShapeFun m) y‖ ∂μ)+
      ∫ y,‖(superlevelIndicator (v j) t'-levelShapeFun m') y‖ ∂μ
    have hI:=((localIntegrable_ball (superlevelIndicator_locallyIntegrable (hv j) t) 0 1).sub (localIntegrable_ball (levelShapeFun_local m) 0 1)).norm
    have hI':=((localIntegrable_ball (superlevelIndicator_locallyIntegrable (hv j) t') 0 1).sub (localIntegrable_ball (levelShapeFun_local m') 0 1)).norm
    rw [←integral_add hI hI']
    exact integral_mono hAi (hI.add hI') (hPt j)
  have HT:Tendsto (fun j=>(∫ y,‖superlevelIndicator (v j) t y-levelShapeFun m y‖ ∂μ)+
      ∫ y,‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖ ∂μ) atTop (𝓝 0):=by simpa using hT.add hT'
  have hZ:(∫ y,A y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT H) (integral_nonneg hA0)
  have hZ':A=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hA0) hAi).mp hZ
  filter_upwards [hZ'] with y hy
  exact sub_nonpos.mp ((le_max_right 0 _).trans_eq hy)

lemma halfspace_model_order_normal {d:ℕ} {e f:BVSpace d}
    (he:‖e‖=1) (hf:‖f‖=1)
    (hOrd:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),
      setIndicator (highHalf 0 e) y≤ setIndicator (highHalf 0 f) y):e=f:=by
  by_contra hn
  let z:BVSpace d:=(1/4:ℝ)•(e-f)
  have hN:0<‖e-f‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hI:@inner ℝ _ _ e f<1:=by
    have H:=norm_sub_sq_real e f
    rw [he,hf] at H
    nlinarith [sq_pos_of_pos hN]
  have hzB:z∈ball (0:BVSpace d) 1:=by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by norm_num:0≤(1/4:ℝ))]
    nlinarith [norm_sub_le e f]
  have hzE:0<@inner ℝ _ _ z e:=by
    unfold z
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,he,real_inner_comm e f]
    linarith
  have hzF:@inner ℝ _ _ z f<0:=by
    unfold z
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hf]
    linarith
  let A:=ball (0:BVSpace d) 1∩({y:BVSpace d|0<@inner ℝ _ _ y e}∩{y:BVSpace d|@inner ℝ _ _ y f<0})
  have hA:IsOpen A:=isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hAz:z∈A:=⟨hzB,hzE,hzF⟩
  have hAv:0< volume A:=hA.measure_pos volume ⟨z,hAz⟩
  have hN0:(volume.restrict (ball (0:BVSpace d) 1)) A=0:=by
    have hN:=ae_iff.mp hOrd
    refine measure_mono_null (fun y hy=>?_ ) hN
    change ¬setIndicator (highHalf 0 e) y≤ setIndicator (highHalf 0 f) y
    have hE:y∈highHalf (0:BVSpace d) e:=by simpa [highHalf] using hy.2.1
    have hF:y∉highHalf (0:BVSpace d) f:=by
      unfold highHalf
      simp only [mem_setOf_eq,_root_.sub_zero]
      exact not_lt_of_ge hy.2.2.le
    unfold setIndicator
    rw [indicator_of_mem hE,indicator_of_notMem hF]
    norm_num
  rw [Measure.restrict_apply hA.measurableSet,inter_eq_left.mpr inter_subset_left] at hN0
  exact hAv.ne' hN0

end
end R136

end

/-! ## R136.BVTraceClassification -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def CompatibleLevels {d:ℕ} {ι:Type*} (t:ι→ℝ) (m:ι→LevelShape d) (w:BVSpace d→ℝ):Prop:=
  ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),∀ i,
    (levelShapeFun (m i) y=0→w y≤ t i) ∧ (levelShapeFun (m i) y=1→t i≤ w y)

lemma compatible_points_eq {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    {y z:BVSpace d} {a b:ℝ}
    (ha:∀ i,(levelShapeFun (m i) y=0→a≤ t i) ∧ (levelShapeFun (m i) y=1→t i≤ a))
    (hb:∀ i,(levelShapeFun (m i) z=0→b≤ t i) ∧ (levelShapeFun (m i) z=1→t i≤ b))
    (hEq:∀ i,levelShapeFun (m i) y=levelShapeFun (m i) z):a=b:=by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨i,hi1,hi2⟩:=hDense a b h
    rcases levelShapeFun_values (m i) y with h0|h1
    · exact (not_lt_of_ge ((hb i).1 ((hEq i).symm.trans h0)) hi2).elim
    · exact (not_lt_of_ge ((ha i).2 h1) hi1).elim
  · exact h
  · obtain ⟨i,hi1,hi2⟩:=hDense b a h
    rcases levelShapeFun_values (m i) y with h0|h1
    · exact (not_lt_of_ge ((ha i).1 h0) hi2).elim
    · exact (not_lt_of_ge ((hb i).2 ((hEq i).symm.trans h1)) hi1).elim

lemma compatible_levels_unique {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    {w w':BVSpace d→ℝ} (hW:CompatibleLevels t m w) (hW':CompatibleLevels t m w'):
    w=ᵐ[volume.restrict (ball (0:BVSpace d) 1)] w':=by
  unfold CompatibleLevels at hW hW'
  filter_upwards [hW,hW'] with y hy hy'
  exact compatible_points_eq hDense hy hy' (fun _=>rfl)

/-- Ordered limiting threshold models can only share one oriented
normal. Consequently any compatible function is either constant or a
two-valued centered halfspace step, almost everywhere on the unit ball. -/
theorem compatible_levels_step {d:ℕ} {ι:Type*} {t:ι→ℝ} {m:ι→LevelShape d}
    (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hOrder:∀ i j,t i≤ t j→∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),
       levelShapeFun (m j) y≤ levelShapeFun (m i) y)
    {w:BVSpace d→ℝ} (hW:CompatibleLevels t m w):
    (∃ a:ℝ,∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),w y=a)∨
      ∃ (a b:ℝ)(e:BVSpace d),‖e‖=1 ∧ a≤ b ∧
       ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),w y=(if y∈highHalf 0 e then b else a):=by
  let D:=ball (0:BVSpace d) 1
  let μ:=volume.restrict D
  have hPos:0< volume D:=measure_ball_pos volume _ (by norm_num)
  letI:NeBot (ae μ):=ae_restrict_neBot.mpr hPos.ne'
  unfold CompatibleLevels at hW
  by_cases h:∃ i e he,m i=LevelShape.half e he
  · obtain ⟨i0,e,he,h0⟩:=h
    have hNormals(i:ι)(f:BVSpace d)(hf:‖f‖=1)(hi:m i=LevelShape.half f hf):f=e:=by
      rcases le_total (t i) (t i0) with hh|hh
      · have H:=hOrder i i0 hh
        rw [hi,h0] at H
        exact (halfspace_model_order_normal he hf H).symm
      · have H:=hOrder i0 i hh
        rw [hi,h0] at H
        exact halfspace_model_order_normal hf he H
    have hSame(y z:BVSpace d) (hYZ:y∈highHalf (0:BVSpace d) e↔z∈highHalf (0:BVSpace d) e):
        ∀ i,levelShapeFun (m i) y=levelShapeFun (m i) z:=by
      intro i
      cases hi:m i with
      | zero=>rfl
      | one=>rfl
      | half f hf=>
        have hf':f=e:=hNormals i f hf hi
        subst f
        change setIndicator (highHalf 0 e) y=setIndicator (highHalf 0 e) z
        unfold setIndicator
        by_cases hy:y∈highHalf (0:BVSpace d) e
        · simp [hy,hYZ.mp hy]
        · have hz:z∉highHalf (0:BVSpace d) e:=fun hz=>hy (hYZ.mpr hz)
          simp [hy,hz]
    let A:=ball ((0:BVSpace d)-(1/2:ℝ)•e) (1/4)
    let B:=ball ((0:BVSpace d)+(1/2:ℝ)•e) (1/4)
    have hA:A⊆D∩(highHalf 0 e)ᶜ:=low_subball 0 e he (by norm_num:0<(1:ℝ))
    have hB:B⊆D∩highHalf 0 e:=high_subball 0 e he (by norm_num:0<(1:ℝ))
    haveI:NeBot (ae (volume.restrict A)):=ae_restrict_neBot.mpr (measure_ball_pos volume _ (by norm_num)).ne'
    haveI:NeBot (ae (volume.restrict B)):=ae_restrict_neBot.mpr (measure_ball_pos volume _ (by norm_num)).ne'
    have hWA:=ae_mono (Measure.restrict_mono (fun y hy=>(hA hy).1) (le_refl volume)) hW
    have hWB:=ae_mono (Measure.restrict_mono (fun y hy=>(hB hy).1) (le_refl volume)) hW
    obtain ⟨y,hyA,hy⟩:=((ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=0-(1/2:ℝ)•e) (ε:=1/4))).and hWA).exists
    obtain ⟨z,hzB,hz⟩:=((ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=0+(1/2:ℝ)•e) (ε:=1/4))).and hWB).exists
    have hyE:y∉highHalf (0:BVSpace d) e:=(hA hyA).2
    have hzE:z∈highHalf (0:BVSpace d) e:=(hB hzB).2
    have hy0:levelShapeFun (m i0) y=0:=by rw [h0];change setIndicator (highHalf 0 e) y=0;exact indicator_of_notMem hyE _
    have hz1:levelShapeFun (m i0) z=1:=by rw [h0];change setIndicator (highHalf 0 e) z=1;exact indicator_of_mem hzE _
    refine Or.inr ⟨w y,w z,e,he,((hy i0).1 hy0).trans ((hz i0).2 hz1),?_⟩
    filter_upwards [hW] with x hx
    by_cases hX:x∈highHalf (0:BVSpace d) e
    · rw [if_pos hX]
      exact compatible_points_eq hDense hx hz (hSame x z (iff_of_true hX hzE))
    · rw [if_neg hX]
      exact compatible_points_eq hDense hx hy (hSame x y (iff_of_false hX hyE))
  · have hConst(i:ι)(y z:BVSpace d):levelShapeFun (m i) y=levelShapeFun (m i) z:=by
      cases hi:m i with
      | zero=>rfl
      | one=>rfl
      | half e he=>exact (h ⟨i,e,he,hi⟩).elim
    obtain ⟨y,hy⟩:=hW.exists
    refine Or.inl ⟨w y,?_⟩
    filter_upwards [hW] with x hx
    exact compatible_points_eq hDense hx hy (fun i=>hConst i x y)

end
end R136

end

/-! ## R136.BVTraceReceiver -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma stepDatum_rescale {d:ℕ} (u:BVSpace d→ℝ) (x e y:BVSpace d)
    (a b:ℝ) {r:ℝ} (hr:0< r):
    stepError u a b x e (rescaleHomeo x r hr.ne' y)=
      ENNReal.ofReal ‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖:=by
  have hH:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
    unfold highHalf
    simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hr
  rw [stepError,Real.norm_eq_abs]
  by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,hH]

lemma stepDatum_avg_rescale {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) {r:ℝ} (hr:0< r):
    posBallAvg (stepError u a b x e) x r=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖)/unitVolume d:=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr (by norm_num:0<(1:ℝ)) (stepError u a b x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  rw [←H]
  unfold posBallAvg unitVolume
  congr 1
  simp_rw [stepDatum_rescale u x e _ a b hr]
  have hI:IntegrableOn (fun y:BVSpace d=>if y∈highHalf 0 e then b else a) (ball 0 1) volume:=by
    let μ:=volume.restrict (ball (0:BVSpace d) 1)
    letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integrable_const (|a|+|b|)).mono'
      ((measurable_const.ite (measurableSet_highHalf 0 e) measurable_const).aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro y
    change ‖(if y∈highHalf (0:BVSpace d) e then b else a)‖≤|a|+|b|
    by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,Real.norm_eq_abs,abs_nonneg]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 1).sub hI).norm
    (Eventually.of_forall fun _=>norm_nonneg _)

theorem actualBV_subsequence_compatible {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤ u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    {ι:Type*} [Countable ι] (t:ι→ℝ) (m:ι→LevelShape (n+1))
    (hShape:∀ i,Tendsto (levelShapeError (superlevelIndicator u (t i)) x (m i)) (𝓝[>] 0) (𝓝 0))
    (i0:ι) (h0:m i0≠.one)
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hrt:Tendsto r atTop (𝓝 0)):
    ∃ w:BVSpace (n+1)→ℝ,∃ τ:ℕ→ℕ,StrictMono τ ∧ CompatibleLevels t m w ∧
      IntegrableOn w (ball 0 1) volume ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
        ‖u (rescaleHomeo x (r (τ j)) (hr (τ j)).ne' y)-w y‖) atTop (𝓝 0):=by
  obtain ⟨w,τ,hτ,hw,hConv⟩:=actualBV_trace_compact_subsequence hu hn G x hC hρ hUpper (t i0) (m i0) h0
    (hShape i0) r hr hrt
  let V:=fun j y=>u (rescaleHomeo x (r (τ j)) (hr (τ j)).ne' y)
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=affine_localIntegrable hu x (hr (τ j))
  refine ⟨w,τ,hτ,?_,hw,hConv⟩
  unfold CompatibleLevels
  apply ae_all_iff.mpr
  intro i
  have hL:=levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu (t i)) x (m i) (hShape i)
    (r∘τ) (fun j=>hr (τ j)) (hrt.comp hτ.tendsto_atTop) (by norm_num:0<(1:ℝ))
  exact level_limit_compatibility measure_ball_lt_top hw (fun j=>localIntegrable_ball (hVL j) 0 1)
    (localIntegrable_ball (levelShapeFun_local (m i)) 0 1) (levelShapeFun_values (m i)) hConv (t i) hL
    (fun j=>localIntegrable_ball (superlevelIndicator_locallyIntegrable (hVL j) (t i)) 0 1)

/-- Every true compatible step limit is the unique full-radii tangent,
because any contrary radius sequence has another compatible L1 limit. -/
theorem actualBV_compatible_full_step {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤ u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    {ι:Type*} [Countable ι] (t:ι→ℝ) (m:ι→LevelShape (n+1))
    (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hShape:∀ i,Tendsto (levelShapeError (superlevelIndicator u (t i)) x (m i)) (𝓝[>] 0) (𝓝 0))
    (i0:ι) (h0:m i0≠.one) {a b:ℝ} (e:BVSpace (n+1))
    (hStep:CompatibleLevels t m (fun y=>if y∈highHalf 0 e then b else a)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>posBallAvg (stepError u a b x e) x r
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>Eventually.of_forall fun r=>hb.trans_le (zero_le))
  have hN':∀ s:ℝ,0< s→∃r:ℝ,0< r ∧ r< s ∧ ε≤ F r:=by
    intro s hs
    have hS:Ioo 0 s∈𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn'
    exact hN (Filter.mem_of_superset hS fun r hr=>by
      change ¬ ε ≤ F r
      exact not_le_of_gt (hn' r hr.1 hr.2))
  choose r hPos hSmall hBad using fun j:ℕ=>hN' (1/((j:ℝ)+1)) (by positivity)
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hPos j).le)
    (fun j=>(hSmall j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w,τ,hτ,hw,hWI,hC⟩:=actualBV_subsequence_compatible hu hn G x hC hρ hUpper t m hShape i0 h0 r hPos hR
  have hEq:=compatible_levels_unique hDense hw hStep
  have hConv:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
      ‖u (rescaleHomeo x (r (τ j)) (hPos (τ j)).ne' y)-(if y∈highHalf 0 e then b else a)‖) atTop (𝓝 0):=by
    apply hC.congr
    intro j;apply integral_congr_ae
    filter_upwards [hEq] with y hy;rw [hy]
  have hT:Tendsto (fun j=>F (r (τ j))) atTop (𝓝 0):=by
    have H:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace (n+1)) 1,
      ‖u (rescaleHomeo x (r (τ j)) (hPos (τ j)).ne' y)-(if y∈highHalf 0 e then b else a)‖)/unitVolume (n+1)) atTop (𝓝 0):=by
      have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hConv
      simpa using ENNReal.Tendsto.div_const h (Or.inr (unitVolume_pos (n+1)).ne')
    exact H.congr fun j=>(stepDatum_avg_rescale hu x e a b (hPos (τ j))).symm
  exact (not_le_of_gt hε) (ge_of_tendsto' hT (fun j=>hBad (τ j)))

end
end R136

end

/-! ## R136.BVActualStepStructure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

theorem actualBV_nonnegative_step_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:Integrable u volume) (hN:∀y,0≤ u y) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤ b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨t,hDense,hL⟩:=levelShapeError_ae hn hm hu.locallyIntegrable G
  have hInf:∀ᵐ x ∂μH[(n:ℝ)],x∉approxPlusInfinity u:=by
    rw [ae_iff];simpa only [not_not,setOf_mem_eq] using actualBV_plusInfinity_hausdorff_null hm hu G
  filter_upwards [hL,hInf,hausdorff_ae_finite_upper_density G.mass n] with x hxL hxI hxD
  choose m hShape using hxL
  obtain ⟨C,hC,ρ,hρ,hUpper⟩:=hxD
  have h0:∃ i:RationalInterval,m i≠.one:=by
    by_contra! h
    apply hxI
    intro a
    obtain ⟨i,hi1,hi2⟩:=hDense a (a+1) (by linarith)
    have H:=hShape i
    rw [h i] at H
    have H':strongApproxValue (superlevelIndicator u (t i)) x 1:=H
    exact strong_indicator_one_of_le (superlevel_mono u hi1.le)
      (fun y=>(superlevel_bounds u (t i) y).2) (fun y=>(superlevel_bounds u a y).2) H'
  obtain ⟨i0,hi0⟩:=h0
  let r:=fun j:ℕ=>1/((j:ℝ)+1)
  have hr(j:ℕ):0< r j:=by unfold r;positivity
  have hrt:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w,τ,hτ,hw,hwI,hConv⟩:=actualBV_subsequence_compatible hu.locallyIntegrable hN G x hC hρ hUpper
    t m hShape i0 hi0 r hr hrt
  have hOrder(i j:RationalInterval)(hij:t i≤ t j):∀ᵐ y ∂volume.restrict (ball (0:BVSpace (n+1)) 1),
      levelShapeFun (m j) y≤ levelShapeFun (m i) y:=
    actual_superlevel_order_limit hij (fun j=>affine_localIntegrable hu.locallyIntegrable x (hr j))
      (levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu.locallyIntegrable (t i)) x (m i) (hShape i) r hr hrt (by norm_num))
      (levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu.locallyIntegrable (t j)) x (m j) (hShape j) r hr hrt (by norm_num))
  have hStep:∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤ b ∧
      CompatibleLevels t m (fun y=>if y∈highHalf 0 e then b else a):=by
    rcases compatible_levels_step hDense hOrder hw with ⟨a,hA⟩|⟨a,b,e,he,hab,hAB⟩
    · refine ⟨a,a,EuclideanSpace.single 0 1,by simp,le_rfl,?_⟩
      unfold CompatibleLevels at hw ⊢
      filter_upwards [hw,hA] with y hy hY
      rw [hY] at hy
      simpa using hy
    · refine ⟨a,b,e,he,hab,?_⟩
      unfold CompatibleLevels at hw ⊢
      filter_upwards [hw,hAB] with y hy hY
      rw [hY] at hy
      exact hy
  obtain ⟨a,b,e,he,hab,hS⟩:=hStep
  exact ⟨a,b,e,he,hab,actualBV_compatible_full_step hu.locallyIntegrable hN G x hC hρ hUpper
    t m hDense hShape i0 hi0 e hS⟩

lemma actual_step_error_eventuallyEq {d:ℕ} {u v:BVSpace d→ℝ} {x:BVSpace d}
    (hEq:u=ᶠ[𝓝 x]v) (a b:ℝ) (e:BVSpace d)
    (hT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError v a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hEq
  apply hT.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  congr 1
  apply setLIntegral_congr_fun measurableSet_ball
  intro y hy
  unfold stepError
  rw [hE (ball_subset_ball hr.2.le hy)]

/-- The actual complete strong-trace structure theorem for locally
integrable nonnegative data with finite global variation. The input
need not be in L1, as the maximal output often is not. -/
theorem actualBV_nonnegative_local_step_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤ u y) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤ b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let ν:Measure (BVSpace (n+1)):=μH[(n:ℝ)]
  have H(k:ℕ):∀ᵐ x ∂ν,x∈ball (0:BVSpace (n+1)) ((k:ℝ)+1)→∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤ b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
    obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:BVSpace (n+1)) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨P,_⟩:=actualBV_compact_cutoff hu G hφ hK
    have hI:=compact_cutoff_integrable hu hφ.continuous hK
    filter_upwards [actualBV_nonnegative_step_ae hn (hφ.continuous.measurable.mul hm) hI
      (fun y=>mul_nonneg (hRange y).1 (hN y)) P] with x hx hxB
    obtain ⟨a,b,e,he,hab,hT⟩:=hx
    have hEq:(fun y=>φ y*u y)=ᶠ[𝓝 x]u:=by
      filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
      rw [hOne y (ball_subset_closedBall hy),one_mul]
    exact ⟨a,b,e,he,hab,actual_step_error_eventuallyEq hEq a b e hT⟩
  filter_upwards [ae_all_iff.mpr H] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt (‖x‖)
  exact hx k (by rw [mem_ball,dist_zero_right];linarith)

end
end R136

end

/-! ## R136.BVNormalizedPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
lemma normalizedBV_polar_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x e:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,‖(rescalePolarGradient hu G x hr zero_lt_one 0).polar y-e‖ ∂(rescalePolarGradient hu G x hr zero_lt_one 0).mass)=
      (r/r^d)*(∫ y in ball x (r*s),‖G.polar y-e‖ ∂G.mass):=by
  let T:=rescaleHomeo x r hr.ne'
  let H:=rescalePolarGradient hu G x hr zero_lt_one 0
  let F:=fun y:BVSpace d=>‖G.polar y-e‖
  rw [←integral_indicator measurableSet_ball]
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂
    ((ENNReal.ofReal (r/(r^d*1))) • Measure.map T.symm G.mass))=_
  rw [mul_one,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity:r/r^d≥0)]
  congr 1
  have hMap:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv
    ((ball (0:BVSpace d) s).indicator (fun y=>F (T y)))
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂Measure.map T.symm.toMeasurableEquiv G.mass)=_
  rw [hMap,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ball (0:BVSpace d) s).indicator (fun y=>F (T y)) (T.symm y)=(ball x (r*s)).indicator F y
  have hEq:T.symm y∈ball (0:BVSpace d) s↔y∈ball x (r*s):=by
    have Himg:T '' ball (0:BVSpace d) s=ball x (r*s):=by
      unfold T
      rw [rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero]
    rw [←Himg]
    exact ⟨fun h=>⟨T.symm y,h,T.apply_symm_apply y⟩,fun ⟨z,hz,hEq⟩=>by rwa [←hEq,T.symm_apply_apply]⟩
  by_cases hy:y∈ball x (r*s)
  · rw [indicator_of_mem hy,indicator_of_mem (hEq.mpr hy),T.apply_symm_apply]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (hEq.mp h))]


lemma normalizedBV_polar_error_seq {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x e:BVSpace (n+1))
    {r:ℕ→ℝ} (hr:∀ j,0< r j) (hrt:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0< s)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    {C:ℝ} (hC:0< C)
    (hUpper:∀ j,(G.mass (closedBall x (r j*s))).toReal≤ C*(r j*s)^n)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) s,
      ‖(rescalePolarGradient hu G x (hr j) zero_lt_one 0).polar y-e‖
      ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass) atTop (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hT:Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
    simpa using hrt.mul_const s
  let Q:=fun j=>((∫⁻ y in closedBall x (r j*s),ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x (r j*s))).toReal
  have hQT:Tendsto Q atTop (𝓝 0):=by
    have H:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hRatio.comp hT)
    simpa [Q,Function.comp_def] using H
  have hEq(j:ℕ):Q j*(G.mass (closedBall x (r j*s))).toReal=
      ∫ y in closedBall x (r j*s),‖G.polar y-e‖ ∂G.mass:=by
    unfold Q
    rw [ENNReal.toReal_div,div_mul_cancel₀ _ (ENNReal.toReal_pos (hMass _ (mul_pos (hr j) hs)).ne' (measure_ne_top _ _)).ne',
      ←ofReal_integral_eq_lintegral_ofReal (polar_error_integrable G e _) (Eventually.of_forall fun _=>norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h:=fun j=>C*s^n*Q j) (by simpa using (tendsto_const_nhds (x:=C*s^n)).mul hQT)
    (fun _=>integral_nonneg fun _=>norm_nonneg _)
  intro j
  change (∫ y in ball (0:BVSpace (n+1)) s,‖(rescalePolarGradient hu G x (hr j) zero_lt_one 0).polar y-e‖ ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass)≤ C*s^n*Q j
  rw [normalizedBV_polar_error hu G x e (hr j) s]
  have hU:(∫ y in ball x (r j*s),‖G.polar y-e‖ ∂G.mass)≤
      (∫ y in closedBall x (r j*s),‖G.polar y-e‖ ∂G.mass):=
    setIntegral_mono_set (polar_error_integrable G e _) (Eventually.of_forall fun _=>norm_nonneg _)
      (Eventually.of_forall ball_subset_closedBall)
  have hR0:0≤ r j/(r j)^(n+1):=div_nonneg (hr j).le (pow_nonneg (hr j).le _)
  refine (mul_le_mul_of_nonneg_left hU hR0).trans ?_
  rw [←hEq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hUpper j) ENNReal.toReal_nonneg) hR0).trans_eq ?_
  have hA:r j/(r j)^(n+1)*(r j*s)^n=s^n:=by
    rw [pow_succ,mul_pow]
    field_simp [(hr j).ne'] <;> ring
  calc
    _ = C*(r j/(r j)^(n+1)*(r j*s)^n)*Q j:=by ring
    _ = _:=by rw [hA]

end
end R136

end

/-! ## R136.BVStepScaling -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
lemma stepDatum_avg_rescale_s {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) {r s:ℝ} (hr:0< r) (hs:0< s):
    posBallAvg (stepError u a b x e) x (r*s)=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖)/volume (ball (0:BVSpace d) s):=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr hs (stepError u a b x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero] at H
  rw [←H]
  unfold posBallAvg
  congr 1
  simp_rw [stepDatum_rescale u x e _ a b hr]
  have hI:IntegrableOn (fun y:BVSpace d=>if y∈highHalf 0 e then b else a) (ball 0 s) volume:=by
    let μ:=volume.restrict (ball (0:BVSpace d) s)
    letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integrable_const (|a|+|b|)).mono'
      ((measurable_const.ite (measurableSet_highHalf 0 e) measurable_const).aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro y
    change ‖(if y∈highHalf (0:BVSpace d) e then b else a)‖≤|a|+|b|
    by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,Real.norm_eq_abs,abs_nonneg]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 s).sub hI).norm
    (Eventually.of_forall fun _=>norm_nonneg _)


lemma stepDatum_L1_seq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) (hT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀j,0< r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0< s):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-
      (if y∈highHalf 0 e then b else a)‖) atTop (𝓝 0):=by
  let V:=volume (ball (0:BVSpace d) s)
  have hV:0< V:=measure_ball_pos volume _ hs
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hR':Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using hR.mul_const s,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
  have H:=((ENNReal.continuous_mul_const (a:=V) hVt).continuousAt.tendsto.comp (hT.comp hR'))
  have hF:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,
    ‖u (rescaleHomeo x (r j) (hr j).ne' y)-(if y∈highHalf 0 e then b else a)‖)) atTop (𝓝 0):=by
    have HE(j:ℕ):posBallAvg (stepError u a b x e) x (r j*s)*V=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-
        (if y∈highHalf 0 e then b else a)‖):=by
      rw [stepDatum_avg_rescale_s hu x e a b (hr j) hs]
      exact ENNReal.div_mul_cancel hV.ne' hVt
    simpa only [zero_mul] using H.congr HE
  have HT:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_zero] using HT

end
end R136

end

/-! ## R136.BVProjectionNull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def shrinkingCutoff {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (j:ℕ):BVSpace n→ℝ:=
  Classical.choose (compact_smooth_cutoff hK (isOpen_thickening (δ:=1/((j:ℝ)+1)) (E:=K))
    (self_subset_thickening (by positivity) K))

lemma shrinkingCutoff_spec {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (j:ℕ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (shrinkingCutoff K hK j) ∧
      HasCompactSupport (shrinkingCutoff K hK j) ∧
      tsupport (shrinkingCutoff K hK j)⊆thickening (1/((j:ℝ)+1)) K ∧
      (∀ x,0 ≤ shrinkingCutoff K hK j x ∧ shrinkingCutoff K hK j x ≤ 1) ∧
      (∀ x∈K,shrinkingCutoff K hK j x=1):=by
  unfold shrinkingCutoff
  exact Classical.choose_spec (compact_smooth_cutoff hK (isOpen_thickening (δ:=1/((j:ℝ)+1)) (E:=K))
    (self_subset_thickening (by positivity) K))

lemma shrinkingCutoff_tendsto {n:ℕ} (K:Set (BVSpace n)) (hK:IsCompact K) (x:BVSpace n):
    Tendsto (fun j:ℕ=>shrinkingCutoff K hK j x) atTop (𝓝 (K.indicator (fun _=>1) x)):=by
  by_cases h:x∈K
  · rw [indicator_of_mem h]
    exact tendsto_const_nhds.congr (fun j=>((shrinkingCutoff_spec K hK j).2.2.2.2 x h).symm)
  · rw [indicator_of_notMem h]
    have hN:Kᶜ∈𝓝 x:=hK.isClosed.isOpen_compl.mem_nhds h
    obtain ⟨r,hr,hrK⟩:=Metric.mem_nhds_iff.mp hN
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hr)] with j hj
    have hz:x∉thickening (1/((j:ℝ)+1)) K:=by
      intro hk
      rcases mem_thickening_iff.mp hk with ⟨y,hy,hxy⟩
      exact hrK (by rw [mem_ball,dist_comm];exact hxy.trans hj) hy
    exact (image_eq_zero_of_notMem_tsupport (fun h=>hz ((shrinkingCutoff_spec K hK j).2.2.1 h))).symm

lemma test_proj_derivative {n:ℕ} (i:Fin (n+1)) (φ:BVSpace (n+1)→ℝ) (χ:BVSpace n→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hχ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) χ)
    (x:BVSpace (n+1)):
    fderiv ℝ (fun x=>χ (dropCoord i x)*φ x) x (EuclideanSpace.single i 1)=
      χ (dropCoord i x)*fderiv ℝ φ x (EuclideanSpace.single i 1):=by
  have H:=((hχ.differentiable (by norm_num) (dropCoord i x)).hasFDerivAt.comp x (dropCoord i).hasFDerivAt).mul
    ((hφ.differentiable (by norm_num) x).hasFDerivAt)
  have he : (fun y => χ (dropCoord i y)*φ y) = (χ ∘ dropCoord i) * φ := by
    funext y; simp only [Pi.mul_apply,Function.comp_apply]
  rw [he,H.fderiv]
  simp [dropCoord_basis_zero,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_comm]

/-- The directional derivative vanishes on the full cylinder over a
transverse compact Lebesgue-null set. This is a true distributional proof
using smooth transverse cutoffs and dominated convergence. -/
theorem actualBV_directional_projection_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (i:Fin (n+1))
    (K:Set (BVSpace n)) (hK:IsCompact K) (h0:volume K=0):
    ∀ᵐ x ∂G.mass.restrict (dropCoord i ⁻¹' K),G.polar x i=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let v:=EuclideanSpace.single i (1:ℝ)
  let A:=dropCoord i ⁻¹' K
  have hA:MeasurableSet A:=(dropCoord i).continuous.measurable hK.measurableSet
  have hAv:volume A=0:=dropCoord_null_preimage i hK.measurableSet h0
  let χ:=shrinkingCutoff K hK
  have hSm(j:ℕ):ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (χ j):=(shrinkingCutoff_spec K hK j).1
  have hBd(j:ℕ)(x:BVSpace n):0 ≤ χ j x ∧ χ j x ≤ 1:=(shrinkingCutoff_spec K hK j).2.2.2.1 x
  have hPt(x:BVSpace (n+1)):Tendsto (fun j:ℕ=>χ j (dropCoord i x)) atTop (𝓝 (A.indicator (fun _=>1) x)):=by
    exact shrinkingCutoff_tendsto K hK (dropCoord i x)
  have hInner(x:BVSpace (n+1)):@inner ℝ _ _ (G.polar x) v=G.polar x i:=by
    simp [v,EuclideanSpace.inner_single_right]
  have hI:Integrable (fun x=>@inner ℝ _ _ (G.polar x) v) G.mass:=polar_inner_integrable G v
  have hTest(φ:BVSpace (n+1)→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hφK:HasCompactSupport φ):
      (∫ x in A,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)=0:=by
    let a:=fun x=>u x*fderiv ℝ φ x v
    let b:=fun x=>φ x*@inner ℝ _ _ (G.polar x) v
    have ha:Integrable a volume:=local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK v
    have hb:Integrable b G.mass:=polar_test_integrable G φ hφ.continuous hφK v
    have hAct(j:ℕ):-(∫ x,χ j (dropCoord i x)*a x)=∫ x,χ j (dropCoord i x)*b x ∂G.mass:=by
      have hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun x=>χ j (dropCoord i x)*φ x):=((hSm j).comp (dropCoord i).contDiff).mul hφ
      have hCk:HasCompactSupport (fun x=>χ j (dropCoord i x)*φ x):=hφK.mul_left
      have H:=G.ibp _ hC hCk (subset_univ _) v
      have HD(x:BVSpace (n+1)):fderiv ℝ (fun x=>χ j (dropCoord i x)*φ x) x v=
          χ j (dropCoord i x)*fderiv ℝ φ x v:=test_proj_derivative i φ (χ j) hφ (hSm j) x
      change -(∫ x,u x*fderiv ℝ (fun x=>χ j (dropCoord i x)*φ x) x v)=
        ∫ x,(χ j (dropCoord i x)*φ x)*@inner ℝ _ _ (G.polar x) v ∂G.mass at H
      simp_rw [HD,mul_left_comm (u _),mul_assoc] at H
      exact H
    have hBt(j:ℕ)(x:BVSpace (n+1)):‖χ j (dropCoord i x)‖ ≤ 1:=by
      rw [Real.norm_of_nonneg (hBd j _).1];exact (hBd j _).2
    have hLimA:Tendsto (fun j:ℕ=>∫ x,χ j (dropCoord i x)*a x) atTop (𝓝 0):=by
      rw [←integral_zero (α:=BVSpace (n+1)) (μ:=volume) (G:=ℝ)]
      apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖a x‖)
      · exact Eventually.of_forall (fun j=>((hSm j).continuous.comp (dropCoord i).continuous).aestronglyMeasurable.mul ha.aestronglyMeasurable)
      · exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
          rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hBt j x) (norm_nonneg _)).trans_eq (one_mul _)))
      · exact ha.norm
      · rw [ae_iff]
        have H:∀ x∉A,Tendsto (fun j:ℕ=>χ j (dropCoord i x)*a x) atTop (𝓝 (0:ℝ)):=by
          intro x hx
          have h:=hPt x
          rw [indicator_of_notMem hx] at h
          simpa using h.mul_const (a x)
        exact measure_mono_null (fun x hx=>by by_contra hn;exact hx (H x hn)) hAv
    have hLimB:Tendsto (fun j:ℕ=>∫ x,χ j (dropCoord i x)*b x ∂G.mass) atTop (𝓝 (∫ x in A,b x ∂G.mass)):=by
      rw [←integral_indicator hA]
      apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖b x‖)
      · exact Eventually.of_forall (fun j=>((hSm j).continuous.comp (dropCoord i).continuous).aestronglyMeasurable.mul hb.aestronglyMeasurable)
      · exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
          rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hBt j x) (norm_nonneg _)).trans_eq (one_mul _)))
      · exact hb.norm
      · apply Eventually.of_forall
        intro x
        have H: A.indicator (fun _=>(1:ℝ)) x*b x=A.indicator b x:=by
          by_cases hx:x∈A <;> simp [indicator_of_mem,indicator_of_notMem,hx]
        simpa only [H] using (hPt x).mul_const (b x)
    have H:=hLimA.neg
    simp_rw [hAct,neg_zero] at H
    exact (tendsto_nhds_unique hLimB H)
  have hz:=ae_eq_zero_of_integral_contDiff_smul_eq_zero (hI.integrableOn (s:=A)).locallyIntegrable
    (fun φ hφ hK=>hTest φ hφ hK)
  filter_upwards [hz] with x hx
  rwa [hInner] at hx

end
end R136

end

/-! ## R136.BVHausdorffAC -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual variation is absolutely continuous with respect to codimension-one
Hausdorff measure, proved without invoking any BV structure theorem. -/
theorem actualBV_mass_ac_hausdorff {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):G.mass≪μH[(n:ℝ)]:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  intro A hA
  let B:=toMeasurable (μH[(n:ℝ)]) A
  have hB:MeasurableSet B:=measurableSet_toMeasurable _ _
  have hB0:μH[(n:ℝ)] B=0:=by rw [measure_toMeasurable,hA]
  suffices h0:G.mass B=0 from measure_mono_null (subset_toMeasurable _ _) h0
  by_contra h
  obtain ⟨K,hKB,hK,hKG⟩:=hB.exists_lt_isCompact (zero_lt_iff.mpr h)
  have hKH:μH[(n:ℝ)] K=0:=measure_mono_null hKB hB0
  have hCoord(i:Fin (n+1)):∀ᵐ x ∂G.mass.restrict K,G.polar x i=0:=by
    let S:=dropCoord i '' K
    have hS:IsCompact S:=hK.image (dropCoord i).continuous
    have hS0:volume S=0:=dropCoord_Hausdorff_null i hKH
    have H:=actualBV_directional_projection_null hu G i S hS hS0
    have hsub:K⊆dropCoord i ⁻¹' S:=fun x hx=>Set.mem_image_of_mem _ hx
    exact ae_mono (Measure.restrict_mono hsub (le_refl _)) H
  have hAll:∀ᵐ x ∂G.mass.restrict K,∀ i:Fin (n+1),G.polar x i=0:=
    ae_all_iff.mpr hCoord
  have H:∀ᵐ x ∂G.mass.restrict K,G.polar x=0:=hAll.mono (fun x hx=>by ext i;exact hx i)
  letI:NeBot (ae (G.mass.restrict K)):=measure_restrict_neBot G.mass hKG
  obtain ⟨x,hx,hxu⟩:=(H.and (ae_restrict_of_ae G.polar_unit)).exists
  rw [hx,norm_zero] at hxu
  norm_num at hxu

end
end R136

end

/-! ## R136.BVContinuityDensity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma normalizedBV_mass_real_ball {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    {r:ℝ} (hr:0< r) (s:ℝ):
    ((rescalePolarGradient hu G x hr zero_lt_one 0).mass (ball 0 s)).toReal=
      (G.mass (ball x (r*s))).toReal/r^n:=by
  rw [rescalePolarGradient_mass hu G x hr zero_lt_one 0 measurableSet_ball,rescaleHomeo_ball_image x 0 hr s,
    rescaleHomeo_apply,smul_zero,add_zero,mul_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [pow_succ]
  field_simp [hr.ne'] <;> ring

/-- At a strongly continuous BV point satisfying actual reduced orientation
and finite upper codimension-one density, the variation has density zero.
Thus strong continuity is incompatible with genuine jump mass. -/
theorem strong_continuity_density_zero {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x e:BVSpace (n+1))
    (he:‖e‖=1) (L:ℝ) (hL:strongApproxValue u x L)
    {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>(G.mass (ball x r)).toReal/r^n
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>(show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono fun r hr=>hb.trans_le (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le _)))
  have hN':∀ s:ℝ,0< s→∃r:ℝ,0< r ∧ r< s ∧ ε≤ F r:=by
    intro s hs
    have hS:Ioo 0 s∈𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn
    exact hN (Filter.mem_of_superset hS fun r hr=>by
      change ¬ ε ≤ F r
      exact not_le_of_gt (hn r hr.1 hr.2))
  choose r hr hSmall hBad using fun j:ℕ=>hN' (min (ρ/5) (1/((j:ℝ)+1))) (lt_min (by positivity) (by positivity))
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hr j).le)
    (fun j=>(hSmall j).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hStep:Tendsto (fun r:ℝ=>posBallAvg (stepError u L L x e) x r) (𝓝[>] 0) (𝓝 0):=by
    have hEq:stepError u L L x e=(fun y=>ENNReal.ofReal |u y-L|):=by funext y;simp [stepError]
    rw [hEq];exact hL
  have hL1:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 2,‖V j y-L‖) atTop (𝓝 0):=by
    simpa [V,rescaleDatum] using stepDatum_L1_seq hu x e L L hStep r hr hR (by norm_num:0<(2:ℝ))
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hUpper'(j:ℕ):(G.mass (closedBall x (r j*2))).toReal≤(C*2^n)*(r j*2)^n:=by
    have H:=measure_mono (μ:=G.mass) (show closedBall x (r j*2)⊆ball x (r j*4) from closedBall_subset_ball (by linarith [hr j]))
    have hU: G.mass (ball x (r j*4))≤ ENNReal.ofReal C*(ENNReal.ofReal (r j*4))^n:=
      hUpper _ (mul_pos (hr j) (by norm_num)) (by linarith [(hSmall j).trans_le (min_le_left _ _)])
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (H.trans hU)).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg (hr j).le (by norm_num:0≤(4:ℝ)))]
    rw [mul_pow,mul_pow,show (4:ℝ)^n=2^n*2^n by rw [←mul_pow];norm_num]
    ring
  have hErr:=normalizedBV_polar_error_seq hu G x e hr hR (by norm_num:0<(2:ℝ)) hMass
    (show 0< C*2^n by positivity) hUpper' hRatio
  obtain ⟨φ,hφ,hK,hSupp,hPos,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
    isOpen_ball (closedBall_subset_ball (by norm_num: (1:ℝ)<2))
  have hM(j:ℕ):ε≤((P j).mass (ball 0 1)).toReal:=by
    unfold P;rw [normalizedBV_mass_real_ball hu G x (hr j),mul_one];exact hBad j
  have H:=axialDistribution_positive_test P hVL measurableSet_ball measurableSet_ball
    (ball_subset_ball (by norm_num: (1:ℝ)≤2))
    (localIntegrable_ball (locallyIntegrable_const L) 0 2) (fun j=>localIntegrable_ball (hVL j) 0 2)
    hL1 e he hErr hM φ hφ hK hSupp (fun y=>(hPos y).1) (fun y hy=>(hOne y (ball_subset_closedBall hy)).ge)
  have hZ:(∫ y,L*fderiv ℝ φ y e)=0:=by rw [integral_const_mul,integral_test_deriv_zero φ hφ hK e,mul_zero]
  rw [hZ,neg_zero] at H
  exact (not_le_of_gt hε) H

/-- Actual variation at Hausdorff-typical continuity points has upper
codimension-one density zero; the orientation comes from variation
differentiation, while finite upper density comes from H^n-a.e. bounds
and absolute continuity of variation with respect to H^n. -/
theorem actualBV_continuity_density_zero_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass,x∈strongContinuityLocus u→
      Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G,
    (actualBV_mass_ac_hausdorff hu G).ae_le (hausdorff_ae_finite_upper_density G.mass n)] with x hx hRatio hD hL
  obtain ⟨he,hM,_,_,_⟩:=hx
  obtain ⟨C,hC,ρ,hρ,hU⟩:=hD
  obtain ⟨L,hL⟩:=hL
  exact strong_continuity_density_zero hu G x _ he L hL hC hρ hU hM hRatio

end
end R136

end

/-! ## R136.BVZeroDensityNull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_ball_mass_lsc {d:ℕ} (μ:Measure (BVSpace d)) (r:ℝ):
    LowerSemicontinuous (fun x:BVSpace d=>μ (ball x r)):=by
  intro x c hc
  let q:=fun k:ℕ=>r-1/((k:ℝ)+1)
  have hQ:Monotone q:=by
    intro i j hij
    unfold q
    have H: (i:ℝ)+1≤(j:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hij 1
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) H) _
  have hUnion:(⋃ k,ball x (q k))=ball x r:=by
    ext y
    constructor
    · intro hy;obtain ⟨k,hk⟩:=mem_iUnion.mp hy
      exact ball_subset_ball (sub_le_self _ (by positivity)) hk
    · intro hy
      have hy':dist y x< r:=hy
      obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hy')
      exact mem_iUnion.mpr ⟨k,show dist y x< q k from by unfold q;linarith⟩
  have hM:Monotone (fun k=>ball x (q k)):=fun i j hij=>ball_subset_ball (hQ hij)
  change c<μ (ball x r) at hc
  rw [←hUnion,hM.measure_iUnion] at hc
  obtain ⟨k,hk⟩:=lt_iSup_iff.mp hc
  have hε:0< r-q k:=by unfold q;linarith [show (0:ℝ)<1/((k:ℝ)+1) by positivity]
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  refine hk.trans_le (measure_mono fun z hz=>?_ )
  change dist z y< r
  have H:=dist_triangle z x y
  rw [dist_comm x y] at H
  linarith [show dist z x< q k from hz,show dist y x< r-q k from hy]

def smallDensitySet {d:ℕ} (μ:Measure (BVSpace d)) (n:ℕ) (a R:ℝ):Set (BVSpace d):=
  {x|∀ r:ℝ,0 < r → r < R → μ (ball x r)≤ ENNReal.ofReal a*(ENNReal.ofReal r)^n}

lemma smallDensitySet_closed {d:ℕ} (μ:Measure (BVSpace d)) (n:ℕ) (a R:ℝ):
    IsClosed (smallDensitySet μ n a R):=by
  have H:smallDensitySet μ n a R=⋂ r:{r:ℝ//0< r ∧ r< R},
    {x:BVSpace d|μ (ball x r.1)≤ ENNReal.ofReal a*(ENNReal.ofReal r.1)^n}:=by
    ext x
    simp only [smallDensitySet,mem_setOf_eq,mem_iInter,Subtype.forall]
    constructor
    · intro h r hr;exact h r hr.1 hr.2
    · intro h r hr hR;exact h r ⟨hr,hR⟩
  rw [H]
  exact isClosed_iInter (fun r=>(actual_ball_mass_lsc μ r.1).isClosed_preimage _)

lemma smallDensitySet_measure_bound {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (n:ℕ) {a R:ℝ} (ha:0< a) (hR:0< R):
    μ.restrict (smallDensitySet μ n a R)≤ ENNReal.ofReal (a*2^n) • μH[(n:ℝ)]:=by
  let T:=smallDensitySet μ n a R
  let C:=ENNReal.ofReal (a*2^n)
  have hC:0< C:=ENNReal.ofReal_pos.mpr (by positivity)
  have hCt:C≠⊤:=ENNReal.ofReal_ne_top
  let ν:=C⁻¹ • μ.restrict T
  have hν:ν≤μH[(n:ℝ)]:=by
    apply le_hausdorffMeasure (n:ℝ) ν (ENNReal.ofReal (R/8)) (ENNReal.ofReal_pos.mpr (by positivity))
    intro S hS
    have hSm:MeasurableSet T:=(smallDensitySet_closed μ n a R).measurableSet
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hSm]
    by_cases hST:(S∩T).Nonempty
    · obtain ⟨x,hxS,hxT⟩:=hST
      have hDt:Metric.ediam S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
      let D:= (Metric.ediam S).toReal
      have hDs:0≤ D:=ENNReal.toReal_nonneg
      have hDb:D≤ R/8:=ENNReal.toReal_le_of_le_ofReal (by positivity) hS
      let r:=fun k:ℕ=>2*D+R/(4*((k:ℝ)+1))
      have hr(k:ℕ):0< r k:=by unfold r;positivity
      have hrR(k:ℕ):r k< R:=by
        have H:R/(4*((k:ℝ)+1))≤ R/4:=div_le_div_of_nonneg_left hR.le (by norm_num:0<(4:ℝ)) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
        unfold r; linarith
      have hSub(k:ℕ):S∩T⊆ball x (r k):=by
        intro y hy
        change dist y x< r k
        have H:=dist_le_diam_of_mem' hDt hy.1 hxS
        change dist y x≤ D at H
        unfold r
        linarith [show 0< R/(4*((k:ℝ)+1)) by positivity]
      have H(k:ℕ):μ (S∩T)≤ ENNReal.ofReal a*(ENNReal.ofReal (r k))^n:=
        (measure_mono (hSub k)).trans (hxT _ (hr k) (hrR k))
      have hT:Tendsto r atTop (𝓝 (2*D)):=by
        have HE:r=(fun k:ℕ=>2*D+(R/4)*(1/((k:ℝ)+1))):=by funext k;unfold r;field_simp [show (k:ℝ)+1≠0 by positivity]
        rw [HE]
        simpa using (tendsto_const_nhds (x:=2*D)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R/4))
      have hB:Tendsto (fun k=>ENNReal.ofReal a*(ENNReal.ofReal (r k))^n) atTop
        (𝓝 (ENNReal.ofReal a*(ENNReal.ofReal (2*D))^n)):=by
        have H: Tendsto (fun k=>ENNReal.ofReal (r k)) atTop (𝓝 (ENNReal.ofReal (2*D))):=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
        exact ((ENNReal.continuous_const_mul (a:=ENNReal.ofReal a) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
          ((ENNReal.continuous_pow n).continuousAt.tendsto.comp H))
      have HH:=ge_of_tendsto' hB H
      refine (mul_le_mul_right HH _).trans ?_
      rw [ENNReal.rpow_natCast,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_toReal hDt,mul_pow,←mul_assoc]
      have hCE:C=ENNReal.ofReal a*(ENNReal.ofReal 2)^n:=by unfold C;rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow (by norm_num)]
      calc
        _ = C⁻¹ * ((ENNReal.ofReal a*ENNReal.ofReal 2^n)*Metric.ediam S^n):=by ac_rfl
        _ = Metric.ediam S^n:=by rw [←hCE,←mul_assoc,ENNReal.inv_mul_cancel hC.ne' hCt,one_mul]
        _ ≤ _:=le_rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp hST,measure_empty,mul_zero]
      exact zero_le
  have hEq:μ.restrict T=C • ν:=by
    unfold ν
    rw [smul_smul,ENNReal.mul_inv_cancel hC.ne' hCt,one_smul]
  rw [hEq]
  intro S;rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul];exact mul_le_mul_right (hν S) _

/-- The zero upper density set of any finite measure is null on each
finite codimension-Hausdorff-measure set. -/
theorem zero_density_finite_hausdorff_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    {S:Set (BVSpace d)} (hS:μH[(n:ℝ)] S<⊤)
    (hD:∀ᵐ x ∂μ,x∈S→Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0)):
    μ S=0:=by
  let a:=fun k:ℕ=>1/((k:ℝ)+1)
  have ha(k:ℕ):0< a k:=by unfold a;positivity
  let T:=fun k j:ℕ=>smallDensitySet μ n (a k) (a j)
  have hTm(k j:ℕ):MeasurableSet (T k j):=(smallDensitySet_closed μ n (a k) (a j)).measurableSet
  have hA(k:ℕ):∀ᵐ x ∂μ,x∈S→x∈⋃j,T k j:=by
    filter_upwards [hD] with x hx hS'
    have h:=hx hS'
    obtain ⟨ε,hε,hB⟩:=Metric.mem_nhdsWithin_iff.mp (h.eventually (Iio_mem_nhds (ha k)))
    obtain ⟨j,hj⟩:=exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨j,?_⟩
    intro r hr hrj
    have H:(μ (ball x r)).toReal/r^n< a k:=hB ⟨by simpa [Real.dist_eq,abs_of_pos hr] using hrj.trans hj,hr⟩
    have H':(μ (ball x r)).toReal≤ a k*r^n:=le_of_lt ((div_lt_iff₀ (pow_pos hr n)).mp H)
    rw [←ENNReal.ofReal_pow hr.le,←ENNReal.ofReal_mul (ha k).le,←ENNReal.ofReal_toReal (measure_ne_top μ (ball x r))]
    exact ENNReal.ofReal_le_ofReal H'
  have hB(k:ℕ):μ S≤ ENNReal.ofReal (a k*2^n)*μH[(n:ℝ)] S:=by
    have hEq:μ S≤μ (⋃j,S∩T k j):=measure_mono_ae ((hA k).mono fun x hx hxs=>by
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hx hxs);exact mem_iUnion.mpr ⟨j,hxs,hj⟩)
    have hMon:Monotone (fun j=>S∩T k j):=by
      intro i j hij x hx
      refine ⟨hx.1,?_⟩
      intro r hr hr'
      apply hx.2 r hr
      refine hr'.trans_le ?_
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    refine hEq.trans ?_
    rw [hMon.measure_iUnion]
    refine iSup_le fun j=>?_
    have H:=smallDensitySet_measure_bound μ n (ha k) (ha j)
    have HH:=H S
    rw [Measure.restrict_apply' (hTm k j),Measure.smul_apply,smul_eq_mul] at HH
    exact HH
  have HT:Tendsto (fun k=>ENNReal.ofReal (a k*2^n)*μH[(n:ℝ)] S) atTop (𝓝 0):=by
    have H:Tendsto (fun k=>a k*2^n) atTop (𝓝 0):=by simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((2:ℝ)^n)
    simpa [Function.comp_def] using ((ENNReal.continuous_mul_const (a:=μH[(n:ℝ)] S) hS.ne).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp H))
  exact le_antisymm (ge_of_tendsto' HT hB) (zero_le)

theorem actualBV_continuity_finite_hausdorff_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {S:Set (BVSpace (n+1))}
    (hS:μH[(n:ℝ)] S<⊤) (hSub:S⊆strongContinuityLocus u):G.mass S=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact zero_density_finite_hausdorff_null G.mass n hS ((actualBV_continuity_density_zero_ae hu G).mono
    fun _ hx hy=>hx (hSub hy))

end
end R136

end

/-! ## R136.BVStepTraceTail -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def stepTail {d:ℕ} (u:BVSpace d→ℝ) (x e:BVSpace d) (a b δ r:ℝ):Set (BVSpace d):=
  {y|y∈ball x r ∧ δ≤|u y-(if y∈highHalf x e then b else a)|}

lemma stepTail_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (x e:BVSpace d)
    (a b:ℝ) {r δ:ℝ} (hr:0< r) (hδ:0<δ):
    volume (stepTail u x e a b δ r)/volume (ball x r)≤
      posBallAvg (stepError u a b x e) x r/ENNReal.ofReal δ:=by
  let E:=stepError u a b x e
  let η:=ENNReal.ofReal δ
  let B:=ball x r
  have hE:Measurable E:=stepError_measurable hm a b x e
  have hη:0<η:=ENNReal.ofReal_pos.mpr hδ
  have hηt:η≠⊤:=ENNReal.ofReal_ne_top
  have hTail:=mul_meas_ge_le_lintegral (μ:=volume.restrict B) hE η
  rw [Measure.restrict_apply (measurableSet_le measurable_const hE),inter_comm] at hTail
  have hEq:{y:BVSpace d|η≤ E y}={y|δ≤|u y-(if y∈highHalf x e then b else a)|}:=by
    ext y
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [hEq] at hTail
  have hT:volume (stepTail u x e a b δ r)≤(∫⁻ y in B,E y)/η:=
    (ENNReal.le_div_iff_mul_le (Or.inl hη.ne') (Or.inl hηt)).mpr (by
      have he : stepTail u x e a b δ r = B ∩ {y | δ≤|u y-(if y∈highHalf x e then b else a)|} := by
        ext y; simp only [stepTail,B,mem_setOf_eq,mem_inter_iff]
      rw [he]
      simpa only [mul_comm] using hTail)
  calc
    _≤((∫⁻ y in B,E y)/η)/volume B:=ENNReal.div_le_div_right hT _
    _=posBallAvg E x r/η:=by unfold posBallAvg B; simp only [div_eq_mul_inv];ac_rfl

lemma stepTail_tends_zero {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (x e:BVSpace d)
    (a b:ℝ) {δ:ℝ} (hδ:0<δ)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>volume (stepTail u x e a b δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  have hη:ENNReal.ofReal δ≠0:=(ENNReal.ofReal_pos.mpr hδ).ne'
  have HT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r/ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0):=
    by simpa using ENNReal.Tendsto.div_const hE (Or.inr hη)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact stepTail_bound hm x e a b hr hδ

lemma step_trace_nonneg {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (hn:∀ y,0≤ u y) (x e:BVSpace d) (he:‖e‖=1)
    {a b:ℝ} (hab:a≤ b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    0≤ a:=by
  by_contra! hA
  let δ:ℝ:= -a
  have hδ:0<δ:=neg_pos.mpr hA
  let C:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hC:0< C:=ENNReal.ofReal_pos.mpr (by positivity)
  have HT:=stepTail_tends_zero hm x e a b hδ hE
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),C≤ volume (stepTail u x e a b δ r)/volume (ball x r):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold C
    rw [←subball_volume_ratio x (x-(r/2)•e) hr]
    apply ENNReal.div_le_div_right
    apply measure_mono
    intro y hy
    have hB:=low_subball x e he hr hy
    refine ⟨hB.1,?_⟩
    rw [if_neg hB.2]
    exact (show δ≤ u y-a by unfold δ;linarith [hn y]).trans (le_abs_self _)
  exact (not_le_of_gt hC) (ge_of_tendsto HT H)

/-- Vanishing density of the error from a constant, together with an
actual L1 step tangent, forces both traces of that tangent to be equal
to the constant. -/
theorem constant_density_identifies_strong_trace {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (he:‖e‖=1) (a b p:ℝ)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hD:∀ δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ δ≤|u y-p|}/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    a=p ∧ b=p:=by
  let C:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hC:0< C:=ENNReal.ofReal_pos.mpr (by positivity)
  have hOne(side:Bool)(v:ℝ) (hv:v=(if side then b else a)):v=p:=by
    by_contra hV
    let δ:ℝ:=|v-p|/2
    have hδ:0<δ:=div_pos (abs_pos.mpr (sub_ne_zero.mpr hV)) (by norm_num)
    let A:=fun r=>stepTail u x e a b δ r
    let B:=fun r:ℝ=>{y:BVSpace d|y∈ball x r ∧ δ≤|u y-p|}
    have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
      simpa only [add_zero] using ((stepTail_tends_zero hm x e a b hδ hE).add (hD δ hδ))
    have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),C≤ volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let Q:=ball (x+(if side then (r/2) else -(r/2))•e) (r/4)
      have hQB:Q⊆ball x r:=by
        cases side
        · simpa [Q,sub_eq_add_neg,neg_smul] using (low_subball x e he hr).trans inter_subset_left
        · simpa [Q] using (high_subball x e he hr).trans inter_subset_left
      have hQV:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have hM(y:BVSpace d)(hy:y∈Q):(if y∈highHalf x e then b else a)=v:=by
        cases side
        · have HH:y∉highHalf x e:=(low_subball x e he hr (by simpa [Q,sub_eq_add_neg,neg_smul] using hy)).2
          simp [HH,hv]
        · have HH:y∈highHalf x e:=(high_subball x e he hr (by simpa [Q] using hy)).2
          simp [HH,hv]
      have hSub:Q⊆A r∪B r:=by
        intro y hy
        have hTri:|v-p|≤|u y-v|+|u y-p|:=by
          calc
            _=|(v-u y)+(u y-p)|:=congrArg abs (by ring)
            _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm v])
        by_cases H:δ≤|u y-p|
        · exact Or.inr ⟨hQB hy,H⟩
        · refine Or.inl ⟨hQB hy,?_⟩
          rw [hM y hy]
          unfold δ at *
          linarith [lt_of_not_ge H]
      rw [←hQV,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    exact (not_le_of_gt hC) (ge_of_tendsto HT H)
  exact ⟨hOne false a rfl,hOne true b rfl⟩

end
end R136

end

/-! ## R136.BoxStepFace -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def faceBoxLower {n:ℕ} (i:Fin (n+1)) : Fin (n+1)→ℝ:=fun j=>if j=i then 0 else -1
def faceBoxData {n:ℕ} (i:Fin (n+1)):BVSpace (n+1)→ℝ:=boxIndicator (faceBoxLower i) (fun _=>1)
def faceDisk {n:ℕ} (i:Fin (n+1)):Set (BVSpace (n+1)):={x|x i=0 ∧ ‖x‖<1/2}

lemma faceBoxData_BV {n:ℕ} (i:Fin (n+1)):ActualBV (faceBoxData i):=by
  apply actual_box_BV
  intro j
  unfold faceBoxLower
  split_ifs <;> norm_num
lemma faceBoxData_measurable {n:ℕ} (i:Fin (n+1)):Measurable (faceBoxData i):=boxIndicator_measurable _ _
lemma faceBoxData_nonneg {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)):0≤ faceBoxData i x:=bvBox_nonneg _ _ x

lemma faceDisk_high_iff {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    (y:BVSpace (n+1)):
    y∈highHalf x (EuclideanSpace.single i (1:ℝ))↔0< y i:=by
  change 0<@inner ℝ _ _ (y-x) (EuclideanSpace.single i (1:ℝ))↔0< y i
  simp [EuclideanSpace.inner_single_right,hx.1]

lemma faceBoxData_le_step {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    (y:BVSpace (n+1)):
    ENNReal.ofReal (faceBoxData i y)≤ stepData 0 1 x (EuclideanSpace.single i 1) y:=by
  have hS:=stepData_eq_ofReal (a:=0) (b:=1) (by norm_num) (by norm_num) x (EuclideanSpace.single i 1) y
  rw [ENNReal.ofReal_zero,ENNReal.ofReal_one] at hS
  rw [hS]
  apply ENNReal.ofReal_le_ofReal
  unfold faceBoxData boxIndicator
  by_cases hy:y∈bvBox (faceBoxLower i) (fun _=>1)
  · have hyi:0< y i:=by simpa [faceBoxLower] using (hy i).1
    rw [indicator_of_mem hy,if_pos ((faceDisk_high_iff i hx y).mpr hyi)]
  · rw [indicator_of_notMem hy]
    split_ifs <;> norm_num

lemma faceBoxData_local_step {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i)
    {y:BVSpace (n+1)} (hy:y∈ball x (1/2:ℝ)):
    faceBoxData i y=(if y∈highHalf x (EuclideanSpace.single i 1) then 1 else 0):=by
  have hY:‖y‖<1:=by
    have H:=norm_add_le (y-x) x
    rw [sub_add_cancel] at H
    have hD:‖y-x‖<1/2:=by simpa [mem_ball,dist_eq_norm] using hy
    linarith [hx.2]
  have hC(j:Fin (n+1)): |y j|<1:=(PiLp.norm_apply_le y j).trans_lt hY
  rw [faceDisk_high_iff i hx y]
  unfold faceBoxData boxIndicator
  by_cases hyi:0< y i
  · rw [if_pos hyi,indicator_of_mem]
    intro j
    have H:=abs_lt.mp (hC j)
    have hb: y j<(1:ℝ):=H.2
    refine ⟨?_,hb⟩
    by_cases hj:j=i
    · subst j
      simpa [faceBoxLower] using hyi
    · simpa [faceBoxLower,hj] using H.1
  · rw [if_neg hyi,indicator_of_notMem]
    intro h
    exact hyi (by simpa [faceBoxLower] using (h i).1)

lemma faceBoxData_step_model {n:ℕ} (i:Fin (n+1)) {x:BVSpace (n+1)} (hx:x∈faceDisk i):
    Tendsto (fun r:ℝ=>posBallAvg (stepError (faceBoxData i) 0 1 x (EuclideanSpace.single i 1)) x r)
      (𝓝[>] 0) (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<(1/2:ℝ) by norm_num)] with r hr
  symm
  unfold posBallAvg
  have hE: (∫⁻ y in ball x r,stepError (faceBoxData i) 0 1 x (EuclideanSpace.single i 1) y)=0:=by
    rw [←lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=x) (ε:=r))] with y hy
    unfold stepError
    rw [faceBoxData_local_step i hx (ball_subset_ball hr.2.le hy)]
    split_ifs <;> norm_num
  rw [hE,ENNReal.zero_div]

lemma faceBoxData_max_exact {n:ℕ} (i:Fin (n+1)) {α:ℝ} (hα:0≤α)
    {x:BVSpace (n+1)} (hx:x∈faceDisk i):
    posMax α (fun y=>ENNReal.ofReal (faceBoxData i y)) x=capRate α (EuclideanSpace.single i 1):=by
  let e:=EuclideanSpace.single i (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  apply le_antisymm
  · unfold posMax posApertureAvg
    apply iSup_le;intro r;apply iSup_le;intro z
    split_ifs with hz
    · refine (posBallAvg_mono z r (faceBoxData_le_step i hx)).trans ?_
      have H:=step_average_low_bound (0:ℝ≥0∞) 1 x x z e he hz.1 (by simp) hz.2
      simpa using H
    · exact bot_le
  · have H:=step_model_contact_lower hα (a:=0) (b:=1) (by norm_num) (by norm_num)
      (faceBoxData_measurable i) (faceBoxData_nonneg i) x e he (faceBoxData_step_model i hx)
    simpa using H

lemma faceDisk_volume_null {n:ℕ} (i:Fin (n+1)):volume (faceDisk i)=0:=by
  let e:=EuclideanSpace.single i (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  have H:=axial_hyperplane_null e he 0
  apply measure_mono_null _ H
  intro x hx
  change @inner ℝ _ _ e x=0
  rw [real_inner_comm]
  simpa [e,EuclideanSpace.inner_single_right] using hx.1

lemma faceDisk_Hausdorff_positive {n:ℕ} (i:Fin (n+1)):0<μH[(n:ℝ)] (faceDisk i):=by
  by_contra! h
  have h0:μH[(n:ℝ)] (faceDisk i)=0:=le_antisymm h (zero_le)
  have H:=dropCoord_Hausdorff_null i h0
  have hsub:ball (0:BVSpace n) (1/2:ℝ)⊆dropCoord i '' faceDisk i:=by
    intro z hz
    let y:=coordinateLine i (((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) z) 0
    have hyi:y i=0:=coordinateLine_same _ _ _
    have hyz:dropCoord i y=z:=by
      ext j
      unfold y
      rw [dropCoord_apply,coordinateLine_other]
      rfl
    have hyNorm:‖y‖=‖z‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succAbove]
      rw [hyi,norm_zero,zero_pow (by norm_num:2≠0),zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [←dropCoord_apply i y j,hyz]
    refine ⟨y,⟨hyi,?_⟩,hyz⟩
    rw [hyNorm]
    simpa only [mem_ball,dist_zero_right] using hz
  exact (measure_ball_pos volume (0:BVSpace n) (by norm_num:0<(1/2:ℝ))).ne'
    (measure_mono_null hsub H)

end
end R136

end

/-! ## R136.StepOscillation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma oscillation_tail_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (hu:LocallyIntegrable u volume)
    (x:BVSpace d) {r δ:ℝ} (hr:0< r) (hδ:0<δ):
    volume {y:BVSpace d|y∈ball x r ∧ δ≤|u y-realBallMean u x r|}/volume (ball x r)≤
      ENNReal.ofReal (ballMeanOscillation u x r)/ENNReal.ofReal δ:=by
  let E:=fun y=>ENNReal.ofReal |u y-realBallMean u x r|
  let a:=ENNReal.ofReal δ
  let B:=ball x r
  have hE:Measurable E:=(hm.sub measurable_const).abs.ennreal_ofReal
  have ha:0< a:=ENNReal.ofReal_pos.mpr hδ
  have hat:a≠⊤:=ENNReal.ofReal_ne_top
  have hV:volume B≠0:=(measure_ball_pos volume _ hr).ne'
  have hVt:volume B≠⊤:=measure_ball_lt_top.ne
  have hTail:=mul_meas_ge_le_lintegral (μ:=volume.restrict B) hE a
  rw [Measure.restrict_apply (measurableSet_le measurable_const hE),inter_comm] at hTail
  have hEq:{y:BVSpace d|a≤ E y}={y|δ≤|u y-realBallMean u x r|}:=by
    ext y
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [hEq] at hTail
  have hT:volume {y:BVSpace d|y∈B ∧ δ≤|u y-realBallMean u x r|}≤
      (∫⁻ y in B,E y)/a:=
    (ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl hat)).mpr (by
      have he : {y : BVSpace d | y∈B ∧ δ≤|u y-realBallMean u x r|} = B ∩ {y | δ≤|u y-realBallMean u x r|} := by
        ext y; simp only [mem_inter_iff,mem_setOf_eq]
      rw [he]
      simpa only [mul_comm] using hTail)
  have hO:posBallAvg E x r=ENNReal.ofReal (ballMeanOscillation u x r):=
    posBallAvg_real_local (local_abs_sub_integrable hu _) (fun _=>abs_nonneg _) x hr
  change volume {y:BVSpace d|y∈B ∧ δ≤|u y-realBallMean u x r|}/volume B≤_
  calc
    _≤((∫⁻ y in B,E y)/a)/volume B:=ENNReal.div_le_div_right hT _
    _=posBallAvg E x r/a:=by unfold posBallAvg B; simp only [div_eq_mul_inv];ac_rfl
    _=_:=by rw [hO]

/-- A genuine nonzero jump of the output traces at an actual step point
forces nonvanishing L¹ mean oscillation, via two subballs of relative
radius 1/4, actual weak tail estimates, and the exact trace-density result. -/
theorem actual_step_output_oscillation_not_zero {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ}
    (hα:0<α) (ha:0≤ a) (hab:a≤ b) {g:BVSpace d→ℝ} (hm:Measurable g)
    (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (x e:BVSpace d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hJump:actualMaxReal α g x< b):
    ¬Tendsto (ballMeanOscillation (actualMaxReal α g) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  intro hOsc
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  have hFin:M x≠⊤:=step_model_finite_value hα.le ha hab hm hg hn x e hE
  have hP:0≤ p:=ENNReal.toReal_nonneg
  have hb:0< b:=hP.trans_lt hJump
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hPb:M x< ENNReal.ofReal b:=by rw [hMx];exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr hJump
  let δ:ℝ:=(b-p)/8
  have hδ:0<δ:=by unfold δ;linarith only [hJump]
  let η:=ENNReal.ofReal δ
  have hη:0<η:=ENNReal.ofReal_pos.mpr hδ
  let c:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hc:0< c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hct:c≠⊤:=ENNReal.ofReal_ne_top
  have hc3:0< c/3:=ENNReal.div_pos hc.ne' (by norm_num)
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η< upperTraceBound (M x) (ENNReal.ofReal b) x e y}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ upperTraceBound (M x) (ENNReal.ofReal b) x e y+η< M y}
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=
    step_lower_trace_density hα.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=
    step_upper_trace_density hd hα ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have hOsc':Tendsto (fun r=>ENNReal.ofReal (ballMeanOscillation U x r)/η) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [div_eq_mul_inv,zero_mul,Function.comp_def,ENNReal.ofReal_zero,U] using ((ENNReal.continuous_mul_const (a:=η⁻¹) (ENNReal.inv_ne_top.mpr hη.ne')).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hOsc))
  have HR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r ∧
      volume (BadHi r)/volume (ball x r)< c/3 ∧ volume (BadLo r)/volume (ball x r)< c/3 ∧
      ENNReal.ofReal (ballMeanOscillation U x r)/η< c/3:=by
    filter_upwards [self_mem_nhdsWithin,hHi.eventually (Iio_mem_nhds hc3),hLo.eventually (Iio_mem_nhds hc3),
      hOsc'.eventually (Iio_mem_nhds hc3)] with r h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨r,hr,hHiR,hLoR,hOscR⟩:=HR.exists
  let m:=realBallMean U x r
  let O:Set (BVSpace d):={y|y∈ball x r ∧ δ≤|U y-m|}
  have hOb:volume O/volume (ball x r)< c/3:=
    (oscillation_tail_bound (actualMaxReal_measurable hα.le g) hUloc x hr hδ).trans_lt hOscR
  have hFinite:=posMax_nonnegative_ae_finite hα.le hg hn
  have hSmallRatio(Q A:Set (BVSpace d)) (hQ:volume Q/volume (ball x r)=c)
      (hA:volume A/volume (ball x r)< c/3) (hsub:Q ≤ᵐ[(volume:Measure (BVSpace d))] (A∪O : Set (BVSpace d))):False:=by
    have H:volume Q/volume (ball x r)≤ volume A/volume (ball x r)+volume O/volume (ball x r):=by
      rw [←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono_ae hsub).trans (measure_union_le _ _)) _
    have hAdd:volume A/volume (ball x r)+volume O/volume (ball x r)< c/3+c/3:=
      ENNReal.add_lt_add hA hOb
    rw [hQ] at H
    have hcFin:c/3+c/3≠⊤:=ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hct (by norm_num),ENNReal.div_ne_top hct (by norm_num)⟩
    have Hreal:=ENNReal.toReal_mono hcFin (H.trans hAdd.le)
    rw [ENNReal.toReal_add (ENNReal.div_ne_top hct (by norm_num)) (ENNReal.div_ne_top hct (by norm_num)),ENNReal.toReal_div] at Hreal
    norm_num at Hreal
    have hcR:0< c.toReal:=ENNReal.toReal_pos hc.ne' hct
    linarith
  by_cases hmid:m≤(p+b)/2
  · let Q:=ball (x+(r/2)•e) (r/4)
    apply hSmallRatio Q (BadHi r) (subball_volume_ratio x (x+(r/2)•e) hr) hHiR
    filter_upwards [hFinite] with y hyfin hyQ
    have hy:=high_subball x e he hr hyQ
    by_cases hBad:y∈BadHi r
    · exact Or.inl hBad
    · right
      refine ⟨hy.1,?_⟩
      have hB:ENNReal.ofReal b≤ M y+η:=by
        by_contra! H
        apply hBad
        refine ⟨hy.1,?_⟩
        unfold upperTraceBound
        rw [if_pos hy.2,max_eq_right hPb.le]
        exact H
      have hreal:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) hB
      rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_ofReal hδ.le] at hreal
      change b≤ U y+δ at hreal
      exact (show δ≤ U y-m by unfold δ at *;linarith).trans (le_abs_self _)
  · let Q:=ball (x-(r/2)•e) (r/4)
    apply hSmallRatio Q (BadLo r) (subball_volume_ratio x (x-(r/2)•e) hr) hLoR
    filter_upwards [hFinite] with y hyfin hyQ
    have hy:=low_subball x e he hr hyQ
    by_cases hBad:y∈BadLo r
    · exact Or.inl hBad
    · right
      refine ⟨hy.1,?_⟩
      have hB:M y≤ M x+η:=by
        by_contra! H
        apply hBad
        refine ⟨hy.1,?_⟩
        unfold upperTraceBound
        rw [if_neg hy.2]
        exact H
      have hreal:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,ENNReal.ofReal_ne_top⟩) hB
      rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at hreal
      change U y≤ p+δ at hreal
      exact (show δ ≤ m-U y by unfold δ at *;linarith).trans (by rw [abs_sub_comm];exact le_abs_self _)

end
end R136

end

/-! ## R136.BVBadOscillationDensity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

def oscillationDensityThreshold (n k:ℕ):ℝ≥0∞:=
  ENNReal.ofReal ((1/((k:ℝ)+1))*(unitVolume (n+1)).toReal/((2:ℝ)^(n+2)*2^n))

lemma oscillationDensityThreshold_pos (n k:ℕ):0< oscillationDensityThreshold n k:=by
  have hV:0<(unitVolume (n+1)).toReal:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  exact ENNReal.ofReal_pos.mpr (by positivity)

lemma oscillationDensityThreshold_ne_top (n k:ℕ):oscillationDensityThreshold n k≠⊤:=ENNReal.ofReal_ne_top

/-- Failure of vanishing BV mean oscillation forces membership in a genuine
positive upper codimension-one density stratum. -/
theorem bad_oscillation_in_density {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (hBad:¬Tendsto (ballMeanOscillation u x) (𝓝[>] 0) (𝓝 0)):
    x∈⋃k:ℕ,codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n:=by
  by_contra h
  apply hBad
  apply tendsto_order.mpr
  refine ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (ballMeanOscillation_nonneg u x r))
  · intro b hb
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hb
    have hxk:x∉codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n:=fun h'=>h (mem_iUnion.mpr ⟨k,h'⟩)
    change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ oscillationDensityThreshold n k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
    push_neg at hxk
    obtain ⟨ε,hε,hNo⟩:=hxk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
    have hmid:ballMeanOscillation u x r<1/((k:ℝ)+1):=by
      by_contra hn
      have hn':1/((k:ℝ)+1)≤ ballMeanOscillation u x r:=le_of_not_gt hn
      have H:=ballMeanOscillation_density hu G x hr (show 0<1/((k:ℝ)+1) by positivity) hn'
      exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
    exact hmid.trans hk

theorem bad_oscillation_null_on_measure_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {S:Set (BVSpace (n+1))}
    (hμ:G.mass S=0) (hBad:∀ x∈S,¬Tendsto (ballMeanOscillation u x) (𝓝[>] 0) (𝓝 0)):
    μH[(n:ℝ)] S=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let A(k:ℕ):Set (BVSpace (n+1)):=S∩codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n
  have hA(k:ℕ):μH[(n:ℝ)] (A k)=0:=
    hausdorff_null_of_measure_null_on_density G.mass (oscillationDensityThreshold_pos n k)
      (oscillationDensityThreshold_ne_top n k) n inter_subset_right (measure_mono_null inter_subset_left hμ)
  have hCover:S⊆⋃ k,A k:=by
    intro x hx
    obtain ⟨k,hk⟩:=mem_iUnion.mp (bad_oscillation_in_density hu G x (hBad x hx))
    exact mem_iUnion.mpr ⟨k,hx,hk⟩
  exact measure_mono_null hCover (measure_iUnion_null hA)

end
end R136

end

/-! ## R136.ActualApertureNecessity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual locally W^{1,1} function with globally integrable weak gradient,
represented by the genuine distributional integration by parts identity. -/
def ActualW11LocalGlobalGradient {d:ℕ} (u:BVSpace d→ℝ):Prop:=
  LocallyIntegrable u volume ∧ ∃ F:BVSpace d→BVSpace d,Integrable F volume ∧
    ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v

lemma actualW11_has_ac_polar {d:ℕ} {u:BVSpace d→ℝ} (h:ActualW11LocalGlobalGradient u):
    ∃ K:PolarGradient univ u,K.mass≪volume:=by
  obtain ⟨hu,F,hF,hIBP⟩:=h
  let H:=hF.1.mk F
  have hHm:Measurable H:=hF.1.stronglyMeasurable_mk.measurable
  have hEq:F=ᵐ[(volume:Measure (BVSpace d))]H:=hF.1.ae_eq_mk
  have hHi:Integrable H volume:=hF.congr hEq
  let K:=densityPolar volume H hHm hHi (fun φ hφ hK v=>by
    rw [hIBP φ hφ hK v]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx])
  exact ⟨K,withDensity_absolutelyContinuous _ _⟩

/-- Necessity direction of the aperture threshold, on a concrete actual
nonnegative compactly supported BV box. No general jump structure theorem
is required: the positive face measure and actual trace density force a
nonzero singular distributional variation. -/
theorem actual_aperture_lt_one_counterexample {n:ℕ} {α:ℝ} (hα:0<α) (h1:α<1):
    ∃ g:BVSpace (n+1)→ℝ,ActualBV g ∧ (∀ y,0≤ g y) ∧
      ¬ActualW11LocalGlobalGradient (actualMaxReal α g):=by
  let i:Fin (n+1):=0
  let g:=faceBoxData i
  refine ⟨g,faceBoxData_BV i,faceBoxData_nonneg i,?_⟩
  intro hW
  obtain ⟨K,hAC⟩:=actualW11_has_ac_polar hW
  have hμ:K.mass (faceDisk i)=0:=hAC (faceDisk_volume_null i)
  have hBad:∀ x∈faceDisk i,¬Tendsto (ballMeanOscillation (actualMaxReal α g) x) (𝓝[>] 0) (𝓝 0):=by
    intro x hx
    have he:‖EuclideanSpace.single i (1:ℝ)‖=1:=by simp
    have hJump:actualMaxReal α g x<1:=by
      unfold actualMaxReal g
      rw [faceBoxData_max_exact i hα.le hx]
      have H:=capRate_lt_one hα h1 he
      have H' := (ENNReal.toReal_lt_toReal (ne_top_of_lt (H.trans ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr H
      simpa only [ENNReal.toReal_one] using H'
    exact actual_step_output_oscillation_not_zero hα (a:=0) (b:=1) (by norm_num) (by norm_num)
      (faceBoxData_measurable i) (faceBoxData_BV i).1 (faceBoxData_nonneg i) hW.1 x _ he
      (faceBoxData_step_model i hx) hJump
  have H:=bad_oscillation_null_on_measure_null hW.1 K hμ hBad
  exact (faceDisk_Hausdorff_positive i).ne' H

end
end R136

end

/-! ## R136.ActualApertureSufficiency -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- At every actual input step, aperture at least one makes both maximal
traces equal its finite actual pointwise maximal value, in density. -/
theorem actualMax_constant_trace_density {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:1≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤ b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {δ:ℝ} (hδ:0<δ):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ δ≤|actualMaxReal α g y-actualMaxReal α g x|}/volume (ball x r))
      (𝓝[>] 0) (𝓝 0):=by
  have hα':0<α:=zero_lt_one.trans_le hα
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  have ha:=step_trace_nonneg hm hn x e he hab hE
  have hb:0≤ b:=ha.trans hab
  have hFin:M x≠⊤:=step_model_finite_value hα'.le ha hab hm hg hn x e hE
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hBound:=step_model_contact_lower hα'.le ha hab hm hn x e he hE
  rw [capRate_eq_one hα e he,mul_one,add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal hab)] at hBound
  have hTrace(y:BVSpace d):upperTraceBound (M x) (ENNReal.ofReal b) x e y=M x:=by unfold upperTraceBound;rw [max_eq_left hBound];split_ifs <;> rfl
  let η:=ENNReal.ofReal (δ/2)
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by positivity)
  dsimp [M] at hTrace
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η< M x}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M x+η< M y}
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadHi,M,hTrace] using step_lower_trace_density hα'.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadLo,M,hTrace] using step_upper_trace_density hd hα' ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have HT:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)+volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using hHi.add hLo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  rw [←ENNReal.add_div]
  apply ENNReal.div_le_div_right
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [posMax_nonnegative_ae_finite hα'.le hg hn] with y hyfin hy
  change y∈ball x r ∧ δ≤|U y-p| at hy
  by_cases hB:M y+η< M x
  · exact Or.inl ⟨hy.1,hB⟩
  by_cases hB':M x+η< M y
  · exact Or.inr ⟨hy.1,hB'⟩
  have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB)
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB')
  rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at H
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at HH
  change p≤ U y+δ/2 at H
  change U y≤ p+δ/2 at HH
  have Habs:|U y-p|≤δ/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact ((not_le_of_gt (show δ/2<δ by linarith)) (hy.2.trans Habs)).elim

theorem actualMax_continuity_hausdorff_ae {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hN:∀y,0≤ g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    ∀ᵐ x ∂μH[(n:ℝ)],x∈strongContinuityLocus (actualMaxReal α g):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let U:=actualMaxReal α g
  have hUm:Measurable U:=actualMaxReal_measurable (zero_le_one.trans hα) g
  have hUN:∀y,0≤ U y:=fun _=>ENNReal.toReal_nonneg
  filter_upwards [actualBV_nonnegative_step_ae hn hm hg hN G,
    actualBV_nonnegative_local_step_ae hn hUm hUloc hUN K] with x hx hxU
  obtain ⟨a,b,e,he,hab,hE⟩:=hx
  obtain ⟨c,d,f,hf,hcd,hF⟩:=hxU
  have H:=constant_density_identifies_strong_trace hUm x f hf c d (U x) hF
    (fun δ hδ=>actualMax_constant_trace_density hα hm hg hN x e he hab hE hδ)
  refine ⟨U x,?_⟩
  unfold strongApproxValue
  rw [H.1,H.2] at hF
  have hEq:stepError U (U x) (U x) x f=(fun y=>ENNReal.ofReal |U y-U x|):=by funext y;simp [stepError]
  rw [hEq] at hF
  exact hF

/-- Genuine absolute continuity of the maximal output variation for
aperture ≥1. The exact global BV existence is the separate R17 paper
dependency; no additional jump or contact hypothesis is required. -/
theorem actualMax_mass_ac_of_variation {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hN:∀y,0≤ g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass≪volume:=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  have hAE:=actualMax_continuity_hausdorff_ae hn hα hm hg hN G hUloc K
  have hAEK:= (actualBV_mass_ac_hausdorff hUloc K).ae_le hAE
  have hN0:K.mass (strongContinuityLocus U)ᶜ=0:=by
    have HH : ∀ᵐ x ∂K.mass, x∈strongContinuityLocus U := hAEK
    have h := ae_iff.mp HH
    have he : {x | ¬ x∈strongContinuityLocus U} = (strongContinuityLocus U)ᶜ := by ext x; simp only [mem_setOf_eq,mem_compl_iff]
    rwa [he] at h
  let μ:=K.mass.singularPart volume
  letI:IsFiniteMeasure μ:=⟨((K.mass.singularPart_le volume) univ).trans_lt K.finite⟩
  let A:=HcorePieces μ n
  have hAK(j:ℕ):K.mass (A j)=0:=by
    let T:=A j∩strongContinuityLocus U
    have hH:μH[(n:ℝ)] T<⊤:=(measure_mono inter_subset_left).trans_lt ((HcorePieces_spec μ n).1 j).2
    have hT:K.mass T=0:=actualBV_continuity_finite_hausdorff_null hUloc K hH inter_subset_right
    have hSub:A j⊆T∪(strongContinuityLocus U)ᶜ:=by
      intro x hx; by_cases h:x∈strongContinuityLocus U
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    exact measure_mono_null hSub (measure_union_null hT hN0)
  have hCore:μ (Hcore μ n)=0:=measure_iUnion_null fun j=>le_antisymm (((K.mass.singularPart_le volume) (A j)).trans_eq (hAK j)) (zero_le)
  have hCant:=actual_maximal_no_Cantor (zero_lt_one.trans_le hα) hg hN G hUloc K
  change μ.restrict (Hcore μ n)ᶜ=0 at hCant
  have hCompl:μ (Hcore μ n)ᶜ=0:=Measure.restrict_eq_zero.mp hCant
  have hμ:μ=0:=by
    refine Measure.measure_univ_eq_zero.mp ?_
    have H:μ univ≤μ (Hcore μ n)+μ (Hcore μ n)ᶜ:=by rw [←union_compl_self (Hcore μ n)];exact measure_union_le _ _
    rw [hCore,hCompl,zero_add] at H
    exact le_antisymm H (zero_le)
  have hDec:=K.mass.rnDeriv_add_singularPart volume
  change volume.withDensity (K.mass.rnDeriv volume)+μ=K.mass at hDec
  rw [hμ,add_zero] at hDec
  rw [←hDec]
  exact withDensity_absolutelyContinuous _ _

end
end R136

end

/-! ## R136.BVActualW11 -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- The actual absolutely continuous polar-gradient measure gives an
actual integrable weak gradient, with its exact total L1 norm. -/
theorem actualW11_of_ac_polar {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (hAC:G.mass≪volume):
    ActualW11LocalGlobalGradient u ∧
      ∃ F:BVSpace d→BVSpace d,Integrable F volume ∧
      (∫ x,‖F x‖)=(G.mass univ).toReal ∧
      ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
        ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let f:=G.mass.rnDeriv volume
  have hM:volume.withDensity f=G.mass:=Measure.withDensity_rnDeriv_eq G.mass volume hAC
  have hf:Measurable f:=Measure.measurable_rnDeriv _ _
  have hft:∀ᵐ x ∂volume,f x≠⊤:=Measure.rnDeriv_lt_top _ _ |>.mono fun _ hx=>hx.ne
  let F:=fun x=> (f x).toReal • G.polar x
  have hFm:Measurable F:=hf.ennreal_toReal.smul G.polar_measurable
  have hNorm:∀ᵐ x ∂volume,‖F x‖=(f x).toReal:=by
    have hU:∀ᵐ x ∂volume.withDensity f,‖G.polar x‖=1:=by rw [hM];exact G.polar_unit
    have H:∀ᵐ x ∂volume,f x≠0→‖G.polar x‖=1:=(ae_withDensity_iff hf).mp hU
    filter_upwards [H] with x hx
    by_cases hz:f x=0
    · simp [F,hz]
    · simp [F,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,hx hz]
  have hfInt: (∫⁻ x,f x ∂volume)<⊤:=by have H:=withDensity_apply (μ:=(volume:Measure (BVSpace d))) f MeasurableSet.univ;rw [Measure.restrict_univ,hM] at H;rw [←H];exact G.finite
  have hF:Integrable F volume:=by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    have H:∀ᵐ x ∂volume,‖F x‖ₑ=f x:=by
      filter_upwards [hNorm,hft] with x hx hxt
      rw [←ofReal_norm,hx,ENNReal.ofReal_toReal hxt]
    exact (lintegral_congr_ae H).trans_lt hfInt
  have hFI:(∫ x,‖F x‖)=(G.mass univ).toReal:=by
    have H:∀ᵐ x ∂volume,ENNReal.ofReal ‖F x‖=f x:=by
      filter_upwards [hNorm,hft] with x hx hxt
      rw [hx,ENNReal.ofReal_toReal hxt]
    have HH:=ofReal_integral_eq_lintegral_ofReal hF.norm (Eventually.of_forall fun _=>norm_nonneg _)
    have HM:=withDensity_apply (μ:=(volume:Measure (BVSpace d))) f MeasurableSet.univ
    rw [Measure.restrict_univ,hM] at HM
    rw [lintegral_congr_ae H,←HM] at HH
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] using congrArg ENNReal.toReal HH
  have hIBP(φ:BVSpace d→ℝ)(hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)(hK:HasCompactSupport φ)
      (v:BVSpace d):-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v:=by
    rw [G.ibp φ hφ hK (subset_univ _) v,←hM,integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable (hft.mono fun _ h=>lt_top_iff_ne_top.mpr h)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    unfold F
    change (f x).toReal • (φ x * @inner ℝ _ _ (G.polar x) v)=φ x * @inner ℝ _ _ ((f x).toReal • G.polar x) v
    rw [real_inner_smul_left,smul_eq_mul];ring
  exact ⟨⟨hu,F,hF,hIBP⟩,F,hF,hFI,hIBP⟩

end
end R136

end
