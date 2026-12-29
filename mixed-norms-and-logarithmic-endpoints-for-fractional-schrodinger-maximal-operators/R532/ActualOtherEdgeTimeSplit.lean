module
public import R532.ActualOtherEdgeEnergy
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def OtherEdgeRestrictedEnergy (α D:ℝ):Prop:=
  ∀T:ℝ→ℝ,Measurable T→(∀y z,|T y-T z|≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
    ∀E:Set ℝ,MeasurableSet E→volume E≠⊤→(∀y,‖g y‖≤1)→(∀y∉E,g y=0)→
      (∫⁻η,‖otherEdgeWeightedRaw α T g η‖ₑ^(2:ℝ))≤ENNReal.ofReal (D*(volume.real E)^(3/2:ℝ))

theorem otherEdgeWeightedRaw_time_split (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g)(η:ℝ):
    otherEdgeWeightedRaw α T g η=
      otherEdgeWeightedRaw α (fun y=>max 0 (T y)) ({y|0≤T y}.indicator g) η+
      otherEdgeWeightedRaw α (fun y=>min 0 (T y)) ({y|T y<0}.indicator g) η:=by
  let A: Set ℝ:={y|0≤T y}
  let B: Set ℝ:={y|T y<0}
  have hA:MeasurableSet A:=measurableSet_le measurable_const hT
  have hB:MeasurableSet B:=measurableSet_lt hT measurable_const
  let K:=fun y=>Complex.exp ((-(2*Real.pi*η*y+T y*|2*Real.pi*η|^α):ℝ)*Complex.I)*g y
  have hK:Integrable K:=by
    apply hI.bdd_mul (c:=1)
    · have hm:Measurable (fun y:ℝ=>Complex.exp ((-(2*Real.pi*η*y+T y*|2*Real.pi*η|^α):ℝ)*Complex.I)):=by fun_prop
      exact hm.aestronglyMeasurable
    · exact ae_of_all _ fun y=>by rw[Complex.norm_exp_ofReal_mul_I]
  have hAp:otherEdgeRaw α (fun y=>max 0 (T y)) (A.indicator g) η=∫y,A.indicator K y:=by
    unfold otherEdgeRaw
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      dsimp only
      by_cases h:y∈A
      · rw[indicator_of_mem h,indicator_of_mem h]
        change 0≤T y at h
        simp[K,max_eq_right h]
      · rw[indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have hBp:otherEdgeRaw α (fun y=>min 0 (T y)) (B.indicator g) η=∫y,B.indicator K y:=by
    unfold otherEdgeRaw
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      dsimp only
      by_cases h:y∈B
      · rw[indicator_of_mem h,indicator_of_mem h]
        change T y<0 at h
        simp[K,min_eq_right h.le]
      · rw[indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  unfold otherEdgeWeightedRaw
  change _=((actualJapanese (2*Real.pi*η)^(-(1/4):ℝ):ℝ):ℂ)*otherEdgeRaw α _ (A.indicator g) η+
    ((actualJapanese (2*Real.pi*η)^(-(1/4):ℝ):ℝ):ℂ)*otherEdgeRaw α _ (B.indicator g) η
  rw[hAp,hBp,←mul_add,←integral_add (hK.indicator hA) (hK.indicator hB)]
  congr 1
  unfold otherEdgeRaw
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    by_cases h:0≤T y
    · rw[indicator_of_mem (show y∈A from h),indicator_of_notMem (show y∉B from not_lt_of_ge h),add_zero]
    · rw[indicator_of_notMem (show y∉A from h),indicator_of_mem (show y∈B from lt_of_not_ge h),zero_add]

theorem otherEdge_restricted_all_times {α D:ℝ}(hD:0≤D)(hEnergy:OtherEdgeRestrictedEnergy α D)
    (T:ℝ→ℝ)(hT:Measurable T)(hTime:∀y,|T y|≤1)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g)
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(hB:∀y,‖g y‖≤1)(hOff:∀y∉E,g y=0):
    (∫⁻η,‖otherEdgeWeightedRaw α T g η‖ₑ^(2:ℝ))≤ENNReal.ofReal (8*D*(volume.real E)^(3/2:ℝ)):=by
  let A: Set ℝ:={y|0≤T y}
  let B: Set ℝ:={y|T y<0}
  have hA:MeasurableSet A:=measurableSet_le measurable_const hT
  have hBB:MeasurableSet B:=measurableSet_lt hT measurable_const
  let T₀:=fun y=>max 0 (T y)
  let T₁:=fun y=>min 0 (T y)
  let A₀:=otherEdgeWeightedRaw α T₀ (A.indicator g)
  let A₁:=otherEdgeWeightedRaw α T₁ (B.indicator g)
  have hT₀:Measurable T₀:=measurable_const.max hT
  have hT₁:Measurable T₁:=measurable_const.min hT
  have hRange₀(y:ℝ):0≤T₀ y∧T₀ y≤1:=⟨le_max_left _ _,max_le (by norm_num) (abs_le.mp (hTime y)).2⟩
  have hRange₁(y:ℝ):-1≤T₁ y∧T₁ y≤0:=⟨le_min (by norm_num) (abs_le.mp (hTime y)).1,min_le_left _ _⟩
  have hTest(S:Set ℝ)(hS:MeasurableSet S): (∀y,‖S.indicator g y‖≤1)∧(∀y∉E,S.indicator g y=0):=by
    constructor
    · intro y;by_cases h:y∈S <;> simp[h,hB y]
    · intro y hy;by_cases h:y∈S <;> simp[h,hOff y hy]
  have H₀:=hEnergy T₀ hT₀ (fun y z=>abs_le.mpr ⟨by linarith[(hRange₀ y).1,(hRange₀ z).2],by linarith[(hRange₀ y).2,(hRange₀ z).1]⟩)
    (A.indicator g) (hg.indicator hA) (hI.indicator hA) E hE hEV (hTest A hA).1 (hTest A hA).2
  have H₁:=hEnergy T₁ hT₁ (fun y z=>abs_le.mpr ⟨by linarith[(hRange₁ y).1,(hRange₁ z).2],by linarith[(hRange₁ y).2,(hRange₁ z).1]⟩)
    (B.indicator g) (hg.indicator hBB) (hI.indicator hBB) E hE hEV (hTest B hBB).1 (hTest B hBB).2
  have hMeas(T':ℝ→ℝ)(hT':Measurable T')(g':ℝ→ℂ)(hg':Measurable g'):Measurable (otherEdgeWeightedRaw α T' g'):=by
    unfold otherEdgeWeightedRaw
    exact (Complex.continuous_ofReal.measurable.comp (((actualJapanese_smooth.continuous.measurable.comp
      (measurable_const.mul measurable_id)).pow_const _))).mul (otherEdgeRaw_measurable α T' hT' g' hg')
  have hA₀:Measurable A₀:=hMeas T₀ hT₀ _ (hg.indicator hA)
  have hA₁:Measurable A₁:=hMeas T₁ hT₁ _ (hg.indicator hBB)
  have hPt(η:ℝ):‖otherEdgeWeightedRaw α T g η‖ₑ^(2:ℝ)≤4*(‖A₀ η‖ₑ^(2:ℝ)+‖A₁ η‖ₑ^(2:ℝ)):=by
    rw[otherEdgeWeightedRaw_time_split α T hT g hg hI η]
    change ‖A₀ η+A₁ η‖ₑ^(2:ℝ)≤_
    refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (by norm_num:0≤(2:ℝ))).trans ?_
    let a:=‖A₀ η‖ₑ
    let b:=‖A₁ η‖ₑ
    rcases le_total a b with h|h
    · have H:a+b≤2*b:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H (by norm_num)).trans (by
        rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.rpow_two];norm_num;gcongr;exact le_add_self)
    · have H:a+b≤2*a:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H (by norm_num)).trans (by
        rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.rpow_two];norm_num;gcongr;exact le_self_add)
  calc
    _≤∫⁻η,4*(‖A₀ η‖ₑ^(2:ℝ)+‖A₁ η‖ₑ^(2:ℝ)):=lintegral_mono hPt
    _=4*((∫⁻η,‖A₀ η‖ₑ^(2:ℝ))+(∫⁻η,‖A₁ η‖ₑ^(2:ℝ))):=by
      have H:Measurable (fun η=>‖A₀ η‖ₑ^(2:ℝ)+‖A₁ η‖ₑ^(2:ℝ)):=(hA₀.eNorm.pow_const _).add (hA₁.eNorm.pow_const _)
      rw[lintegral_const_mul _ H,lintegral_add_left (hA₀.eNorm.pow_const _)]
    _≤4*(ENNReal.ofReal (D*(volume.real E)^(3/2:ℝ))+ENNReal.ofReal (D*(volume.real E)^(3/2:ℝ))):=mul_le_mul_right (add_le_add H₀ H₁) _
    _=_:=by
      rw[←ENNReal.ofReal_add (by positivity) (by positivity),show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
      congr 1;ring
end
end R532
