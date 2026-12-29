module
public import R532.ActualRowIntegral

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def actualStationarySet (T:ℝ→ℝ)(a c C x:ℝ):Set ℝ:=
  {y|c*a*|y-x|≤|T y-T x|∧|T y-T x|≤C*a*|y-x|}

theorem actualStationarySet_measurable {T:ℝ→ℝ}(hT:Measurable T)(a c C x:ℝ):
    MeasurableSet (actualStationarySet T a c C x):=by
  unfold actualStationarySet
  have h1 : Measurable (fun y:ℝ=>c*a*|y-x|):=by fun_prop
  have h2 : Measurable (fun y:ℝ=>|T y-T x|):=by fun_prop
  have h3 : Measurable (fun y:ℝ=>C*a*|y-x|):=by fun_prop
  exact (measurableSet_le h1 h2).inter (measurableSet_le h2 h3)

theorem actualPowerRow_off {x y r:ℝ}(hr:0<r)(h:r≤|y-x|):
    actualPowerRow x y≤(Real.sqrt r)⁻¹:=by
  unfold actualPowerRow
  exact inv_anti₀ (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt h)

/-- True stationary part of the TT* row after the measurable deletions from
    Lemma4.1. Null spatial diagonal is irrelevant to the ensuing double
    Lebesgue integral. -/
theorem actualStationary_survivor_bound
    {T:ℝ→ℝ}(hT:Measurable T){a c C L δ:ℝ}(ha:0<a)(hc:0<c)(hC:0<C)(hL:0<L)
    (hδ:0<δ)(hδ1:δ<1/8){H:Set ℝ}(hH:MeasurableSet H)(hV:volume H≤ENNReal.ofReal L)(x:ℝ)
    (hRow:volume {y|y∈H∧c*δ*(L*a)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a)}≤ENNReal.ofReal (δ*L)):
    (∫⁻y in H∩actualStationarySet T a c C x,ENNReal.ofReal (actualPowerRow x y))≤
      ENNReal.ofReal (9*Real.sqrt (δ*L)):=by
  let U:=H∩actualStationarySet T a c C x
  let A:=U∩closedBall x (δ*L)
  let B:=U∩{y:ℝ|L/δ≤|y-x|}
  let D:=U∩{y:ℝ|δ*L < |y-x| ∧ |y-x| < L/δ}
  have hU:MeasurableSet U:=hH.inter (actualStationarySet_measurable hT a c C x)
  have hA:MeasurableSet A:=hU.inter measurableSet_closedBall
  have hm : Measurable (fun y:ℝ=>|y-x|):=by fun_prop
  have hB:MeasurableSet B:=hU.inter (measurableSet_le measurable_const hm)
  have hD:MeasurableSet D:=hU.inter ((measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const))
  have hpos:0<δ*L:=mul_pos hδ hL
  have hCover:U⊆A∪B∪D:=by
    intro y hy
    by_cases h1:|y-x|≤δ*L
    · exact Or.inl (Or.inl ⟨hy,by simpa only [mem_closedBall,Real.dist_eq] using h1⟩)
    · by_cases h2:L/δ≤|y-x|
      · exact Or.inl (Or.inr ⟨hy,h2⟩)
      · exact Or.inr ⟨hy,lt_of_not_ge h1,lt_of_not_ge h2⟩
  have hAV:volume A≤ENNReal.ofReal (2*(δ*L)):=(measure_mono inter_subset_right).trans_eq (Real.volume_closedBall _ _)
  have hBV:volume B≤ENNReal.ofReal L:=(measure_mono (inter_subset_left.trans inter_subset_left)).trans hV
  have hDV:volume D≤ENNReal.ofReal (δ*L):=by
    refine (measure_mono (show D⊆{y|y∈H∧c*δ*(L*a)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a)} from ?_)).trans hRow
    intro y hy
    obtain ⟨⟨hyH,hstation⟩,hl,hu⟩:=hy
    have hst1:c*a*|y-x|≤|T y-T x|:=hstation.1
    have hst2:|T y-T x|≤C*a*|y-x|:=hstation.2
    apply And.intro hyH
    constructor
    · calc
        _=c*a*(δ*L):=by ring
        _≤c*a*|y-x|:=mul_le_mul_of_nonneg_left hl.le (mul_pos hc ha).le
        _≤_:=hst1
    · calc
        _≤C*a*(L/δ):=hst2.trans (mul_le_mul_of_nonneg_left hu.le (mul_pos hC ha).le)
        _=C*δ⁻¹*(L*a):=by ring
  have HA:=actualPowerRow_bound A hA x (show 0≤2*(δ*L) by positivity) hAV
  have HD:=actualPowerRow_bound D hD x hpos.le hDV
  have hR:0<L/δ:=div_pos hL hδ
  have HB:(∫⁻y in B,ENNReal.ofReal (actualPowerRow x y))≤ENNReal.ofReal (Real.sqrt (δ*L)):=by
    calc
      _≤∫⁻y in B,ENNReal.ofReal ((Real.sqrt (L/δ))⁻¹):=
        setLIntegral_mono' hB (fun y hy=>ENNReal.ofReal_le_ofReal (actualPowerRow_off hR hy.2))
      _≤ENNReal.ofReal ((Real.sqrt (L/δ))⁻¹)*ENNReal.ofReal L:=by
        rw[setLIntegral_const]; exact mul_le_mul_right hBV _
      _=ENNReal.ofReal (Real.sqrt (δ*L)):=by
        rw[←ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        congr 1
        rw[Real.sqrt_div hL.le,inv_div,Real.sqrt_mul hδ.le]
        have hSq:=Real.sq_sqrt hL.le
        have hn:Real.sqrt L≠0:=(Real.sqrt_pos.2 hL).ne'
        field_simp[hn]
        nlinarith
  calc
    _≤∫⁻y in A∪B∪D,ENNReal.ofReal (actualPowerRow x y):=lintegral_mono_set hCover
    _≤(∫⁻y in A∪B,ENNReal.ofReal (actualPowerRow x y))+(∫⁻y in D,ENNReal.ofReal (actualPowerRow x y)):=lintegral_union_le _ _ _
    _≤((∫⁻y in A,ENNReal.ofReal (actualPowerRow x y))+(∫⁻y in B,ENNReal.ofReal (actualPowerRow x y)))+(∫⁻y in D,ENNReal.ofReal (actualPowerRow x y)):=
      add_le_add (lintegral_union_le _ _ _) le_rfl
    _≤(ENNReal.ofReal (3*Real.sqrt (2*(δ*L)))+ENNReal.ofReal (Real.sqrt (δ*L)))+ENNReal.ofReal (3*Real.sqrt (δ*L)):=
      add_le_add (add_le_add HA HB) HD
    _≤ENNReal.ofReal (9*Real.sqrt (δ*L)):=by
      rw[←ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw[Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
      have hs:Real.sqrt 2≤5/3:=by
        have hh:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
        nlinarith [Real.sqrt_nonneg 2]
      have H:=mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (δ*L))
      linarith

end
end R532
