module
public import R532.ActualDiagonalFarSum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalLevelFunction_mass {r:ℝ}(hr:0<r)(I:Finset ℤ)(E:ℤ→Set ℝ)
    (hE:∀i,MeasurableSet (E i))(hEV:∀i,volume (E i)≠⊤)
    (hDisj:(I:Set ℤ).PairwiseDisjoint E)(h:ℤ→ℝ→ℂ)(hV:∀i x,‖h i x‖≤1):
    eLpNorm' (diagonalLevelFunction I E h) r volume ^r≤
      ENNReal.ofReal (∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i)):=by
  have hP:∀x,‖diagonalLevelFunction I E h x‖ₑ^r≤∑i∈I,(E i).indicator (fun _=>ENNReal.ofReal ((2^(i:ℝ):ℝ)^r)) x:=by
    intro x
    by_cases H:∃i∈I,x∈E i
    · obtain ⟨b,hb,hx⟩:=H
      unfold diagonalLevelFunction
      rw[Finset.sum_eq_single_of_mem b hb,Finset.sum_eq_single_of_mem b hb]
      · rw[indicator_of_mem hx,indicator_of_mem hx,eNorm_smul,←ofReal_norm,
          Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
          ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le]
        refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
        exact (ENNReal.rpow_le_rpow (by rw[←ofReal_norm];exact ENNReal.ofReal_le_one.mpr (hV b x)) hr.le).trans_eq (ENNReal.one_rpow _)
      · intro i hi hne
        exact indicator_of_notMem (fun h=>Set.disjoint_left.mp (hDisj hi hb hne) h hx) _
      · intro i hi hne
        rw[indicator_of_notMem (fun h=>Set.disjoint_left.mp (hDisj hi hb hne) h hx),smul_zero]
    · have H':∀i∈I,x∉E i:=fun i hi hx=>H ⟨i,hi,hx⟩
      unfold diagonalLevelFunction
      have hz:∑i∈I,(2^(i:ℝ):ℝ)•(E i).indicator (h i) x=0:=Finset.sum_eq_zero fun i hi=>by rw[indicator_of_notMem (H' i hi),smul_zero]
      rw[hz,eNorm_zero,ENNReal.zero_rpow_of_pos hr]
      exact bot_le
  rw[diagonal_eLpNorm_rpow hr]
  refine (lintegral_mono hP).trans_eq ?_
  rw[lintegral_finsetSum _ (fun i _=>measurable_const.indicator (hE i))]
  have hEq:∀i,∫⁻x,(E i).indicator (fun _=>ENNReal.ofReal ((2^(i:ℝ):ℝ)^r)) x=
      ENNReal.ofReal ((2^(i:ℝ):ℝ)^r*volume.real (E i)):=by
    intro i
    rw[lintegral_indicator (hE i),setLIntegral_const,ENNReal.ofReal_mul (by positivity),Measure.real,ENNReal.ofReal_toReal (hEV i)]
  simp_rw[hEq]
  clear hDisj hP
  induction I using Finset.induction_on with
  | empty=>simp
  | @insert i I hi IH=>
    rw[Finset.sum_insert hi,Finset.sum_insert hi,IH,ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _=>by positivity)]

theorem diagonalLp_two_norm {r:ℝ}(hr:1≤r)(f g:ℝ→ℂ)
    (hf:Measurable f)(hg:Measurable g)(hF:eLpNorm' f r volume≠⊤)(hG:eLpNorm' g r volume≠⊤):
    eLpNorm' (f+g) r volume≠⊤∧
    (eLpNorm' (f+g) r volume).toReal^r≤2^r*((eLpNorm' f r volume).toReal^r+(eLpNorm' g r volume).toReal^r):=by
  have hr0:=zero_lt_one.trans_le hr
  have H:=eLpNorm'_add_le (μ:=volume) hf.aestronglyMeasurable hg.aestronglyMeasurable hr
  have hFin:=ENNReal.add_ne_top.mpr ⟨hF,hG⟩
  refine ⟨ne_top_of_le_ne_top hFin H,?_⟩
  have H':=(ENNReal.toReal_mono hFin H).trans_eq (ENNReal.toReal_add hF hG)
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg H' hr0.le).trans ?_
  let a:ℝ:=(eLpNorm' f r volume).toReal
  let b:ℝ:=(eLpNorm' g r volume).toReal
  have ha:0≤a:=ENNReal.toReal_nonneg
  have hb:0≤b:=ENNReal.toReal_nonneg
  have Hm:a+b≤2*max a b:=by nlinarith [le_max_left a b,le_max_right a b]
  refine (Real.rpow_le_rpow (add_nonneg ha hb) Hm hr0.le).trans ?_
  rw[Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total a b with h|h
  · rw[max_eq_right h];exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · rw[max_eq_left h];exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

end
end R532
