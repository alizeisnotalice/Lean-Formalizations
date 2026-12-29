module
public import R532.ActualOSWConcentratedContradiction

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The literal good first-variable set for the true heavy net,
with original Borel support, at least δ^η mass, and every row's
true pruned mass  ≥ δ^(2η). The only smallness is the elementary
scale inequality (1+overlap)*δ^η  ≤  1. -/
theorem oswGoodPruned_rows (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {κ:ℝ}(hκ:0<κ)(hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    {K' s η:ℝ}(hK':1 ≤ K')(n:ℕ)
    (hSmall:(1+14*(24/κ+1))*(rwScale 2 n)^η ≤ 1)
    (hMass:2*(rwScale 2 n)^η ≤ (μ.prod ν).real (oswH ν G K' (s+η) n)):
    ∃A:Set ℂ,MeasurableSet A∧A ⊆ oswBox∧(rwScale 2 n)^η ≤ μ.real A∧
      ∀x∈A,(rwScale 2 n)^(2*η) ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))}:=by
  let δ:=rwScale 2 n
  let H:=oswH ν G K' (s+η) n
  let τ:=δ^η
  let a:=δ^(s+3*η)
  let A:=oswGoodRows ν H τ
  let L:ℝ:=14*(24/κ+1)
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hτ:0<τ:=Real.rpow_pos_of_pos hδ _
  have ha:0<a:=Real.rpow_pos_of_pos hδ _
  have hL:0<L:=by dsimp[L];positivity
  obtain ⟨hA,hAm⟩:=oswGoodRows_mass μ ν (oswH_measurable ν hG K' (s+η) n) hτ.le hMass
  have hAbox:A ⊆ oswBox:=by
    intro x hx
    by_contra hX
    have he:{y|(x,y)∈H}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hX (hBox hy.1).1
    have hh:ENNReal.ofReal τ ≤ ν {y|(x,y)∈H}:=hx
    rw [he,measure_empty] at hh
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hτ)) hh
  refine ⟨A,hA,hAbox,hAm,?_⟩
  intro x hx
  have hRow:τ ≤ ν.real {y|(x,y)∈H}:=by
    have hh:ENNReal.ofReal τ ≤ ν {y|(x,y)∈H}:=hx
    simpa only [Measure.real,ENNReal.toReal_ofReal hτ.le] using
      ENNReal.toReal_mono (measure_lt_top _ _).ne hh
  let I:=oswAllHeavyLabels ν G K' (s+η) n x
  have hI:((I.card:ℝ)*(K'*δ^(s+η))) ≤ L:=
    oswAllHeavyLabels_card ν hG x hκ (hSep x) K' (s+η) (zero_lt_one.trans_le hK') n
  have hI':((I.card:ℝ)*δ^(s+η)) ≤ L:=by
    have hPos:0 ≤ δ^(s+η):=Real.rpow_nonneg hδ.le _
    have hM:=mul_le_mul_of_nonneg_right hK' hPos
    exact (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hM) (by positivity : 0 ≤ (I.card:ℝ))).trans hI
  have haEq:a=δ^(s+η)*τ^2:=by
    dsimp[a,τ]
    rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le,←Real.rpow_add hδ];congr 1;ring
  have hI'':(I.card:ℝ)*a ≤ L*τ^2:=by
    rw [haEq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hI' (sq_nonneg τ)
  have hLoss:=oswPrunedAt_row_loss ν (G:=G) K' (s+η) n ha.le x
  have hSmall':(1+L)*τ ≤ 1:=hSmall
  have hSmall2:=mul_le_mul_of_nonneg_right hSmall' hτ.le
  have hEq:δ^(2*η)=τ^2:=by dsimp[τ];rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le];congr 1;ring
  change δ^(2*η) ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n a}
  rw [hEq]
  change ν.real {y|(x,y)∈H}-(I.card:ℝ)*a ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n a} at hLoss
  nlinarith only [hRow,hI'',hLoss,hSmall2]

end
end R532
