module
public import R587.ActualCornerDegreeLaw
public import Mathlib.Algebra.Order.Round
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem paperDegree_total_moments (n:ℕ){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):
    let P:=paperDegreeMeasure n hδ hδ1 α β
    let S:=fun m:Fin n→ℕ=>(paperDegreeTotal m:ℝ)
    MemLp S 2 P ∧ (0≤∫m,S m ∂P) ∧ (∫m,S m ∂P)≤32*(n:ℝ) ∧
      variance S P≤64*(n:ℝ)/δ:=by
  dsimp only
  let P:=paperDegreeMeasure n hδ hδ1 α β
  let Y:=fun i:Fin n=>fun m:Fin n→ℕ=>(m i:ℝ)
  let S:=∑i:Fin n,Y i
  have hY:∀i:Fin n,Measurable (Y i):=fun i=>measurable_of_countable _
  have hY2:∀i:Fin n,MemLp (Y i) 2 P:=by
    intro i
    apply (memLp_two_iff_integrable_sq (hY i).aestronglyMeasurable).mpr
    exact (paperDegree_eval_law hδ hδ1 α β i).integrable_comp
      (paperDegreeSingle_moment hδ hδ1 (α i.val) (β i.val) (Or.inr rfl)).1
  have hS:MemLp S 2 P:=by unfold S;exact memLp_finsetSum' _ (fun i _=>hY2 i)
  have he:∀m:Fin n→ℕ,S m=(paperDegreeTotal m:ℝ):=by
    intro m
    simp only [S,Finset.sum_apply,Y,paperDegreeTotal,Nat.cast_sum]
  have hMean:∀i:Fin n,(∫m,Y i m ∂P)≤32:=by
    intro i
    rw [show (∫m,Y i m ∂P)=∫j:ℕ,(j:ℝ)^1 ∂(paperDegreeSinglePMF hδ hδ1 (α i.val) (β i.val)).toMeasure from
      (by simpa only [pow_one,Y,P,Function.comp_def] using (paperDegree_eval_law hδ hδ1 α β i).integral_comp (f:=fun j:ℕ=>(j:ℝ)) (measurable_of_countable _).aestronglyMeasurable)]
    exact (paperDegreeSingle_moment hδ hδ1 (α i.val) (β i.val) (Or.inl rfl)).2
  have hVar:variance S P≤64*(n:ℝ)/δ:=by
    unfold S
    rw [IndepFun.variance_sum (fun i _=>hY2 i)]
    · calc
        _≤∑i:Fin n,64/δ:=by
          apply Finset.sum_le_sum
          intro i hi
          have H:=variance_le_expectation_sq (hY2 i).aestronglyMeasurable
          have hEq:(∫m,(Y i m)^2 ∂P)=∫j:ℕ,(j:ℝ)^2 ∂(paperDegreeSinglePMF hδ hδ1 (α i.val) (β i.val)).toMeasure:=
            by simpa only [Y,P,Function.comp_def] using (paperDegree_eval_law hδ hδ1 α β i).integral_comp (f:=fun j:ℕ=>(j:ℝ)^2) (measurable_of_countable _).aestronglyMeasurable
          change variance (Y i) P≤∫m,(Y i m)^2 ∂P at H
          rw [hEq] at H
          exact H.trans (paperDegreeSingle_moment hδ hδ1 (α i.val) (β i.val) (Or.inr rfl)).2
        _=_:=by simp [nsmul_eq_mul];ring
    · intro i _ j _ hij
      exact ((paperDegree_eval_indep hδ hδ1 α β).indepFun hij).comp (measurable_of_countable (fun j:ℕ=>(j:ℝ))) (measurable_of_countable (fun j:ℕ=>(j:ℝ)))
  have hM:∫m,S m ∂P≤32*(n:ℝ):=by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _=>(hY2 i).integrable (by norm_num))]
    calc
      _≤∑i:Fin n,32:=Finset.sum_le_sum (fun i _=>hMean i)
      _=_:=by simp [nsmul_eq_mul,mul_comm]
  rw [show (fun m:Fin n→ℕ=>(paperDegreeTotal m:ℝ))=S from (funext he).symm]
  exact ⟨hS,integral_nonneg (fun m=>by change 0≤S m;rw [he];positivity),hM,hVar⟩

theorem paperDegree_center_and_tail (n:ℕ)(hn:0<n){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)
    {k:ℕ}(hk:8≤k):
    let P:=paperDegreeMeasure n hδ hδ1 α β
    let μ:=∫m:Fin n→ℕ,(paperDegreeTotal m:ℝ) ∂P
    ∃c:ℕ,|μ-(c:ℝ)|≤1/2 ∧ (c:ℝ)≤33*(n:ℝ) ∧
      P.real {m|(k:ℝ)/4< |(paperDegreeTotal m:ℝ)-c|}≤4096*(n:ℝ)/(δ*(k:ℝ)^2):=by
  dsimp only
  let P:=paperDegreeMeasure n hδ hδ1 α β
  let S:=fun m:Fin n→ℕ=>(paperDegreeTotal m:ℝ)
  let μ:=∫m,S m ∂P
  have H:=paperDegree_total_moments n hδ hδ1 α β
  change MemLp S 2 P ∧ 0≤μ ∧ μ≤32*(n:ℝ) ∧ variance S P≤64*(n:ℝ)/δ at H
  let c:ℕ:=(round μ).toNat
  have hc:0≤round μ:=by
    have hC:=sub_half_lt_round μ
    by_contra! hh
    have hh':(round μ:ℝ)≤ -1:=by exact_mod_cast (show round μ≤ -1 by omega)
    linarith [H.2.1]
  have hcEq:(c:ℝ)=(round μ:ℝ):=by unfold c;exact_mod_cast Int.toNat_of_nonneg hc
  have hcNear:|μ-(c:ℝ)|≤1/2:=by rw [hcEq];exact abs_sub_round μ
  have hcBound:(c:ℝ)≤33*(n:ℝ):=by
    rw [hcEq]
    have hn':(1:ℝ)≤n:=by exact_mod_cast hn
    linarith [round_le_add_half μ,H.2.2.1]
  refine ⟨c,hcNear,hcBound,?_⟩
  have hk':(8:ℝ)≤k:=by exact_mod_cast hk
  have hPos:0<(k:ℝ)/8:=by positivity
  have hSub:{m:Fin n→ℕ|(k:ℝ)/4< |S m-c|}⊆{m| (k:ℝ)/8≤|S m-μ|}:=by
    intro m hm
    change (k:ℝ)/4< |S m-c| at hm
    change (k:ℝ)/8≤|S m-μ|
    have h:=abs_add_le (S m-μ) (μ-(c:ℝ))
    rw [show S m-μ+(μ-(c:ℝ))=S m-c by ring] at h
    linarith
  have hCheb:=meas_ge_le_variance_div_sq H.1 hPos
  have hB:P.real {m| (k:ℝ)/8≤|S m-μ|}≤variance S P/((k:ℝ)/8)^2:=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb).trans_eq (ENNReal.toReal_ofReal (by positivity [variance_nonneg S P]))
  refine (measureReal_mono hSub).trans (hB.trans ?_)
  refine (div_le_div_of_nonneg_right H.2.2.2 (by positivity)).trans_eq ?_
  field_simp [hδ.ne',show (k:ℝ)≠0 by exact_mod_cast (show k≠0 by omega)]
  <;> ring

end PaperGenerator
end R587
