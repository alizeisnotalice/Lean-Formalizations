module
public import R604.ActualConflictConditional
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def conflictConditionalCost {X Ω ι γ:Type*}[Fintype ι][Fintype γ][DecidableEq γ][MeasurableSpace Ω]
    (μ:Measure Ω)(D:X→Finset γ)(S:X→γ→Set Ω)(b:ℝ)(p:X×(ι→Ω)):ℝ≥0∞:=
  ∑c∈D p.1,if ∀i,p.2 i∉S p.1 c then (μ (S p.1 c))^b else 0

theorem conflictConditionalCost_measurable {X Ω ι γ:Type*}[MeasurableSpace X][MeasurableSpace Ω]
    [Fintype ι][Fintype γ][DecidableEq γ](μ:Measure Ω)[IsProbabilityMeasure μ]
    (b:ℝ)(D:X→Finset γ)(S:X→γ→Set Ω)
    (hD:∀c,MeasurableSet {x|c∈D x})(hS:∀c,MeasurableSet {p:X×Ω|p.2∈S p.1 c}):
    Measurable (conflictConditionalCost (ι:=ι) μ D S b):=by
  let K:=fun c (x:X)=>μ (S x c)
  have hSm:∀x c,MeasurableSet (S x c):=fun x c=>(hS c).preimage
    (measurable_const.prodMk measurable_id)
  have hK:∀c,Measurable (K c):=by
    intro c
    let A:Set (X×Ω):={p|p.2∈S p.1 c}
    have HI:Measurable (A.indicator (fun _=>(1:ℝ≥0∞))):=measurable_const.indicator (hS c)
    have hEq:∀x,(∫⁻y,A.indicator (fun _=>(1:ℝ≥0∞)) (x,y)∂μ)=K c x:=by
      intro x
      have HE:(fun y=>A.indicator (fun _=>(1:ℝ≥0∞)) (x,y))=(S x c).indicator (fun _=>1):=by funext y;rfl
      rw [HE,lintegral_indicator (hSm x c),lintegral_const,one_mul,Measure.restrict_apply_univ]
    have HH:Measurable (fun x=>(∫⁻y,A.indicator (fun _=>(1:ℝ≥0∞)) (x,y)∂μ)):=HI.lintegral_prod_right'
    simpa only [hEq] using HH
  let V:=fun p:X×(ι→Ω)=>∑c∈D p.1,if ∀i,p.2 i∉S p.1 c then (K c p.1)^b else 0
  have hV:Measurable V:=by
    have hEq:V=(fun p:X×(ι→Ω)=>∑c:γ,if c∈D p.1 then
        (if ∀i,p.2 i∉S p.1 c then (K c p.1)^b else 0) else 0):=by
      funext p
      unfold V
      let f:=fun c:γ=>if ∀i,p.2 i∉S p.1 c then (K c p.1)^b else 0
      change (∑c∈D p.1,f c)=∑c:γ,if c∈D p.1 then f c else 0
      calc
        _=∑c∈D p.1,if c∈D p.1 then f c else 0:=Finset.sum_congr rfl (fun c hc=>by rw [if_pos hc])
        _=_:=Finset.sum_subset (Finset.subset_univ _) (fun c _ hc=>by rw [if_neg hc])
    rw [hEq]
    apply Finset.measurable_sum
    intro c hc
    have hGood:MeasurableSet {p:X×(ι→Ω)|∀i,p.2 i∉S p.1 c}:=by
      have hE:{p:X×(ι→Ω)|∀i,p.2 i∉S p.1 c}=⋂i:ι,{p:X×(ι→Ω)|p.2 i∉S p.1 c}:=by ext p;simp
      rw [hE]
      apply MeasurableSet.iInter
      intro i
      exact (hS c).compl.preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact ((((hK c).comp measurable_fst).pow_const b).piecewise hGood measurable_const).piecewise
      ((hD c).preimage measurable_fst) measurable_const
  exact hV

end
end R604
