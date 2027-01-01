module
public import R604.ActualConflictHalfAverage

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflict_no_insertion_measure {Ω ι:Type*}[MeasurableSpace Ω][Fintype ι]
    (μ:Measure Ω)[IsProbabilityMeasure μ](S:Set Ω)(hS:MeasurableSet S):
    Measure.pi (fun _:ι=>μ) {R:ι→Ω|∀i,R i∉S}=(1-μ S)^(Fintype.card ι):=by
  have H:{R:ι→Ω|∀i,R i∉S}=Set.univ.pi (fun _:ι=>Sᶜ):=by ext R;simp
  rw [H,Measure.pi_pi]
  simp [measure_compl hS (measure_ne_top μ S)]

theorem conflict_no_insertion_measurable {Ω ι:Type*}[MeasurableSpace Ω][Fintype ι]
    (S:Set Ω)(hS:MeasurableSet S):MeasurableSet {R:ι→Ω|∀i,R i∉S}:=by
  have hEq:{R:ι→Ω|∀i,R i∉S}=⋂i:ι,(fun R:ι→Ω=>R i)⁻¹' Sᶜ:=by ext R;simp
  rw [hEq]
  exact MeasurableSet.iInter (fun i:ι=>hS.compl.preimage (measurable_pi_apply i))

theorem conflict_no_insertion_expectation {Ω ι:Type*}[MeasurableSpace Ω][Fintype ι]
    (μ:Measure Ω)[IsProbabilityMeasure μ](S:Set Ω)(hS:MeasurableSet S)(b:ℝ):
    (∫⁻R:ι→Ω,(if ∀i,R i∉S then (μ S)^b else 0)∂Measure.pi (fun _=>μ))=
       (μ S)^b*(1-μ S)^(Fintype.card ι):=by
  have H:(fun R:ι→Ω=>if ∀i,R i∉S then (μ S)^b else 0)=
      {R:ι→Ω|∀i,R i∉S}.indicator (fun _=>(μ S)^b):=by funext R;simp [Set.indicator]
  rw [H,lintegral_indicator (conflict_no_insertion_measurable S hS),lintegral_const,Measure.restrict_apply_univ,
    conflict_no_insertion_measure μ S hS]

theorem conflict_ENNReal_moment (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀m:ℕ,∀p:ℝ≥0∞,p≤1→p^b*(1-p)^m≤C*((m+1:ℕ):ℝ≥0∞)^(-b):=by
  obtain ⟨C,hC,H⟩:=conflict_exponential_moment b hb
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun m p hp=>?_⟩
  have hp':p≠⊤:=ne_top_of_le_ne_top (by norm_num) hp
  have hpR:p.toReal≤1:=by simpa using ENNReal.toReal_mono (by norm_num: (1:ℝ≥0∞)≠⊤) hp
  have hs:(1-p).toReal=1-p.toReal:=by rw [ENNReal.toReal_sub_of_le hp (by norm_num),ENNReal.toReal_one]
  have h:=ENNReal.ofReal_le_ofReal (H m p.toReal ⟨ENNReal.toReal_nonneg,hpR⟩)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb.le,ENNReal.ofReal_toReal hp',
    ENNReal.ofReal_pow (sub_nonneg.mpr hpR),ENNReal.ofReal_mul hC.le] at h
  rw [←hs,ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num: (1:ℝ≥0∞)≠⊤) tsub_le_self)] at h
  have HM:ENNReal.ofReal (((m+1:ℕ):ℝ)^(-b))=((m+1:ℕ):ℝ≥0∞)^(-b):=by
    rw [←ENNReal.ofReal_rpow_of_pos (by positivity),ENNReal.ofReal_natCast]
  rwa [HM] at h

/-- Actual independent complement integration for the finite random
segment family of a retained sample. The only inputs are the finite
segment roster, its deterministic cardinal bound and the measurable
fresh-object conflict event. -/
theorem conflict_conditional_half_bound {X Ω ι γ:Type*}[MeasurableSpace X][MeasurableSpace Ω]
    [Fintype ι][Fintype γ][DecidableEq γ]
    (ν:Measure X)[IsProbabilityMeasure ν](μ:Measure Ω)[IsProbabilityMeasure μ]
    (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀(D:X→Finset γ)(S:X→γ→Set Ω)(M:ℕ),
      (∀x,(D x).card≤M)→(∀c,MeasurableSet {x|c∈D x})→
      (∀c,MeasurableSet {p:X×Ω|p.2∈S p.1 c})→
      (∫⁻p:X×(ι→Ω),∑c∈D p.1,if ∀i,p.2 i∉S p.1 c then (μ (S p.1 c))^b else 0
        ∂ν.prod (Measure.pi fun _=>μ))≤
          (M:ℝ≥0∞)*C*((Fintype.card ι+1:ℕ):ℝ≥0∞)^(-b):=by
  obtain ⟨C,hC,H⟩:=conflict_ENNReal_moment b hb
  refine ⟨C,hC,fun D S M hM hD hS=>?_⟩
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
  change (∫⁻p,V p ∂ν.prod (Measure.pi fun _=>μ))≤_
  rw [lintegral_prod _ hV.aemeasurable]
  have hInner:∀x,(∫⁻R:ι→Ω,V (x,R)∂Measure.pi (fun _=>μ))≤
      (M:ℝ≥0∞)*C*((Fintype.card ι+1:ℕ):ℝ≥0∞)^(-b):=by
    intro x
    change (∫⁻R:ι→Ω,∑c∈D x,if ∀i,R i∉S x c then (K c x)^b else 0∂Measure.pi (fun _=>μ))≤_
    have HM:∀c:γ,Measurable (fun R:ι→Ω=>if ∀i,R i∉S x c then (K c x)^b else 0):=by
      intro c
      exact measurable_const.piecewise (conflict_no_insertion_measurable (S x c) (hSm x c)) measurable_const
    rw [lintegral_finsetSum _ (fun c _=>HM c)]
    have hEq:∀c:γ,(∫⁻R:ι→Ω,(if ∀i,R i∉S x c then (K c x)^b else 0)∂Measure.pi (fun _=>μ))=
      (K c x)^b*(1-K c x)^(Fintype.card ι):=fun c=>conflict_no_insertion_expectation μ (S x c) (hSm x c) b
    simp_rw [hEq]
    calc
      _≤∑c∈D x,C*((Fintype.card ι+1:ℕ):ℝ≥0∞)^(-b):=Finset.sum_le_sum (fun c _=>H _ _ (by simpa [K] using measure_mono (μ:=μ) (Set.subset_univ (S x c))))
      _≤_:=by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
        exact mul_le_mul' (mul_le_mul' (by exact_mod_cast hM x) le_rfl) le_rfl
  exact (lintegral_mono hInner).trans_eq (by simp)

end
end R604
