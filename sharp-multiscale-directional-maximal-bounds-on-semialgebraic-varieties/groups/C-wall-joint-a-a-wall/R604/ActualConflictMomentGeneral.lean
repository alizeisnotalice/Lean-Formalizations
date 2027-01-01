module
public import R604.ActualConflictCostMeasurable

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

/-- Finite measurable marked segment family. A retained segment's
endpoint data and conflict event depend only on the retained objects.
The witness hypothesis is precisely the actual four-object geometry
and absence of insertions (not an expected-moment hypothesis). -/
structure ConflictSampleModel (β Ω γ:Type*)[Fintype β][DecidableEq β][MeasurableSpace Ω]
    [Fintype γ][DecidableEq γ] where
  groups: (H:Finset β)→(H→Ω)→Finset γ
  bad: (H:Finset β)→(H→Ω)→γ→Set Ω
  groups_meas:∀(H:Finset β) c,MeasurableSet {x|c∈groups H x}
  bad_meas:∀(H:Finset β) c,MeasurableSet {p:(H→Ω)×Ω|p.2∈bad H p.1 c}
  witnesses:∀x:β→Ω,∀c∈groups Finset.univ (fun i=>x i),
    ∃W:Finset β,W.card≤4∧∀H:Finset β,W⊆H→
      c∈groups H (fun i=>x i)∧
      bad H (fun i=>x i) c=bad Finset.univ (fun i=>x i) c∧
      ∀i∉H,x i∉bad H (fun i=>x i) c

def ConflictSampleModel.halfCost {β Ω γ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    [Fintype γ][DecidableEq γ] (D:ConflictSampleModel β Ω γ) (μ:Measure Ω) (b:ℝ)(H:Finset β)
    (x:β→Ω):ℝ≥0∞:=
  conflictConditionalCost (ι:={i:β // i∉H}) μ (D.groups H) (D.bad H) b
    ((fun i:H=>x i),(fun i:{i:β // i∉H}=>x i))

theorem ConflictSampleModel.halfCost_measurable {β Ω γ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    [Fintype γ][DecidableEq γ] (D:ConflictSampleModel β Ω γ) (μ:Measure Ω)[IsProbabilityMeasure μ] (b:ℝ)(H:Finset β):
    Measurable (D.halfCost μ b H):=by
  apply (conflictConditionalCost_measurable μ b (D.groups H) (D.bad H) (D.groups_meas H) (D.bad_meas H)).comp
  exact (Measurable.of_eval (fun i:H=>measurable_pi_apply i.val)).prodMk
    (Measurable.of_eval (fun i:{i:β // i∉H}=>measurable_pi_apply i.val))

theorem ConflictSampleModel.halfCost_bound {β Ω γ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    [Fintype γ][DecidableEq γ] (μ:Measure Ω)[IsProbabilityMeasure μ] (b:ℝ)(hb:0<b):
    ∀(C:ℝ≥0∞)(HC:∀m:ℕ,∀p:ℝ≥0∞,p≤1→p^b*(1-p)^m≤C*((m+1:ℕ):ℝ≥0∞)^(-b))
      (D:ConflictSampleModel β Ω γ)(H:Finset β)(M:ℕ)
      (hM:∀x,(D.groups H x).card≤M),
      (∫⁻x,D.halfCost μ b H x∂Measure.pi (fun _=>μ))≤
        (M:ℝ≥0∞)*C*((Fintype.card β-H.card+1:ℕ):ℝ≥0∞)^(-b):=by
  intro C HC D H M hM
  -- The same scalar C applies to every H: direct conditional proof.
  let ν:Measure (H→Ω):=Measure.pi (fun _=>μ)
  let η:Measure ({i:β // i∉H}→Ω):=Measure.pi (fun _=>μ)
  let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:β=>Ω) (fun i=>i∈H)
  have he:MeasurePreserving e (Measure.pi (fun _=>μ)) (ν.prod η):=by
    have H0:=measurePreserving_piEquivPiSubtypeProd (fun _:β=>μ) (fun i=>i∈H)
    have hF:(Subtype.fintype (fun i:β=>i∈H):Fintype ↥H)=Finset.Subtype.fintype H:=Subsingleton.elim _ _
    rw [hF] at H0
    simpa [e,ν,η] using H0
  let F:=conflictConditionalCost (ι:={i:β // i∉H}) μ (D.groups H) (D.bad H) b
  have hF:Measurable F:=conflictConditionalCost_measurable μ b _ _ (D.groups_meas H) (D.bad_meas H)
  have hEq:D.halfCost μ b H=F∘e:=rfl
  rw [hEq]
  change (∫⁻x,F (e x)∂Measure.pi (fun _=>μ))≤_
  rw [he.lintegral_comp_emb e.measurableEmbedding]
  change (∫⁻p,F p∂ν.prod η)≤_
  rw [lintegral_prod _ hF.aemeasurable]
  have hCard:Fintype.card {i:β // i∉H}=Fintype.card β-H.card:=by
    rw [Fintype.card_subtype_compl]
    simp
  have hInner:∀x,(∫⁻R,F (x,R)∂η)≤(M:ℝ≥0∞)*C*((Fintype.card β-H.card+1:ℕ):ℝ≥0∞)^(-b):=by
    intro x
    change (∫⁻R,∑c∈D.groups H x,if ∀i,R i∉D.bad H x c then (μ (D.bad H x c))^b else 0∂η)≤_
    have hS:∀c,MeasurableSet (D.bad H x c):=fun c=>(D.bad_meas H c).preimage (measurable_const.prodMk measurable_id)
    have HM:∀c:γ,Measurable (fun R:({i:β // i∉H}→Ω)=>if ∀i,R i∉D.bad H x c then (μ (D.bad H x c))^b else 0):=
      fun c=>measurable_const.piecewise (conflict_no_insertion_measurable _ (hS c)) measurable_const
    rw [lintegral_finsetSum _ (fun c _=>HM c)]
    have hE:∀c:γ,(∫⁻R,if ∀i,R i∉D.bad H x c then (μ (D.bad H x c))^b else 0∂η)=
        (μ (D.bad H x c))^b*(1-μ (D.bad H x c))^(Fintype.card {i:β // i∉H}):=
      fun c=>conflict_no_insertion_expectation μ _ (hS c) b
    simp_rw [hE,hCard]
    calc
      _≤∑c∈D.groups H x,C*((Fintype.card β-H.card+1:ℕ):ℝ≥0∞)^(-b):=
        Finset.sum_le_sum (fun c _=>HC _ _ (by simpa using measure_mono (μ:=μ) (Set.subset_univ (D.bad H x c))))
      _≤_:=by rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc];exact mul_le_mul' (mul_le_mul' (by exact_mod_cast hM x) le_rfl) le_rfl
  exact (lintegral_mono hInner).trans_eq (by simp [ν])

theorem ConflictSampleModel.pointwise_half {β Ω γ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    [Fintype γ][DecidableEq γ] (D:ConflictSampleModel β Ω γ) (μ:Measure Ω) (b:ℝ)
    (hR:16≤Fintype.card β)(x:β→Ω):
    (((Finset.univ:Finset β).powersetCard (Fintype.card β/2)).card:ℝ≥0∞)*
      (∑c∈D.groups Finset.univ (fun i=>x i),(μ (D.bad Finset.univ (fun i=>x i) c))^b)≤
      256*∑H∈(Finset.univ:Finset β).powersetCard (Fintype.card β/2),D.halfCost μ b H x:=by
  let R:Finset β:=Finset.univ
  let C:=D.groups R (fun i=>x i)
  let w:=fun c=>(μ (D.bad R (fun i=>x i) c))^b
  let W:=fun c=>if hc:c∈C then Classical.choose (D.witnesses x c hc) else ∅
  have hW:∀c∈C,W c⊆R∧(W c).card≤4:=by
    intro c hc
    unfold W
    rw [dif_pos hc]
    exact ⟨Finset.subset_univ _,(Classical.choose_spec (D.witnesses x c hc)).1⟩
  let Good:=fun H c=>D.bad H (fun i=>x i) c=D.bad R (fun i=>x i) c∧∀i∉H,x i∉D.bad H (fun i=>x i) c
  have H:=conflict_half_average R (by simpa [R] using hR) C (fun H=>D.groups H (fun i=>x i)) w W hW Good
    (by
      intro c hc H hH hs
      exact (Classical.choose_spec (D.witnesses x c hc)).2 H (by simpa [W,hc] using hs))
  rw [←Finset.card_univ (α:=β)]
  refine H.trans ?_
  simp only [R,Finset.card_univ]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro H hH
  unfold ConflictSampleModel.halfCost conflictConditionalCost
  apply Finset.sum_le_sum
  intro c hc
  by_cases hg:Good H c
  · rw [if_pos hg,if_pos (fun i:{i:β // i∉H}=>hg.2 i i.property)]
    rw [hg.1]
  · rw [if_neg hg]
    exact zero_le

end
end R604
