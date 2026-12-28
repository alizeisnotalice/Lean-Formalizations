module
public import R564R566.FiniteSelect
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology
open Finset MeasureTheory Filter
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {X E α:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]

theorem table_mass_bias {r:ℕ} (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p) (c:ZMod p) :
    labelBias (rowPi w r) (tableLabelSum lab) (fun _=>1) c =
      tableTensor w (finiteTableRow a base step) lab (fun _ : Fin r=>c) (fun _ _=>1) := by
  unfold labelBias pmfExpectC rowPi tableLabelSum tableTensor
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod,Complex.ofReal_one,mul_one,Finset.mul_sum,stdChar_finset_sum]
  simp

theorem pmfEvent_lt_one_of_support {A:Type*} [Fintype A] (w:PMF A) (P:A→Prop) (h:∃a∈w.support,¬P a) : pmfEvent w P<1 := by
  classical
  obtain ⟨a,ha,hP⟩:=h
  unfold pmfEvent pmfExpectR
  calc
    _ < ∑ x,(w x).toReal := by
      apply sum_lt_sum
      · intro x hx
        by_cases hh:P x <;> simp [hh,ENNReal.toReal_nonneg]
      · refine ⟨a,mem_univ _,?_⟩
        simp only [hP,if_false,mul_zero]
        rw [PMF.mem_support_iff] at ha
        exact ENNReal.toReal_pos ha (w.apply_ne_top a)
    _ = 1 := Cslib.Probability.PMF.sum_toReal w

theorem pmfEvent_nonneg {A:Type*} [Fintype A] (w:PMF A) (P:A→Prop) : 0≤pmfEvent w P := by
  classical
  unfold pmfEvent pmfExpectR
  apply sum_nonneg; intro x hx
  have h : 0≤(if P x then (1:ℝ) else 0) := by split <;> norm_num
  exact mul_nonneg ENNReal.toReal_nonneg h

theorem ordered_has_nonzero_step (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (hq:q 0=0)
    (w:PMF E) {N:ℕ} {e:Fin N→E} {sign:Fin N→Bool}
    (h:orderedTableWord w (finiteTableRow a base step) (q∘step) N e sign) : ∃e:E,step e≠0 := by
  by_contra! hn
  apply h.2.1
  simp [Function.comp_def,hn,hq]

theorem label_decay_and_bad_small (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (hq:q 0=0)
    (w:PMF E) (hw:∀e,e∈w.support) {N:ℕ} {e:Fin N→E} {sign:Fin N→Bool}
    (hword:orderedTableWord w (finiteTableRow a base step) (q∘step) N e sign) (ε:ℝ) (hε:0<ε) :
    ∃ R:ℕ,∀ r≥R, (∀ (c:Fin r→ZMod p) (F:∀ i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
      (∀ i v,‖F i v‖≤1) → (∀j,c j≠0) → ‖tableTensor w (finiteTableRow a base step) (q∘step) c F‖≤ε) ∧
      pmfEvent (rowPi w r) (fun e=>∀j,step (e j)=0)≤ε := by
  obtain ⟨ρ,hρ,hρ1,hT⟩:=actual_table_tensor_decay w (finiteTableRow a base step) (q∘step) hword
  obtain ⟨j,hj⟩:=ordered_has_nonzero_step a base step q hq w hword
  let b:=pmfEvent w (fun e=>step e=0)
  have hb:0≤b:=pmfEvent_nonneg _ _
  have hb1:b<1:=pmfEvent_lt_one_of_support _ _ ⟨j,hw j,hj⟩
  have htρ := tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1
  have htb := tendsto_pow_atTop_nhds_zero_of_lt_one hb hb1
  obtain ⟨R,hR⟩:=eventually_atTop.mp ((tendsto_order.mp htρ).2 ε hε)
  obtain ⟨S,hS⟩:=eventually_atTop.mp ((tendsto_order.mp htb).2 ε hε)
  refine ⟨max R S,fun r hr=>⟨?_,?_⟩⟩
  · intro c F hF hc
    have hh := hT r c F hF
    have hc' : (univ.filter fun j=>c j≠0).card=r := by simp [hc]
    rw [hc'] at hh
    exact hh.trans (hR r (le_trans (le_max_left _ _) hr)).le
  · rw [pmfEvent_all_pi w (fun e=>step e=0) r]
    exact (hS r (le_trans (le_max_right _ _) hr)).le

end PTZ.R564R566
