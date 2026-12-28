module
public import R564R566.TableFiniteRec
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology
open Finset MeasureTheory Filter
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {X E α:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]

theorem label_decay_and_bad_small_general (a:α→ℤ) (base step:E→X) (q:X→ZMod p)
    (w:PMF E) (hw:∀e,e∈w.support) (hNon:∃e:E,step e≠0)
    (hDecay:∃ ρ:ℝ,0≤ρ ∧ ρ<1 ∧ ∀ (n:ℕ) (c:Fin n→ZMod p) (F:∀i:α,(Fin n→finiteColumnAlphabet a base step i)→ℂ),
      (∀i v,‖F i v‖≤1)→‖tableTensor w (finiteTableRow a base step) (q∘step) c F‖≤ρ^(univ.filter fun j=>c j≠0).card) (ε:ℝ) (hε:0<ε) :
    ∃ R:ℕ,∀ r≥R, (∀ (c:Fin r→ZMod p) (F:∀ i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
      (∀ i v,‖F i v‖≤1) → (∀j,c j≠0) → ‖tableTensor w (finiteTableRow a base step) (q∘step) c F‖≤ε) ∧
      pmfEvent (rowPi w r) (fun e=>∀j,step (e j)=0)≤ε := by
  obtain ⟨ρ,hρ,hρ1,hT⟩:=hDecay
  obtain ⟨j,hj⟩:=hNon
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
