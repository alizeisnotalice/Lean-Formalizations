module
public import R564R566.FiniteRecurrence
public import R564R566.FiniteRecGeneralAux
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology
open Finset MeasureTheory Filter
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {X E α:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]

def TableAdmitsDecay (a:α→ℤ) (base step:E→X) (q:X→ZMod p) : Prop :=
  ∀ w:PMF E,(∀ e,e∈w.support) → ∃ρ:ℝ,0≤ρ ∧ ρ<1 ∧ ∀ (n:ℕ) (c:Fin n→ZMod p) (F:∀i:α,(Fin n→finiteColumnAlphabet a base step i)→ℂ),
    (∀i v,‖F i v‖≤1) → ‖tableTensor w (finiteTableRow a base step) (q∘step) c F‖≤ρ^(univ.filter fun j=>c j≠0).card

theorem ordered_table_admits_decay (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (w:PMF E)
    {N:ℕ} {e:Fin N→E} {sign:Fin N→Bool} (h:orderedTableWord w (finiteTableRow a base step) (q∘step) N e sign) : TableAdmitsDecay a base step q := by
  intro W hW
  exact actual_table_tensor_decay W _ _ ⟨fun j=>hW _,h.2⟩

theorem decay_has_nonzero_step (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (hq:q 0=0)
    (w:PMF E) (hw:∀ e,e∈w.support) (hDecay:TableAdmitsDecay a base step q) : ∃ e:E,step e≠0 := by
  by_contra! hn
  obtain ⟨ρ,hρ,hρ1,hT⟩:=hDecay w hw
  have h1 : (1:ZMod p)≠0 := one_ne_zero
  have h := hT 1 (fun _=>1) (fun _ _=>1) (by simp)
  rw [←table_mass_bias a base step w (q∘step) 1] at h
  have he : ∀x:Fin 1→E,tableLabelSum (q∘step) x=0 := by intro x; simp [tableLabelSum,hn,hq]
  have hB : labelBias (rowPi w 1) (tableLabelSum (q∘step)) (fun _=>1) 1 = 1 := by
    simp only [labelBias,he,mul_zero,AddChar.map_zero_eq_one,Complex.ofReal_one,mul_one]
    change pmfExpectC (rowPi w 1) (fun _=>1)=1
    rw [pmfExpectC]
    simp only [mul_one,←Complex.ofReal_sum,Cslib.Probability.PMF.sum_toReal,Complex.ofReal_one]
  rw [hB,norm_one] at h
  simp [h1] at h
  linarith

theorem lemma_finite_recurrence (α:Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) :
    ∃ c:ℝ,0<c ∧ ∀ (p:ℕ) [Fact p.Prime] (X E:Type*) [AddCommGroup X] [Fintype E]
      (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (hq:q 0=0) (e0:E) (_h0:step e0=0)
      (w:PMF E) (hw:∀e,e∈w.support),
      TableAdmitsDecay a base step q →
      ∃ R:ℕ, ∀ r≥R,∀ {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction (Fin r→X) Ω μ) (A:Set Ω), MeasurableSet A → δ≤μ.real A →
        ∀ b:ZMod p, ∃ h:Fin r→X, h≠0 ∧ (∀j,∃ e:E, h j=step e) ∧
            (∑j,q (h j))=b ∧ c≤actionRec V A a h := by
  classical
  obtain ⟨M,hM,hG⟩:=density_HJ_random_groups δ hδ α
  let η : ℝ := δ/(2*((Fintype.card α+1:ℕ)^M:ℝ))
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := by
    unfold η
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : (1:ℕ)≤(Fintype.card α+1)^M := Nat.one_le_pow _ _ (by omega)
    have hcast : (1:ℝ)≤(((Fintype.card α+1)^M:ℕ):ℝ) := by exact_mod_cast hh
    push_cast at hcast
    push_cast

    linarith
  refine ⟨η/4,by positivity,?_⟩
  intro p hp X E _ _ a base step q hq e0 h0 w hw hDecay
  have hNon := decay_has_nonzero_step a base step q hq w hw hDecay
  let ε : ℝ := η/(8*(p:ℝ))
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (hp.out).pos
  have hε:0<ε := div_pos hη (mul_pos (by norm_num) hp0)
  let W : Finset (Fin M)→PMF E := fun J=>selectedRowPMF hM w J e0
  have hFull : ∀ J:Finset (Fin M),J.Nonempty → ∀ x,x∈(W J).support :=
    fun J hJ=>selectedRow_fullSupport hM w hw J hJ e0
  have hSmall : ∀ J:Finset (Fin M),∃ R:ℕ,J.Nonempty→∀ r ≥ R,
      (∀ (c:Fin r→ZMod p) (F:∀ i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
      (∀ i v,‖F i v‖≤1) → (∀j,c j≠0) → ‖tableTensor (W J) (finiteTableRow a base step) (q∘step) c F‖≤ε) ∧
      pmfEvent (rowPi (W J) r) (fun e=>∀j,step (e j)=0)≤ε := by
    intro J; by_cases hJ:J.Nonempty
    · obtain ⟨R,hR⟩:=label_decay_and_bad_small_general a base step q (W J) (hFull J hJ) hNon (hDecay _ (hFull J hJ)) ε hε
      exact ⟨R,fun _=>hR⟩
    · exact ⟨0,fun hn=>False.elim (hJ hn)⟩
  choose threshold hthreshold using hSmall
  let R : ℕ := (Finset.univ : Finset (Finset (Fin M))).sup threshold
  refine ⟨R,?_⟩
  intro r hr Ω _ μ _ V A hA hAM b
  obtain ⟨J,hJ,hAvg⟩:=hG μ r V A hA hAM a step e0 h0 w
  have hR : threshold J≤r := (Finset.le_sup (f:=threshold) (mem_univ J)).trans hr
  obtain ⟨hT,hBad⟩:=hthreshold J hJ r hR
  let C : (Fin r→E)→ℝ := fun x=>actionRec V A a (tableStepVec step x)
  let ω:=rowPi (W J) r
  let L := tableLabelSum (q∘step) (r:=r)
  have hBias : ∀ c:ZMod p,c≠0→‖labelBias ω L C c‖≤ε := by
    intro c hc
    exact fixed_tensor_correlation_bound r V hA a base step (W J) (q∘step) c ε (fun F hF=>hT _ F hF (fun _=>hc))
  have hMass : ∀ c:ZMod p,c≠0→‖labelBias ω L (fun _=>1) c‖≤ε := by
    intro c hc
    change ‖labelBias (rowPi (W J) r) (tableLabelSum (q∘step)) (fun _=>1) c‖≤ε
    rw [table_mass_bias a base step]
    exact hT _ _ (by simp) (fun _=>hc)
  obtain ⟨v,hv,hNon,hb,hc⟩:=finite_selection ω L b C (fun x=>∀j,step (x j)=0) η hη hη1
    (fun x=>⟨actionRec_nonneg _ _ _ _,actionRec_le_one _ _ _ _⟩) hAvg hBias hMass hBad
  refine ⟨tableStepVec step v,?_,fun j=>⟨v j,rfl⟩,hb,hc⟩
  intro he; apply hNon; intro j; exact congrFun he j

end PTZ.R564R566
