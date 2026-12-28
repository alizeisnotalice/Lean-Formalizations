module
public import R564R566.DHJReceiver
public import R564R566.LabelFourier
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {X E α Ω:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def finiteTableColumns (a : α→ℤ) (base step : E→X) (e:E) (i:α) : X := base e+a i • step e

def tableLabelSum {r:ℕ} (lab:E→ZMod p) (e:Fin r→E) : ZMod p := ∑l,lab (e l)

def tableStepVec {r:ℕ} (step:E→X) (e:Fin r→E) : Fin r→X := fun l=>step (e l)

def tableBaseVec {r:ℕ} (base:E→X) (e:Fin r→E) : Fin r→X := fun l=>base (e l)

def rowPi (w : PMF E) (r:ℕ) : PMF (Fin r→E) := Cslib.Probability.PMF.pi fun _=>w

theorem tableColumnVec_eq {r:ℕ} (a:α→ℤ) (base step:E→X) (e:Fin r→E) (i:α) :
    (fun l=>finiteTableColumns a base step (e l) i)=a i • tableStepVec step e+tableBaseVec base e := by
  funext l; exact add_comm _ _

theorem product_eventIndicator {I : Type*} [Fintype I] (A : I→Set Ω) (x:Ω) :
    (∏i,eventIndicator (A i) x)=eventIndicator (⋂i,A i) x := by
  classical
  by_cases h : ∀i,x∈A i
  · have hI : x∈⋂i,A i := mem_iInter.mpr h
    simp [eventIndicator,h,hI]
  · push_neg at h
    obtain ⟨i,hi⟩:=h
    have hI : x∉⋂i,A i := fun H=>hi (mem_iInter.mp H i)
    have h0 : eventIndicator (A i) x=0 := by simp [eventIndicator,hi]
    rw [prod_eq_zero (mem_univ i) h0]
    simp [eventIndicator,hI]

def shiftedTableEvent {r:ℕ} (V : ProbabilityAction (Fin r→X) Ω μ) (A : Set Ω)
    (a:α→ℤ) (base step:E→X) (e:Fin r→E) : Set Ω :=
  V.shift (tableBaseVec base e) ⁻¹' actionRecEvent V A a (tableStepVec step e)

theorem table_event_product {r:ℕ} (V : ProbabilityAction (Fin r→X) Ω μ) (A : Set Ω)
    (a:α→ℤ) (base step:E→X) (e:Fin r→E) (x:Ω) :
    (∏i,eventIndicator A (V.shift (fun l=>finiteTableColumns a base step (e l) i) x)) =
      eventIndicator (shiftedTableEvent V A a base step e) x := by
  classical
  have he : (⋂i, V.shift (fun l=>finiteTableColumns a base step (e l) i) ⁻¹' A) =
      shiftedTableEvent V A a base step e := by
    ext y; simp only [mem_iInter,shiftedTableEvent,actionRecEvent,Set.mem_preimage]
    simp_rw [tableColumnVec_eq,V.shift_add]
  rw [←he,←product_eventIndicator]
  apply prod_congr rfl; intro i hi
  by_cases h : V.shift (fun l=>finiteTableColumns a base step (e l) i) x∈A <;> simp [eventIndicator,h]

theorem shiftedTableEvent_measure {r:ℕ} (V : ProbabilityAction (Fin r→X) Ω μ) {A : Set Ω} (hA:MeasurableSet A)
    (a:α→ℤ) (base step:E→X) (e:Fin r→E) :
    μ.real (shiftedTableEvent V A a base step e)=actionRec V A a (tableStepVec step e) :=
  (V.preserving _).measureReal_preimage (actionRec_measurable V hA a _).nullMeasurableSet

def finiteColumnAlphabet (a:α→ℤ) (base step:E→X) (i:α) := Set.range (fun e=>finiteTableColumns a base step e i)

instance finiteColumnAlphabet_finite (a:α→ℤ) (base step:E→X) (i:α) : Finite (finiteColumnAlphabet a base step i) :=
  Set.Finite.to_subtype (Set.finite_range _)

noncomputable instance finiteColumnAlphabet_fintype (a:α→ℤ) (base step:E→X) (i:α) : Fintype (finiteColumnAlphabet a base step i) := Fintype.ofFinite _

def finiteTableRow (a:α→ℤ) (base step:E→X) (e:E) (i:α) : finiteColumnAlphabet a base step i :=
  ⟨finiteTableColumns a base step e i,⟨e,rfl⟩⟩

theorem stdChar_finset_sum {I:Type*} (S:Finset I) (f:I→ZMod p) :
    ZMod.stdAddChar (∑i∈S,f i)=∏i∈S,ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [AddChar.map_zero_eq_one]
  | @insert i S hi ih=>rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem table_integrated_bias {r:ℕ} (V : ProbabilityAction (Fin r→X) Ω μ) {A : Set Ω} (hA:MeasurableSet A)
    (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p) (c:ZMod p) :
    labelBias (rowPi w r) (tableLabelSum lab) (fun e=>actionRec V A a (tableStepVec step e)) c =
      ∫ x,tableTensor w (finiteTableRow a base step) lab (fun _ : Fin r=>c)
        (fun i v=>(eventIndicator A (V.shift (fun j=>(v j).val) x):ℂ)) ∂μ := by
  classical
  unfold tableTensor labelBias pmfExpectC rowPi tableLabelSum
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod,Finset.mul_sum,stdChar_finset_sum]
  simp only [finiteTableRow]
  simp_rw [←Complex.ofReal_prod,table_event_product]
  -- Integrate the genuine common-shift event against the constant field character.
  let K : (Fin r→E)→ℂ := fun e=>((∏j,(w (e j)).toReal:ℝ):ℂ)*(∏j,ZMod.stdAddChar (c*lab (e j)))
  have hMeas : ∀e:Fin r→E,MeasurableSet (shiftedTableEvent V A a base step e) :=
      fun e=>(V.preserving _).measurable (actionRec_measurable V hA a _)
  have hInt : ∀ e : Fin r→E,Integrable (fun x=>K e*(eventIndicator (shiftedTableEvent V A a base step e) x:ℂ)) μ := by
    intro e
    exact ((eventIndicator_integrable (μ:=μ) (hMeas e)).ofReal).const_mul _
  rw [integral_finsetSum _ (fun e he=>hInt e)]
  apply sum_congr rfl; intro e he
  rw [integral_const_mul,integral_complex_ofReal,eventIndicator_integral (hMeas e),shiftedTableEvent_measure V hA]
  unfold K
  ring

theorem table_correlation_decay (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (ρ:ℝ) (hρ:0≤ρ) (hT:∀ (r:ℕ) (c:Fin r→ZMod p) (F:∀i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
      (∀i x,‖F i x‖≤1) → ‖tableTensor w (finiteTableRow a base step) lab c F‖≤ρ^(univ.filter fun j=>c j≠0).card) :
    ∀(r:ℕ) (V : ProbabilityAction (Fin r→X) Ω μ) {A : Set Ω},MeasurableSet A → ∀c:ZMod p,c≠0→
      ‖labelBias (rowPi w r) (tableLabelSum lab) (fun e=>actionRec V A a (tableStepVec step e)) c‖≤ρ^r := by
  intro r V A hA c hc
  rw [table_integrated_bias V hA]
  have hBound : ∀ x : Ω,‖tableTensor w (finiteTableRow a base step) lab (fun _ : Fin r=>c)
      (fun (i:α) v=>(eventIndicator A (V.shift (fun j=>(v j).val) x):ℂ))‖≤ρ^r := by
    intro x
    have h := hT r (fun _=>c) (fun i v=>(eventIndicator A (V.shift (fun j=>(v j).val) x):ℂ)) (fun i v=>by
      rw [Complex.norm_real,Real.norm_of_nonneg (eventIndicator_nonneg _ _)]; exact eventIndicator_le_one _ _)
    simpa [hc] using h
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ hBound))

end PTZ.R564R566
