module
public import R564R566.BMActual
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
open Cslib.PCP

namespace PTZ.R564R566

variable {p : ℕ} [Fact p.Prime] {P E : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype E] {Q : P→Type*} [∀ i,Fintype (Q i)]

def tableGame (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p) :
    GeneralizedXORGame p P Q :=
  ⟨w.map (fun e=>(row e,label e))⟩

def orderedTableWord (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    (N : ℕ) (e : Fin N→E) (sign : Fin N→Bool) : Prop :=
  (∀ j,e j∈w.support) ∧
  (∑ j, if sign j then label (e j) else -label (e j)) ≠ 0 ∧
  (∀ i,FreeGroup.mk (List.ofFn fun j : Fin N => (row (e j) i,sign j))=1)

theorem tableWord_to_contradiction (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    {N : ℕ} {e : Fin N→E} {sign : Fin N→Bool} (h : orderedTableWord w row label N e sign) :
    Nonempty (OrderedContradiction (tableGame w row label) N) := by
  refine ⟨⟨fun j => (row (e j),label (e j)), sign, ?_, h.2.1, h.2.2⟩⟩
  intro j
  change (row (e j),label (e j)) ∈ (w.map fun e=>(row e,label e)).support
  rw [PMF.support_map]
  exact ⟨e j,h.1 j,rfl⟩

theorem complex_pmf_sum_map {A B : Type*} [Fintype A] [Fintype B]
    (w : PMF A) (f : A→B) (G : B→ℂ) :
    (∑ b, ((w.map f b).toReal : ℂ)*G b) = ∑ a, ((w a).toReal:ℂ)*G (f a) := by
  classical
  simp only [Cslib.Probability.PMF.map_apply_toReal,Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b hb hba
    simp [hba,Ne.symm hba]
  · simp

def tableTensor (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    {n : ℕ} (a : Fin n→ZMod p) (F : ∀ i,(Fin n→Q i)→ℂ) : ℂ :=
  ∑ e : Fin n→E,
    (((∏ j, (w (e j)).toReal : ℝ)):ℂ) *
      (∏ j, ZMod.stdAddChar (a j*label (e j))) *
      (∏ i, F i (fun j=>row (e j) i))

theorem tableTensor_eq (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    {n : ℕ} (a : Fin n→ZMod p) (F : ∀ i,(Fin n→Q i)→ℂ) :
    tableTensor w row label a F = (tableGame w row label).tensorBias (fun j =>-a j) F := by
  classical
  let f : E→(∀ i,Q i)×ZMod p := fun e=>(row e,label e)
  let G : (Fin n→(∀ i,Q i)×ZMod p)→ℂ := fun q=>
    (∏ j,ZMod.stdAddChar (a j*(q j).2))*(∏ i,F i (fun j=>(q j).1 i))
  let π := Cslib.Probability.PMF.pi (fun _ : Fin n=>w)
  have hmap := Cslib.Probability.PMF.pi_map (p:=fun _ : Fin n=>w) (f:=fun _ : Fin n=>f)
  have h := complex_pmf_sum_map π (fun e j=>f (e j)) G
  rw [←hmap] at h
  dsimp only [π] at h
  simp only [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod] at h
  unfold tableTensor GeneralizedXORGame.tensorBias tableGame
  simp only [neg_mul,neg_neg]
  simpa only [G,f,←mul_assoc] using h.symm

theorem actual_table_tensor_decay (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    {N : ℕ} {e : Fin N→E} {sign : Fin N→Bool} (h : orderedTableWord w row label N e sign) :
    ∃ ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀ (n : ℕ) (a : Fin n→ZMod p) (F : ∀ i,(Fin n→Q i)→ℂ),
      (∀ i x,‖F i x‖≤1) →
        ‖tableTensor w row label a F‖≤ρ^(univ.filter fun j=>a j≠0).card := by
  obtain ⟨R⟩ := tableWord_to_contradiction w row label h
  obtain ⟨ε,hε,hε1,hB⟩ := GeneralizedXORGame.exists_tensorBias_le_pow_of_orderedContradiction _ R
  refine ⟨1-ε,by linarith,by linarith,?_⟩
  intro n a F hF
  rw [tableTensor_eq]
  apply hB n _ _ (by simp) F hF

end PTZ.R564R566
