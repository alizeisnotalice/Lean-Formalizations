module
public import R564R566.RecurrenceTensorBlock
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

universe u

def recDensity (m:ℕ) : ℝ := 1/(m+1:ℝ)

def ValidRecConstant (l m:ℕ) (c:ℝ) : Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (X E:Type) [AddCommGroup X] [Fintype E]
    (a:Fin (l+1) → ℤ) (base step:E → X) (q:X → ZMod p) (hq:q 0=0) (e0:E) (_h0:step e0=0)
    (w:PMF E) (hw:∀e,e∈w.support),TableAdmitsDecay a base step q  → 
      ∃ R:ℕ, ∀ r≥R,∀ {Ω:Type u} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction (Fin r → X) Ω μ) (A:Set Ω), MeasurableSet A  →  recDensity m≤μ.real A  → 
        ∀ b:ZMod p, ∃ h:Fin r → X, h≠0 ∧ (∀j,∃ e:E, h j=step e) ∧
            (∑j,q (h j))=b ∧ c≤actionRec V A a h

theorem rec_constant_choice : ∃ C:ℕ → ℕ → ℝ,∀l m,0 < C l m ∧ ValidRecConstant.{u} l m (C l m) := by
  have H : ∀ l m,∃ c:ℝ,0 < c ∧ ValidRecConstant.{u} l m c := by
    intro l m
    obtain ⟨c,hc,hV⟩:=lemma_finite_recurrence (Fin (l+1)) (recDensity m)
      (by unfold recDensity; positivity) (by unfold recDensity; exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg m)))
    exact ⟨c,hc,hV⟩
  choose C hc using H
  exact ⟨C,hc⟩

def pullbackAction {G H Ω:Type*} [AddCommGroup G] [AddCommGroup H] [MeasurableSpace Ω]
    {μ:Measure Ω} (φ:G →+H) (V:ProbabilityAction H Ω μ) : ProbabilityAction G Ω μ where
  shift h:=V.shift (φ h)
  shift_zero x:=by rw [map_zero,V.shift_zero]
  shift_add h k x:=by rw [map_add,V.shift_add]
  preserving h:=V.preserving _

theorem pullbackAction_rec {G H Ω α:Type*} [AddCommGroup G] [AddCommGroup H] [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] {μ:Measure Ω} (φ:G →+H) (V:ProbabilityAction H Ω μ)
    (A:Set Ω) (a:α → ℤ) (h:G) :
    actionRec (pullbackAction φ V) A a h=actionRec V A a (φ h) := by
  unfold actionRec actionRecEvent
  simp [pullbackAction,map_zsmul]

structure RecurrenceBlock (w:ℝ) (K:ℕ) (C:ℕ → ℕ → ℝ) where
  m : ℕ
  digits : Finset (Fin m → ℤ)
  zero_mem : 0∈digits
  symm : ∀h∈digits,-h∈digits
  A : (Fin m → ℤ) → (Fin m → ℤ) → UnitAddCircle
  B : (Fin m → ℤ) → (Fin m → ℤ) → UnitAddCircle
  label : (Fin m → ℤ) → UnitAddCircle
  circuit : ∀h∈digits,∀x y,A (x+h) y-A x y+B x (y+h)-B x y=label h
  large : ∀h∈digits,h≠0 → 3*w/2≤‖label h‖
  uniformRec : ∀ l≤K,∀ s≤K,∀ {Ω:Type u} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (V:ProbabilityAction (Fin m → ℤ) Ω μ) (E:Set Ω),MeasurableSet E → recDensity s≤μ.real E → 
    ∃ h∈digits,h≠0 ∧ C l s≤actionRec V E (fun i:Fin (l+1)=>(i.val:ℤ)) h

theorem exists_recurrence_block (C:ℕ → ℕ → ℝ) (hC:∀l m,0 < C l m ∧ ValidRecConstant.{u} l m (C l m))
    (w:ℝ) (hw:0 < w) (hw1:w < 1/3) (K:ℕ) (hK:2≤K) : Nonempty (RecurrenceBlock.{u} w K C) := by
  classical
  obtain ⟨B,hB⟩:=exists_nat_gt (1/(1/2-3*w/2))
  obtain ⟨p,hp,hp2,hpB,S,h0,hSym,hDecay⟩:=arbitrarily_large_actual_table K B hK
  letI : Fact p.Prime := ⟨hp⟩
  let d := 2*p-2
  let b : ZMod p := (p/2:ℕ)
  have hδ : 0<1/2-3*w/2 := by linarith
  have hpb : 1/(1/2-3*w/2)<(p:ℝ) := hB.trans (by exact_mod_cast hpB)
  have hP : 0<(p:ℝ) := by positivity
  have hLarge : 3*w/2≤1/2-1/(p:ℝ) := by
    have hh := (div_lt_iff₀ hδ).mp hpb
    have ht : 1/(p:ℝ)<1/2-3*w/2 := (div_lt_iff₀ hP).mpr (by linarith)
    linarith
  have hLabel : 3*w/2≤‖ZMod.toAddCircle b‖ := halfPrime_label_large hp2 hLarge
  have hq0 : labelQ p (0:Lattice d)=0 := by simpa using (direction_diag hp2 (0:Lattice d) 0).2
  let e0 : S := ⟨physicalZero d,h0⟩
  letI : Nonempty S := ⟨e0⟩
  let W := Cslib.Probability.PMF.uniformOfFintype S
  have hFull : ∀e,e∈W.support := by
    intro e
    rw [PMF.mem_support_iff,Cslib.Probability.PMF.uniformOfFintype_apply]
    simp [Fintype.card_ne_zero]
  let a := fun l (i:Fin (l+1))=>(i.val:ℤ)
  have H : ∀ l m:Fin (K+1),∃ R:ℕ,∀ r≥R,∀ {Ω:Type u} [MeasurableSpace Ω]
        (μ:Measure Ω) [IsProbabilityMeasure μ] (V:ProbabilityAction (Fin r → Lattice d) Ω μ)
        (E:Set Ω),MeasurableSet E → recDensity m.val≤μ.real E → 
        ∀ b:ZMod p,∃ h:Fin r → Lattice d,h≠0 ∧ (∀j,∃ e:S,h j=physicalStep e.val) ∧
           (∑j,labelQ p (h j))=b ∧ C l.val m.val≤actionRec V E (a l.val) h := by
    intro l m
    exact (hC l.val m.val).2 p _ _ (a l.val) (fun e:S=>e.val.1)
      (fun e:S=>physicalStep e.val) (labelQ p) hq0 e0 (physicalZero_step d) W hFull (hDecay _ (by omega))
  choose R hR using H
  let r := 1+(univ : Finset (Fin (K+1)×Fin (K+1))).sup (fun lm=>R lm.1 lm.2)
  refine ⟨{
    m:=tensorBlockDim r d
    digits:=tensorRecDigits p r S w
    zero_mem:=tensorRecDigits_zero h0 _
    symm:=fun h hh=>tensorRecDigits_neg hp2 hSym hh
    A:=tensorBlockA p r
    B:=tensorBlockB p r
    label:=tensorBlockLabel p r
    circuit:=fun h hh x y=>tensor_circuit hp2 hh x y
    large:=fun h hh hn=>(mem_filter.mp hh).2.resolve_left hn
    uniformRec:=?_ }⟩
  intro l hl m hm Ω _ μ _ V E hE hEM
  let i:Fin (K+1) := ⟨l,by omega⟩
  let j:Fin (K+1) := ⟨m,by omega⟩
  have hr : R i j≤r := (le_sup (f:=fun lm:Fin (K+1)×Fin (K+1)=>R lm.1 lm.2) (mem_univ (i,j))).trans (by dsimp [r]; omega)
  obtain ⟨h,hn,hstep,hlab,hRec⟩ := hR i j r hr μ
      (pullbackAction (tensorPackAdd r d).toAddMonoidHom V) E hE hEM b
  choose e he using hstep
  refine ⟨tensorPack r d h,?_,?_,?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨e,mem_univ _,?_⟩,Or.inr ?_⟩
    · congr 1; funext j; exact (he j).symm
    · rw [tensorBlockLabel_pack,hlab]; exact hLabel
  · intro heq
    apply hn
    have he : tensorPackAdd r d h=tensorPackAdd r d 0 := by
      rw [map_zero]
      exact heq
    exact (tensorPackAdd r d).injective he
  · rw [pullbackAction_rec] at hRec
    exact hRec

end PTZ.R564R566
