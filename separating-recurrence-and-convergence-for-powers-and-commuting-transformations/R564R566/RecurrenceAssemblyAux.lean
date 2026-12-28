module
public import R564R566.RecurrenceBlockChoice
public import R564R566.FiniteBlockSequence
public import R564R566.ErgodicCorner
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

universe u

theorem recBlock_nonzero {w:ℝ} {K:ℕ} {C:ℕ→ℕ→ℝ} (B:RecurrenceBlock.{u} w K C) :
    ∃ h∈B.digits,h≠0 := by
  let Ω:=ULift.{u} Unit
  letI : MeasurableSpace Ω := ⊤
  let μ:Measure Ω := Measure.dirac (ULift.up ())
  letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let V : ProbabilityAction (Fin B.m→ℤ) Ω μ := {
    shift := fun _ x=>x
    shift_zero:=fun _=>rfl
    shift_add:=fun _ _ _=>rfl
    preserving:=fun _=>MeasurePreserving.id μ }
  obtain ⟨h,hh,hn,_⟩ := B.uniformRec 0 (Nat.zero_le _) 0 (Nat.zero_le _) μ V Set.univ
    MeasurableSet.univ (by simp [recDensity])
  exact ⟨h,hh,hn⟩

theorem recBlock_dim_pos {w:ℝ} {K:ℕ} {C:ℕ→ℕ→ℝ} (B:RecurrenceBlock.{u} w K C) : 0 < B.m := by
  obtain ⟨h,hh,hn⟩:=recBlock_nonzero B
  by_contra! he
  apply hn
  funext i
  exact False.elim (by have :=i.isLt; omega)

theorem choose_hexagon_parameters {β:ℝ} (hβ:0 < β) (hβ1:β < 1/12) :
    ∃ w ε:ℝ,0 < w ∧ w < 1/3 ∧ 0 < ε ∧ β≤(1-ε)*(3*w^2/4) := by
  have hs : Real.sqrt (4*β/3) < 1/3 := by
    apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr
    linarith
  obtain ⟨w,hw,hw'⟩ := exists_between hs
  have hwp : 0 < w := lt_of_le_of_lt (Real.sqrt_nonneg _) hw
  have hArea : β < 3*w^2/4 := by
    have hSq := Real.sq_sqrt (by positivity : 0≤4*β/3)
    nlinarith [sq_lt_sq' (by linarith [Real.sqrt_nonneg (4*β/3)]) hw]
  let ε := (1-β/(3*w^2/4))/2
  have ha : 0 < 3*w^2/4 := by positivity
  have he : 0 < ε := by
    dsimp [ε]
    have h := (div_lt_one ha).mpr hArea
    linarith
  refine ⟨w,ε,hwp,hw',he,?_⟩
  have hEq : (β/(3*w^2/4))*(3*w^2/4)=β := div_mul_cancel₀ _ ha.ne'
  dsimp [ε]
  nlinarith

theorem recDensity_arbitrarily_small {δ:ℝ} (hδ:0 < δ) :
    ∃m:ℕ,recDensity m≤δ := by
  obtain ⟨m,hm⟩:=exists_nat_gt (1/δ)
  refine ⟨m,?_⟩
  unfold recDensity
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_lt_iff₀ hδ).mp hm
  linarith

theorem recurrence_reverse {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (V:ProbabilityAction ℤ Ω μ) (A:Set Ω) (hA:MeasurableSet A) (k:ℕ) (n:ℤ) :
    actionRec V A (fun i:Fin (k+1)=>(i.val:ℤ)) (-n) =
      actionRec V A (fun i:Fin (k+1)=>(i.val:ℤ)) n := by
  let a:Fin (k+1)→ℤ := fun i=>i.val
  have hMeas := actionRec_measurable V hA a (-n)
  have hPre : V.shift ((k:ℤ)*n) ⁻¹' actionRecEvent V A a (-n) = actionRecEvent V A a n := by
    ext x
    simp only [Set.mem_preimage,actionRecEvent,mem_iInter]
    constructor
    · intro h i
      have hi := h i.rev
      rw [←V.shift_add] at hi
      have he : a i.rev • (-n)+(k:ℤ)*n=a i • n := by
        simp [a,Fin.val_rev,zsmul_eq_mul]
        have hh : (k+1-1-i.val:ℕ)=k-i.val := by omega
        rw [Int.natCast_sub (by omega)]
        ring
      rw [he] at hi;exact hi
    · intro h i
      have hi := h i.rev
      rw [←V.shift_add]
      have he : a i • (-n)+(k:ℤ)*n=a i.rev • n := by
        simp [a,Fin.val_rev,zsmul_eq_mul]
        have hh : (k+1-1-i.val:ℕ)=k-i.val := by omega
        rw [Int.natCast_sub (by omega)]
        ring
      rwa [he]
  change μ.real (actionRecEvent V A a (-n))=μ.real (actionRecEvent V A a n)
  rw [←hPre,Measure.real,Measure.real,(V.preserving _).measure_preimage hMeas.nullMeasurableSet]

theorem block_recurrence_positive {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {w:ℝ} {K:ℕ} {C:ℕ→ℕ→ℝ} (B:RecurrenceBlock.{u} w K C)
    (φ:(Fin B.m→ℤ)→+ℤ)
    (hInj:∀ h∈B.digits,∀ u∈B.digits,φ h=φ u→h=u)
    (l s:ℕ) (hl:l≤K) (hs:s≤K) (V:ProbabilityAction ℤ Ω μ) (E:Set Ω) (hE:MeasurableSet E)
    (hMass:recDensity s≤μ.real E) :
    ∃ h∈B.digits,0 < φ h ∧
      C l s≤actionRec V E (fun i:Fin (l+1)=>(i.val:ℤ)) (φ h) := by
  obtain ⟨h,hh,hn,hRec⟩ := B.uniformRec l hl s hs μ (pullbackAction φ V) E hE hMass
  rw [pullbackAction_rec] at hRec
  have hCode : φ h≠0 := by
    intro he; apply hn
    apply hInj h hh 0 B.zero_mem
    change φ h=φ 0
    rw [he,map_zero]
  rcases lt_or_gt_of_ne hCode with hneg|hpos
  · refine ⟨-h,B.symm h hh,?_,?_⟩
    · change 0 < φ (-h)
      rw [map_neg]; omega
    · change _≤actionRec V E _ (φ (-h))
      rw [map_neg,recurrence_reverse V E hE];exact hRec
  · exact ⟨h,hh,hpos,hRec⟩

end PTZ.R564R566
