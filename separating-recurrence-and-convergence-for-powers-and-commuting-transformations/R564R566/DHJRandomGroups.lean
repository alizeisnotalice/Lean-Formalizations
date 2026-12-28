module
public import R564R566.DHJReceiver
public import R564R566.LabelFourier
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {E X α Ω : Type*} [Fintype E] [Fintype α] [Nonempty α] [AddCommGroup X]
    [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def groupRowPMF {M:ℕ} (hM:0<M) (w:PMF E) : PMF (Fin M×E) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  exact (Cslib.Probability.PMF.uniformOfFintype (Fin M)).bind (fun j=>w.map (Prod.mk j))

def selectedRow {M:ℕ} (J:Finset (Fin M)) (e0:E) (q:Fin M×E) : E :=
  if q.1∈J then q.2 else e0

def selectedRowPMF {M:ℕ} (hM:0<M) (w:PMF E) (J:Finset (Fin M)) (e0:E) : PMF E :=
  (groupRowPMF hM w).map (selectedRow J e0)

theorem groupRow_uniform_support {M:ℕ} (hM:0<M) (j:Fin M) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    j∈(Cslib.Probability.PMF.uniformOfFintype (Fin M)).support := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  rw [PMF.mem_support_iff,Cslib.Probability.PMF.uniformOfFintype_apply,Fintype.card_fin]
  simp

theorem selectedRow_fullSupport {M:ℕ} (hM:0<M) (w:PMF E) (hw:∀e,e∈w.support)
    (J:Finset (Fin M)) (hJ:J.Nonempty) (e0:E) : ∀ e,e∈(selectedRowPMF hM w J e0).support := by
  intro e
  obtain ⟨j,hj⟩:=hJ
  unfold selectedRowPMF
  rw [PMF.support_map]
  refine ⟨(j,e),?_,by simp [selectedRow,hj]⟩
  unfold groupRowPMF
  rw [PMF.mem_support_bind_iff]
  exact ⟨j,groupRow_uniform_support hM j,by rw [PMF.support_map]; exact ⟨e,hw e,rfl⟩⟩

def groupedStep {M r:ℕ} (step:E→X) (q:Fin r→Fin M×E) (j:Fin M) : Fin r→X :=
  fun l=>if (q l).1=j then step (q l).2 else 0

theorem groupedStep_sum {M r:ℕ} (step:E→X) (e0:E) (h0:step e0=0)
    (q:Fin r→Fin M×E) (J:Finset (Fin M)) :
    (∑j∈J,groupedStep step q j) = (fun l=>step (selectedRow J e0 (q l))) := by
  classical
  funext l
  rw [Finset.sum_apply]
  by_cases h : (q l).1∈J
  · rw [sum_eq_single (q l).1]
    · simp [groupedStep,selectedRow,h]
    · intro j hj hn; simp [groupedStep,Ne.symm hn]
    · intro hn; exact False.elim (hn h)
  · have he : (∑j∈J,groupedStep step q j l)=0 := sum_eq_zero (fun j hj=>by
      simp [groupedStep,show (q l).1≠j from fun hEq=>h (hEq ▸ hj)])
    rw [he]; simp [selectedRow,h,h0]

theorem independent_selection_law {M r:ℕ} (hM:0<M) (w:PMF E) (J:Finset (Fin M)) (e0:E) :
    (Cslib.Probability.PMF.pi (fun _ : Fin r=>groupRowPMF hM w)).map (fun q l=>selectedRow J e0 (q l)) =
      Cslib.Probability.PMF.pi (fun _ : Fin r=>selectedRowPMF hM w J e0) := by
  exact (Cslib.Probability.PMF.pi_map (p:=fun _ : Fin r=>groupRowPMF hM w) (f:=fun _=>selectedRow J e0)).symm

theorem density_HJ_random_groups (δ:ℝ) (hδ:0<δ) (α:Type*) [Fintype α] [Nonempty α] :
    ∃ M:ℕ, ∃ hM:0<M, ∀ {E X Ω : Type*} [Fintype E] [AddCommGroup X] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (r:ℕ) (V : ProbabilityAction (Fin r→X) Ω μ)
      (A:Set Ω),MeasurableSet A → δ≤μ.real A → ∀ (a:α→ℤ) (step:E→X) (e0:E),step e0=0→∀ w:PMF E,
        ∃ J:Finset (Fin M),J.Nonempty ∧
          δ/(2*((Fintype.card α+1:ℕ)^M:ℝ)) ≤ pmfExpectR
            (Cslib.Probability.PMF.pi (fun _ : Fin r=>selectedRowPMF hM w J e0))
            (fun e=>actionRec V A a (fun l=>step (e l))) := by
  classical
  obtain ⟨M,hM,hDHJ⟩:=density_HJ_uniform_action δ hδ α
  refine ⟨M,hM,?_⟩
  intro E X Ω _ _ _ μ _ r V A hA hAM a step e0 h0 w
  let qlaw := Cslib.Probability.PMF.pi (fun _ : Fin r=>groupRowPMF hM w)
  have h : ∀ q:Fin r→Fin M×E, δ/2≤∑l∈lineCodes α M,actionRec V A a (lineStep (groupedStep step q) l) :=
    fun q=>hDHJ μ V A hA hAM a (groupedStep step q)
  have hE:=pmfExpectR_mono qlaw h
  rw [pmfExpectR_const,pmfExpectR_sum] at hE
  have hline : ∀ l:Fin M→Option α,
      pmfExpectR qlaw (fun q=>actionRec V A a (lineStep (groupedStep step q) l)) =
        pmfExpectR (Cslib.Probability.PMF.pi (fun _ : Fin r=>selectedRowPMF hM w (lineWild l) e0))
          (fun e=>actionRec V A a (fun j=>step (e j))) := by
    intro l
    rw [←independent_selection_law hM w,pmfExpectR_map]
    unfold pmfExpectR
    apply sum_congr rfl; intro q hq
    congr 1; change actionRec V A a (∑j∈lineWild l,groupedStep step q j)=_
    rw [groupedStep_sum step e0 h0]; rfl
  simp_rw [hline] at hE
  by_contra! hn
  let C : ℝ := ((Fintype.card α+1:ℕ)^M:ℝ)
  have hC:0<C := by dsimp [C]; positivity
  have hd : 0<δ/(2*C) := div_pos hδ (by positivity)
  have hNE : (lineCodes α M).Nonempty := by
    refine ⟨fun _=>none,mem_filter.mpr ⟨mem_univ _,⟨⟨0,hM⟩,rfl⟩⟩⟩
  have hStrict : (∑l∈lineCodes α M,pmfExpectR (Cslib.Probability.PMF.pi (fun _ : Fin r=>selectedRowPMF hM w (lineWild l) e0))
        (fun e=>actionRec V A a (fun j=>step (e j)))) < ∑l∈lineCodes α M,δ/(2*C) := by
    apply sum_lt_sum_of_nonempty hNE
    intro l hl
    exact hn (lineWild l) (lineWild_nonempty hl)
  rw [sum_const,nsmul_eq_mul] at hStrict
  have hcard : ((lineCodes α M).card:ℝ)≤C := by dsimp [C]; exact_mod_cast lineCodes_card α M
  have hupper : ((lineCodes α M).card:ℝ)*(δ/(2*C))≤δ/2 := by
    calc
      _ ≤ C*(δ/(2*C)) := mul_le_mul_of_nonneg_right hcard hd.le
      _ = _ := by field_simp [hC.ne'] <;> ring
  exact (not_lt_of_ge hE) (hStrict.trans_le hupper)

end PTZ.R564R566
