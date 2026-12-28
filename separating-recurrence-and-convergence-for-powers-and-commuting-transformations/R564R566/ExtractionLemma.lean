module
public import R564R566.ExtractionInterval
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

universe extractU extractV

/-- Original Lemma 11.1, with [1,K] represented bijectively by Fin K
via s↦s.val+1. All errors explicit and the choice independent of systems. -/
theorem lemma_equal_weight_extraction (k:ℕ) (hk:2 ≤ k) :
    ∃ C:ℝ,0 < C ∧ ∃ M₀:ℕ,∀ M≥M₀,
      ∀ {Y:Type extractV} [Fintype Y] [DecidableEq Y] [Nonempty Y] (yVal:Y→ℤ),
      (Fintype.card Y:ℝ) ≤ (M:ℝ)^extractionExponent k →
      ∀ (π:Y×Fin (extractionK k M)→ℝ),
        (∀i,0 ≤ π i) → (∑i,π i=1) →
        (∀s,∑y,π (y,s) ≤ 1/(M:ℝ)) →
        ∃ B:Finset (Y×Fin (extractionK k M)),B.Nonempty ∧
          (∀i∈B,π i≠0) ∧ (∀i∈B,∀j∈B,i.2=j.2 → i=j) ∧
          |(B.card:ℝ)/extractionL k M-1| ≤ C*(M:ℝ)^(-extractionExponent k) ∧
          (∀ {Ω:Type extractU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) (f:Fin (k+1)→Ω→ℂ)
            (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            ‖(∑i,(uniformSetWeight B i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))-
              (∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))‖ ≤ 2*C*(M:ℝ)^(-extractionExponent k)) ∧
          (∀ {Ω:Type extractU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) {α:Type extractV} [Fintype α]
            (a:α→ℤ) (d:ℤ) (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
            (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            lpNorm (fun x=>weightedPowerAverage (uniformSetWeight B)
                 (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x-
               weightedPowerAverage π (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x) 2 μ
                 ≤ Real.sqrt (4*C)*(M:ℝ)^(-extractionExponent k/2)) := by
  classical
  obtain ⟨M₀,hSmall⟩ := extractionRate_small k
  refine ⟨extractionConstant k,extractionConstant_pos k,M₀,?_⟩
  intro M hM Y _ _ _ yVal hY π hπ hπ1 hCap
  obtain ⟨hMp,hErr⟩ := hSmall M hM
  let K:=extractionK k M
  let L:=extractionL k M
  have hK : 0 < K := (extractionK_bounds k M hMp).1
  letI : NeZero (cyclicOrder k K) := ⟨(lt_trans hK (cyclicOrder_gt (k:=k) hK)).ne'⟩
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hMp
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hMp
  have hC := extractionConstant_pos k
  have hL : 0 < L := Real.rpow_pos_of_pos hM0 _
  let σ := cyclicExtension k K π
  have hσ : ∀ i,0 ≤ σ i := cyclicExtension_nonneg hπ
  have hσ1 : ∑i,σ i=1 := (cyclicExtension_sum hK π).trans hπ1
  have hSupport : ∀ i,i.2.val=0 ∨ K < i.2.val → σ i=0 := by
    intro i hi
    unfold σ cyclicExtension
    rw [dif_neg (fun hh=>by omega)]
  have hσCap := cyclicExtension_cap (k:=k) π hM0 hCap
  have hAtom : ∀ i,L*σ i ≤ 1 := by
    intro i
    have he : σ i ≤ 1/(M:ℝ) := by
      refine (single_le_sum (fun y hy=>hσ (y,i.2)) (mem_univ i.1)).trans (hσCap i.2)
    have hLM : L ≤ (M:ℝ) := by
      dsimp [L,extractionL]
      calc
        _ ≤ (M:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [extractionExponent_pos k])
        _ = _ := Real.rpow_one _
    exact (mul_le_mul hLM he (hσ i) hM0.le).trans_eq (by field_simp)
  have ha : 0 ≤ extractionRootBound k M := by unfold extractionRootBound extractionA; positivity
  have hCube := extraction_root_gate (Y:=Y) k M hMp hY
  rw [←ZMod.card (cyclicOrder k K)] at hCube
  have hBudget := extraction_budget_gate (Y:=Y) k M hMp hY
  have hBudget1 : extractionBudget k K Y (extractionRootBound k M) L M < 1 := by
    refine hBudget.trans_lt ?_
    linarith
  obtain ⟨A,hA,hAS,hAI,hCount,hScalar⟩ := universal_extraction_generic k K hK σ hσ hσ1 hSupport L M
    (extractionRootBound k M) hL hM0 ha hAtom hσCap hCube hBudget1
  let B : Finset (Y×Fin K) := univ.filter (fun i=>intervalPair k K hK i∈A)
  have hMap : B.map (intervalPair k K hK)=A := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    · intro hi
      have hRange : i∈(univ:Finset (Y×Fin K)).map (intervalPair k K hK) := by
        apply (intervalPair_range k K hK i).mpr
        by_contra! hn
        exact hAS i hi (hSupport i (by omega))
      obtain ⟨j,_,hji⟩ := mem_map.mp hRange
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,by rwa [hji]⟩,hji⟩
  have hCard : B.card=A.card := by rw [←hMap,card_map]
  have hB : B.Nonempty := card_pos.mp (by rw [hCard]; exact hA.card_pos)
  have hBS : ∀ i∈B,π i≠0 := by
    intro i hi
    rw [←cyclicExtension_apply k K hK π i]
    exact hAS _ (mem_filter.mp hi).2
  have hBI : ∀ i∈B,∀ j∈B,i.2=j.2→i=j := by
    intro i hi j hj he
    apply (intervalPair k K hK).injective
    exact hAI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (congrArg (intervalColumn k K hK) he)
  have hW (F:Y×ZMod (cyclicOrder k K)→ℂ) :
      (∑i,(uniformSetWeight A i:ℂ)*F i)=
      ∑i,(uniformSetWeight B i:ℂ)*F (intervalPair k K hK i) := by
    rw [uniformSetWeight_scalar,uniformSetWeight_scalar,hCard,←hMap,sum_map]
  refine ⟨B,hB,hBS,hBI,?_,?_,?_⟩
  · rw [hCard]
    exact hCount.trans hBudget
  · intro Ω _ μ _ V P z f hf hb
    let F: Y×ZMod (cyclicOrder k K)→ℂ := fun i=>powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
      (z+yVal i.1+P*(i.2.val:ℤ))
    have h := hScalar μ V P z yVal f hf hb
    change ‖(∑i,(uniformSetWeight A i:ℂ)*F i)-(∑i,(σ i:ℂ)*F i)‖ ≤ _ at h
    rw [hW F,cyclicExtension_weighted hK π F] at h
    have hF (i:Y×Fin K) : F (intervalPair k K hK i)=
        powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f (z+yVal i.1+P*(i.2.val+1:ℕ)) := by
      change powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
        (z+yVal i.1+P*((intervalColumn k K hK i.2).val:ℤ)) = _
      rw [intervalColumn_val]
    simp_rw [hF] at h
    exact h.trans (by linarith)
  · intro Ω _ μ _ V P z α _ a d ha' f hf hb
    -- Apply the same scalar estimate to the actual phase-test-filled inputs.
    have hSC (g:Fin (k+1)→Ω→ℂ) (hg:∀i,Measurable (g i)) (hgb:∀i x,‖g i x‖ ≤ 1) :
      ‖(∑i,(uniformSetWeight B i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g
          (z+yVal i.1+P*(i.2.val+1:ℕ)))-
        (∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g
          (z+yVal i.1+P*(i.2.val+1:ℕ)))‖ ≤ 2*extractionConstant k*(M:ℝ)^(-extractionExponent k) := by
      let F: Y×ZMod (cyclicOrder k K)→ℂ := fun i=>powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g
        (z+yVal i.1+P*(i.2.val:ℤ))
      have h := hScalar μ V P z yVal g hg hgb
      change ‖(∑i,(uniformSetWeight A i:ℂ)*F i)-(∑i,(σ i:ℂ)*F i)‖ ≤ _ at h
      rw [hW F,cyclicExtension_weighted hK π F] at h
      have hF (i:Y×Fin K) : F (intervalPair k K hK i)=
          powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g (z+yVal i.1+P*(i.2.val+1:ℕ)) := by
        change powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) g
          (z+yVal i.1+P*((intervalColumn k K hK i.2).val:ℤ)) = _
        rw [intervalColumn_val]
      simp_rw [hF] at h
      exact h.trans (by linarith)
    have h := weightedScalar_to_L2 (uniformSetWeight_nonneg B) hπ (uniformSetWeight_sum B hB) hπ1
      (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a d ha' f hf hb
      (2*extractionConstant k*(M:ℝ)^(-extractionExponent k)) (by positivity) hSC
    refine h.trans_eq ?_
    rw [show 2*(2*extractionConstant k*(M:ℝ)^(-extractionExponent k))=
      (4*extractionConstant k)*(M:ℝ)^(-extractionExponent k) by ring,Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hM0.le]
    congr 1;ring

end PTZ.R564R566
