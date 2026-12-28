module
public import R564R566.DivergentCorner
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open Set Filter Topology Function MeasureTheory Finset
namespace PTZ.R564R566

abbrev CarryPhase := Fin 3 × Fin 3

def carryResidue (z:ℤ) : Fin 3 := ⟨(z%3).toNat,by omega⟩

theorem carryResidue_val (z:ℤ) : ((carryResidue z).val:ℤ)=z%3 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

def carryPhaseAdvance (h:ℤ×ℤ) (p:CarryPhase) : CarryPhase :=
  (carryResidue (h.1+p.1.val),carryResidue (h.2+p.2.val))

def carryQuotient (h:ℤ×ℤ) (p:CarryPhase) : ℤ×ℤ :=
  ((h.1+p.1.val)/3,(h.2+p.2.val)/3)

theorem carryPhaseAdvance_inverse (h:ℤ×ℤ) (p:CarryPhase) :
    carryPhaseAdvance (-h) (carryPhaseAdvance h p)=p := by
  apply Prod.ext <;> apply Fin.ext <;> apply Int.ofNat_inj.mp <;>
  simp only [carryPhaseAdvance,Prod.fst_neg,Prod.snd_neg,carryResidue_val] <;> omega

def carryPhasePerm (h:ℤ×ℤ) : CarryPhase ≃ CarryPhase :=
  ⟨carryPhaseAdvance h,carryPhaseAdvance (-h),carryPhaseAdvance_inverse h,by
    intro p; simpa using carryPhaseAdvance_inverse (-h) p⟩

variable {X:Type*} [MeasurableSpace X]
variable (A B C:Set X)
variable (U:ℤ×ℤ → X → X)

def carrySlice (p:CarryPhase) (x:X) : Bool := by
  classical
  exact if p=(0,0) then A.piecewise (fun _=>true) (fun _=>false) x else if p=(1,0) then B.piecewise (fun _=>true) (fun _=>false) x
    else if p=(0,1) then C.piecewise (fun _=>true) (fun _=>false) x else false

theorem carrySlice_measurable (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C)
    (p:CarryPhase) : Measurable (carrySlice A B C p) := by
  classical
  unfold carrySlice
  split <;> rename_i h
  · change Measurable (A.piecewise (fun _=>true) (fun _=>false))
    exact Measurable.piecewise hA measurable_const measurable_const
  · split
    · change Measurable (B.piecewise (fun _=>true) (fun _=>false))
      exact Measurable.piecewise hB measurable_const measurable_const
    · split
      · change Measurable (C.piecewise (fun _=>true) (fun _=>false))
        exact Measurable.piecewise hC measurable_const measurable_const
      · exact measurable_const

def carryEncode (p:CarryPhase) (x:X) : EventSymbolSpace :=
  fun z=>carrySlice A B C (carryPhaseAdvance z p) (U (carryQuotient z p) x)

theorem carryEncode_measurable (hU:∀ h,Measurable (U h))
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) (p:CarryPhase) :
    Measurable (carryEncode A B C U p) := by
  apply measurable_pi_lambda
  intro z
  exact (carrySlice_measurable A B C hA hB hC _).comp (hU _)

theorem carryAdvance_add (h z:ℤ×ℤ) (p:CarryPhase) :
    carryPhaseAdvance (z+h) p=carryPhaseAdvance z (carryPhaseAdvance h p) := by
  apply Prod.ext <;> apply Fin.ext <;> apply Int.ofNat_inj.mp <;>
  simp only [carryPhaseAdvance,Prod.fst_add,Prod.snd_add,carryResidue_val] <;> omega

theorem carryQuotient_add (h z:ℤ×ℤ) (p:CarryPhase) :
    carryQuotient (z+h) p=carryQuotient z (carryPhaseAdvance h p)+carryQuotient h p := by
  apply Prod.ext <;>
  simp only [carryQuotient,carryPhaseAdvance,Prod.fst_add,Prod.snd_add,carryResidue_val] <;> omega

theorem carryEncode_shift (hAdd:∀ h k x,U (h+k) x=U h (U k x))
    (h:ℤ×ℤ) (p:CarryPhase) (x:X) :
    planeShift h (carryEncode A B C U p x)=carryEncode A B C U (carryPhaseAdvance h p) (U (carryQuotient h p) x) := by
  funext z
  unfold planeShift carryEncode
  rw [carryAdvance_add,carryQuotient_add,hAdd]

def carryMeasure (μ:Measure X) : Measure EventSymbolSpace :=
  (9:ℝ≥0∞)⁻¹ • ∑ p:CarryPhase,μ.map (carryEncode A B C U p)

theorem carryMeasure_prob (μ:Measure X) [IsProbabilityMeasure μ]
    (hU:∀ h,Measurable (U h)) (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) :
    IsProbabilityMeasure (carryMeasure A B C U μ) := by
  constructor
  rw [carryMeasure,Measure.smul_apply]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  simp_rw [Measure.map_apply (carryEncode_measurable A B C U hU hA hB hC _ ) MeasurableSet.univ]
  simp [Fintype.card_prod,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def carryLaw (μ:Measure X) [IsProbabilityMeasure μ]
    (hU:∀ h,Measurable (U h)) (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) :
    ProbabilityMeasure EventSymbolSpace :=
  ⟨carryMeasure A B C U μ,carryMeasure_prob A B C U μ hU hA hB hC⟩

theorem carryLaw_invariant (μ:Measure X) [IsProbabilityMeasure μ]
    (hInv:∀ h,MeasurePreserving (U h) μ μ) (hAdd:∀ h k x,U (h+k) x=U h (U k x))
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) :
    ∀ h,MeasurePreserving (planeShift h) (carryLaw A B C U μ (fun h=>(hInv h).measurable) hA hB hC:Measure EventSymbolSpace)
      (carryLaw A B C U μ (fun h=>(hInv h).measurable) hA hB hC) := by
  intro h
  have hmeas := (planeShift_continuous (K:=Bool) h).measurable
  refine ⟨hmeas,?_⟩
  change (carryMeasure A B C U μ).map (planeShift h)=carryMeasure A B C U μ
  unfold carryMeasure
  have H : ∀ p,(μ.map (carryEncode A B C U p)).map (planeShift h)=
      μ.map (carryEncode A B C U (carryPhaseAdvance h p)) := by
    intro p
    rw [Measure.map_map hmeas (carryEncode_measurable A B C U (fun h=>(hInv h).measurable) hA hB hC p)]
    have he : planeShift h ∘ carryEncode A B C U p =
        carryEncode A B C U (carryPhaseAdvance h p) ∘ U (carryQuotient h p) := by
      funext x; exact carryEncode_shift A B C U hAdd h p x
    rw [he,←Measure.map_map (carryEncode_measurable A B C U (fun h=>(hInv h).measurable) hA hB hC _) (hInv _).measurable,(hInv _).map_eq]
  rw [Measure.map_smul _ hmeas.aemeasurable,Measure.map_finset_sum' hmeas.aemeasurable]
  simp_rw [H]
  congr 1
  exact Equiv.sum_comp (carryPhasePerm h) (fun p=>μ.map (carryEncode A B C U p))

end PTZ.R564R566
