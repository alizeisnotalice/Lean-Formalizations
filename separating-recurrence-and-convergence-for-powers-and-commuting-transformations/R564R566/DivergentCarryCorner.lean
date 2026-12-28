module
public import R564R566.DivergentCarry
public import R564R566.DivergentApprox
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open Set Filter Topology Function MeasureTheory Finset
namespace PTZ.R564R566

theorem carryAdvance_zero (p:CarryPhase) : carryPhaseAdvance 0 p=p := by
  apply Prod.ext <;> apply Fin.ext <;> apply Int.ofNat_inj.mp <;>
    simp only [carryPhaseAdvance,Prod.fst_zero,Prod.snd_zero,carryResidue_val] <;> omega

theorem carryQuotient_zero (p:CarryPhase) : carryQuotient 0 p=0 := by
  apply Prod.ext <;> simp only [carryQuotient,Prod.fst_zero,Prod.snd_zero] <;> omega

theorem carryAdvance_horizontal (n:ℤ) (p:CarryPhase) :
    carryPhaseAdvance (3*n+1,0) p=carryPhaseAdvance (1,0) p := by
  apply Prod.ext <;> apply Fin.ext <;> apply Int.ofNat_inj.mp <;>
    simp only [carryPhaseAdvance,carryResidue_val] <;> omega

theorem carryAdvance_vertical (n:ℤ) (p:CarryPhase) :
    carryPhaseAdvance (0,3*n+1) p=carryPhaseAdvance (0,1) p := by
  apply Prod.ext <;> apply Fin.ext <;> apply Int.ofNat_inj.mp <;>
    simp only [carryPhaseAdvance,carryResidue_val] <;> omega

theorem carryQuotient_horizontal (n:ℤ) (p:CarryPhase) :
    carryQuotient (3*n+1,0) p=(n,0)+carryQuotient (1,0) p := by
  apply Prod.ext <;> simp only [carryQuotient,Prod.fst_add,Prod.snd_add] <;> omega

theorem carryQuotient_vertical (n:ℤ) (p:CarryPhase) :
    carryQuotient (0,3*n+1) p=(0,n)+carryQuotient (0,1) p := by
  apply Prod.ext <;> simp only [carryQuotient,Prod.fst_add,Prod.snd_add] <;> omega

variable {X:Type*} [MeasurableSpace X]
variable (A B C:Set X) (U:ℤ×ℤ → X → X)

theorem carryCorner_preimage (hzero:∀ x,U 0 x=x) (n:ℤ) (p:CarryPhase) :
    carryEncode A B C U p ⁻¹' cornerEvent (3*n+1)=
      if p=(0,0) then A∩U (n,0) ⁻¹' B∩U (0,n) ⁻¹' C else ∅ := by
  classical
  ext x
  change (carrySlice A B C (carryPhaseAdvance (0,0) p) (U (carryQuotient (0,0) p) x)=true ∧
    carrySlice A B C (carryPhaseAdvance (3*n+1,0) p) (U (carryQuotient (3*n+1,0) p) x)=true ∧
    carrySlice A B C (carryPhaseAdvance (0,3*n+1) p) (U (carryQuotient (0,3*n+1) p) x)=true) ↔ _
  rw [show ((0,0):ℤ×ℤ)=0 by rfl,carryAdvance_zero,carryQuotient_zero,hzero,
    carryAdvance_horizontal,carryAdvance_vertical,carryQuotient_horizontal,carryQuotient_vertical]
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [carryPhaseAdvance,carryResidue,carryQuotient,carrySlice,Set.mem_inter_iff,Set.mem_preimage,Prod.mk.injEq,and_assoc]
  have he1 : carryQuotient (1,0) (0,0)=0 := rfl
  have he2 : carryQuotient (0,1) (0,0)=0 := rfl
  change (A.piecewise (fun _=>true) (fun _=>false) x=true ∧ B.piecewise (fun _=>true) (fun _=>false) (U ((n,0)+carryQuotient (1,0) (0,0)) x)=true ∧ C.piecewise (fun _=>true) (fun _=>false) (U ((0,n)+carryQuotient (0,1) (0,0)) x)=true) ↔ _
  rw [he1,he2,add_zero,add_zero]
  simp [Set.piecewise]
  
theorem carryLaw_corner (μ:Measure X) [IsProbabilityMeasure μ]
    (hU:∀ h,Measurable (U h)) (hzero:∀ x,U 0 x=x)
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) (n:ℤ) :
    (carryLaw A B C U μ hU hA hB hC:Measure EventSymbolSpace).real (cornerEvent (3*n+1))=
      μ.real (A∩U (n,0) ⁻¹' B∩U (0,n) ⁻¹' C)/9 := by
  classical
  change (carryMeasure A B C U μ).real (cornerEvent (3*n+1))=_
  unfold Measure.real carryMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  have he : ∀ p,(μ.map (carryEncode A B C U p)) (cornerEvent (3*n+1))=
      if p=(0,0) then μ (A∩U (n,0) ⁻¹' B∩U (0,n) ⁻¹' C) else 0 := by
    intro p
    rw [Measure.map_apply (carryEncode_measurable A B C U hU hA hB hC p) (cornerEvent_measurable _),
      carryCorner_preimage A B C U hzero]
    split <;> simp
  simp_rw [he]
  simp [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem carryLaw_corner_average (μ:Measure X) [IsProbabilityMeasure μ]
    (hU:∀ h,Measurable (U h)) (hzero:∀ x,U 0 x=x)
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) (r:ℕ → ℕ) (N:ℕ) :
    actualCornerAverage (fun j=>3*r j+1) (carryLaw A B C U μ hU hA hB hC) N=
      threeEventAverage μ (fun n=>U (n,0)) (fun n=>U (0,n)) r A B C N/9 := by
  unfold actualCornerAverage threeEventAverage
  push_cast
  simp_rw [carryLaw_corner A B C U μ hU hzero hA hB hC]
  rw [←sum_div]
  ring

theorem divergent_corner_origin_pos (η:ProbabilityMeasure EventSymbolSpace) (r:ℕ → ℕ)
    (hDiv:¬∃ L:ℝ,Tendsto (actualCornerAverage r η) atTop (𝓝 L)) :
    0<(η:Measure EventSymbolSpace).real originEvent := by
  by_contra H
  have h0 : (η:Measure EventSymbolSpace).real originEvent=0 :=
    le_antisymm (le_of_not_gt H) ENNReal.toReal_nonneg
  have hzero : ∀ n:ℤ,(η:Measure EventSymbolSpace).real (cornerEvent n)=0 := by
    intro n
    apply le_antisymm _ ENNReal.toReal_nonneg
    rw [←h0]
    exact measureReal_mono (fun x hx=>hx.1)
  apply hDiv
  refine ⟨0,?_⟩
  have he : actualCornerAverage r η=(fun _=>0) := by
    funext N; simp [actualCornerAverage,hzero]
  rw [he]
  exact tendsto_const_nhds

theorem exists_ergodic_divergent_carry (μ:Measure X) [IsProbabilityMeasure μ]
    (hInv:∀ h,MeasurePreserving (U h) μ μ) (hzero:∀ x,U 0 x=x)
    (hAdd:∀ h k x,U (h+k) x=U h (U k x))
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C) (r:ℕ → ℕ)
    (hDiv:¬∃ L:ℝ,Tendsto (threeEventAverage μ (fun n=>U (n,0)) (fun n=>U (0,n)) r A B C) atTop (𝓝 L)) :
    ∃ η:ProbabilityMeasure EventSymbolSpace,(∀ h,MeasurePreserving (planeShift h) (η:Measure EventSymbolSpace) η) ∧
      JointErgodic η ∧ 0<(η:Measure EventSymbolSpace).real originEvent ∧
      ¬∃ L:ℝ,Tendsto (actualCornerAverage (fun j=>3*r j+1) η) atTop (𝓝 L) := by
  let ν := carryLaw A B C U μ (fun h=>(hInv h).measurable) hA hB hC
  have hν := carryLaw_invariant A B C U μ hInv hAdd hA hB hC
  have hd : ¬∃ L:ℝ,Tendsto (actualCornerAverage (fun j=>3*r j+1) ν) atTop (𝓝 L) := by
    intro ⟨L,hL⟩
    change Tendsto (fun N=>actualCornerAverage (fun j=>3*r j+1) ν N) atTop (𝓝 L) at hL
    simp_rw [show ∀ N,actualCornerAverage (fun j=>3*r j+1) ν N=
      threeEventAverage μ (fun n=>U (n,0)) (fun n=>U (0,n)) r A B C N/9 from
        carryLaw_corner_average A B C U μ (fun h=>(hInv h).measurable) hzero hA hB hC r] at hL
    apply hDiv
    refine ⟨L*9,?_⟩
    have hh := hL.mul (tendsto_const_nhds (x:=(9:ℝ)))
    simpa using hh
  obtain ⟨η,hη,hErg,hD⟩:=exists_ergodic_divergent_corner ν hν (fun j=>3*r j+1) hd
  exact ⟨η,hη,hErg,divergent_corner_origin_pos η _ hD,hD⟩
end PTZ.R564R566
