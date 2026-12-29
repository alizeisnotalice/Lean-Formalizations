module
public import R532.ActualCFJLZProjectionMeas

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- The actual high multiplicity set E₂ of the projection argument.
The full mass lower bound and the pointwise lower count follow from
the actual integral, not from a postulated good subset. -/
theorem projection_high_count_set (μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(hE:MeasurableSet E)(hM:0<μ.real E)
    (u:Plane → ℝ)(hu:Measurable u)(U:ℝ)(hU:0<U)(hPos:∀z,0 ≤ u z)(hUpper:∀z∈E,u z ≤ U)
    (hZero:∀z∉E,u z=0)(hI:0<∫z,u z∂μ):
    let I:=∫z,u z∂μ
    let E₂:=E∩{z|I/(2*μ.real E) ≤ u z}
    MeasurableSet E₂ ∧ E₂⊆E ∧
      I/(2*U) ≤ μ.real E₂ ∧
      (∀z∈E₂,I/(2*μ.real E) ≤ u z) ∧ I/2 ≤ ∫z in E₂,u z∂μ :=by
  dsimp
  let I:=∫z,u z∂μ
  let E₂:=E∩{z|I/(2*μ.real E) ≤ u z}
  have hE₂:MeasurableSet E₂:=hE.inter (measurableSet_le measurable_const hu)
  have hsub:E₂⊆E:=inter_subset_left
  have hBound:∀z,‖u z‖ ≤ U:=by
    intro z
    rw [Real.norm_of_nonneg (hPos z)]
    by_cases H:z∈E
    · exact hUpper z H
    · rw [hZero z H];exact hU.le
  have hInt:Integrable u μ:=
    (integrable_const U).mono' hu.aestronglyMeasurable (ae_of_all _ hBound)
  have hEq:(∫z in E,u z∂μ)=I:=by
    rw [←integral_indicator hE]
    exact integral_congr_ae (ae_of_all _ (fun z=>by by_cases hz:z∈E <;> simp [hz,hZero]))
  have hDiff:MeasurableSet (E\E₂):=hE.diff hE₂
  have hLo:∫z in E\E₂,u z∂μ  ≤  I/2:=by
    calc
      _ ≤ ∫_ in E\E₂,I/(2*μ.real E)∂μ:=by
        apply setIntegral_mono_on hInt.integrableOn (integrable_const _).integrableOn hDiff
        intro z hz
        have H:¬I/(2*μ.real E) ≤ u z:=fun H=>hz.2 ⟨hz.1,H⟩
        exact (lt_of_not_ge H).le
      _=(μ.real (E\E₂))*(I/(2*μ.real E)):=by simp [Measure.real,mul_comm]
      _ ≤ (μ.real E)*(I/(2*μ.real E)):=mul_le_mul_of_nonneg_right
        (measureReal_mono sdiff_subset (measure_ne_top _ _)) (by positivity)
      _=I/2:=by field_simp [hM.ne']
  have hTot:(∫z in E₂,u z∂μ)+(∫z in E\E₂,u z∂μ)=I:=by
    have hd:Disjoint E₂ (E\E₂):=Set.disjoint_left.mpr (fun z hz hzz=>hzz.2 hz)
    rw [←setIntegral_union hd hDiff
      hInt.integrableOn hInt.integrableOn]
    have he:E₂∪(E\E₂)=E:=by
      ext x
      constructor
      · rintro (h|h)
        · exact hsub h
        · exact h.1
      · intro hx
        by_cases h:x∈E₂
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
    rw [he]
    exact hEq
  have hHi:I/2 ≤ ∫z in E₂,u z∂μ:=by linarith only [hTot,hLo]
  have hUp:∫z in E₂,u z∂μ  ≤  U*μ.real E₂:=by
    calc
      _ ≤ ∫_ in E₂,U∂μ:=setIntegral_mono_on hInt.integrableOn (integrable_const _).integrableOn hE₂ (fun z hz=>hUpper z (hsub hz))
      _=_:=by simp [Measure.real,mul_comm]
  have hMass:I/(2*U) ≤ μ.real E₂:=(div_le_iff₀ (mul_pos (by norm_num) hU)).mpr (by
    nlinarith only [hHi,hUp])
  exact ⟨hE₂,hsub,hMass,fun z hz=>hz.2,hHi⟩

end R532.CFJLZSelection
