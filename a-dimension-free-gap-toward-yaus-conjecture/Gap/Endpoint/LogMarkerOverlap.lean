module

public import Gap.Endpoint.Activation
public import Gap.Endpoint.MarkerIntegral

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving
open scoped ENNReal

/-- Exhaust the actual logarithmic time bracket by finite measures and pass
the pointwise overlap through the genuine positive spherical resolvent. -/
theorem actual_logTime_resolvent_overlap {n : ℕ} {ι : Type*} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s δ T C : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (indices : Finset ι) (w F : ι → ℝ × Amb n → ℝ) (W : ι → ℝ → Lp ℝ 2 (weighted ρ))
    (hw : ∀ i ∈ indices, Measurable (w i)) (hF : ∀ i ∈ indices, Measurable (F i))
    (hwB : ∀ i ∈ indices, ∀ y, w i y ∈ Icc 0 1) (hFB : ∀ i ∈ indices, ∀ y, F i y ∈ Icc 0 1)
    (hW : ∀ i ∈ indices, AEStronglyMeasurable (W i) (logTime T))
    (hwRep : ∀ i ∈ indices, ∀ᵐ t ∂logTime T, ⇑(W i t) =ᵐ[weighted ρ] fun x => w i (t,x))
    (hFRep : ∀ i ∈ indices, ∀ᵐ t ∂logTime T,
      ⇑(obstacleValueResolvent hn p h hs hδ (W i t)) =ᵐ[weighted ρ] fun x => F i (t,x))
    (hOverlap : ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (w i (t,x)) ∂logTime T) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂logTime T) ≤
        2*ENNReal.ofReal C := by
  let τ := weighted ρ
  let ν := logTime T
  let P := Selection.weightedPhysicalResolvent hn p h.1.continuous (mul_pos hδ hs)
  have hP : Monotone P := by
    intro f g hfg
    apply (Lp.coeFn_le _ _).mp
    rw [show P f = obstacleValueResolvent hn p h hs hδ f from (obstacleValueResolvent_eq_physical hn p h hs hδ f).symm,
      show P g = obstacleValueResolvent hn p h hs hδ g from (obstacleValueResolvent_eq_physical hn p h hs hδ g).symm]
    exact obstacleValueResolvent_mono hn p h hs hδ ((Lp.coeFn_le _ _).mpr hfg)
  have hPC : P (Lp.const 2 τ C) = Lp.const 2 τ C :=
    (obstacleValueResolvent_eq_physical hn p h hs hδ _).symm.trans
      (obstacleValueResolvent_const hn p h hs hδ C)
  have hwNorm (i : ι) (hi : i ∈ indices) (y : ℝ × Amb n) : ‖w i y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hwB i hi y).1]
    exact (hwB i hi y).2
  have hFNorm (i : ι) (hi : i ∈ indices) (y : ℝ × Amb n) : ‖F i y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hFB i hi y).1]
    exact (hFB i hi y).2
  have hSlice {g : ℝ × Amb n → ℝ} (hg : Measurable g) (x : Amb n) :
      Measurable (fun t => g (t,x)) := hg.comp (measurable_id.prodMk measurable_const)
  let S := spanningSets ν
  let R j := ν.restrict (S j)
  have hSmall (j : ℕ) : ∀ᵐ x ∂τ,
      (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (F i (t,x)) ∂R j) ≤ ENNReal.ofReal C := by
    let : IsFiniteMeasure (R j) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top ν j⟩
    have hRepW (i : ι) (hi : i ∈ indices) :
        ∀ᵐ t ∂R j, ⇑(W i t) =ᵐ[τ] fun x => w i (t,x) := ae_restrict_of_ae (hwRep i hi)
    have hRepF (i : ι) (hi : i ∈ indices) :
        ∀ᵐ t ∂R j, ⇑(P (W i t)) =ᵐ[τ] fun x => F i (t,x) := by
      filter_upwards [ae_restrict_of_ae (s := S j) (hFRep i hi)] with t ht
      rw [← obstacleValueResolvent_eq_physical hn p h hs hδ]
      exact ht
    have hInt (i : ι) (hi : i ∈ indices) : Integrable (W i) (R j) := by
      refine Integrable.of_bound ((hW i hi).mono_measure Measure.restrict_le_self)
        ((measureUnivNNReal τ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * 1) ?_
      filter_upwards [hRepW i hi] with t ht
      exact Lp.norm_le_of_ae_bound zero_le_one (ht.mono fun x hx => by
        rw [hx]
        exact hwNorm i hi (t,x))
    have hConvert {g : ι → ℝ × Amb n → ℝ} (hg : ∀ i ∈ indices, Measurable (g i))
        (hgB : ∀ i ∈ indices, ∀ y, g i y ∈ Icc 0 1)
        (hgNorm : ∀ i ∈ indices, ∀ y, ‖g i y‖ ≤ 1) (x : Amb n) :
        (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (g i (t,x)) ∂R j) =
          ENNReal.ofReal (∑ i ∈ indices, ∫ t, g i (t,x) ∂R j) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => integral_nonneg (fun t => (hgB i hi (t,x)).1))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (hSlice (hg i hi) x).aestronglyMeasurable 1
          (Eventually.of_forall fun t => hgNorm i hi (t,x)))
        (Eventually.of_forall fun t => (hgB i hi (t,x)).1)).symm
    have hWOverlap : ∀ᵐ x ∂τ, (∑ i ∈ indices, ∫ t, w i (t,x) ∂R j) ≤ C := by
      filter_upwards [hOverlap] with x hx
      rw [← ENNReal.ofReal_le_ofReal_iff hC,← hConvert hw hwB hwNorm x]
      exact (Finset.sum_le_sum (fun i _ => lintegral_mono' Measure.restrict_le_self le_rfl)).trans hx
    exact (finite_time_marker_resolvent_overlap τ (R j) indices P hP hPC w F W hw hF hwNorm hFNorm
      hInt hRepW hRepF hWOverlap).mono fun x hx => by
        rw [hConvert hF hFB hFNorm x]
        exact ENNReal.ofReal_le_ofReal hx
  filter_upwards [hOverlap,ae_all_iff.2 hSmall] with x hSource hAll
  have hFin : ∀ i ∈ indices, Measurable (fun t => ENNReal.ofReal (F i (t,x))) :=
    fun i hi => (hSlice (hF i hi) x).ennreal_ofReal
  let g := fun t : ℝ => ∑ i ∈ indices, ENNReal.ofReal (F i (t,x))
  have hg : Measurable g := Finset.measurable_sum _ hFin
  have hI (j : ℕ) : Measurable ((S j).indicator g) := hg.indicator (measurableSet_spanningSets ν j)
  have hMono : Monotone (fun j => (S j).indicator g) := fun j k hjk t =>
    indicator_le_indicator_of_subset (monotone_spanningSets ν hjk) (fun _ => zero_le) t
  have hUnion : (fun t => ⨆ j, (S j).indicator g t) = g := by
    funext t
    apply le_antisymm
    · exact iSup_le fun _ => indicator_le_self' (fun _ _ => zero_le) _
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (show t ∈ ⋃ j, S j from by rw [iUnion_spanningSets]; exact mem_univ t)
      exact (indicator_of_mem hj g).symm.le.trans (le_iSup (fun j => (S j).indicator g t) j)
  have hTarget : (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (F i (t,x)) ∂ν) ≤ ENNReal.ofReal C := by
    rw [← lintegral_finsetSum indices hFin]
    change (∫⁻ t, g t ∂ν) ≤ _
    rw [← hUnion, lintegral_iSup hI hMono]
    apply iSup_le
    intro j
    rw [lintegral_indicator (measurableSet_spanningSets ν j)]
    exact (lintegral_finsetSum indices hFin).trans_le (hAll j)
  have hEq (i : ι) (hi : i ∈ indices) :
      (∫⁻ t, ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂ν) =
        (∫⁻ t, ENNReal.ofReal (w i (t,x)) ∂ν)+(∫⁻ t, ENNReal.ofReal (F i (t,x)) ∂ν) := by
    simp_rw [ENNReal.ofReal_add (hwB i hi (_,x)).1 (hFB i hi (_,x)).1]
    exact lintegral_add_left ((hSlice (hw i hi) x).ennreal_ofReal) _
  rw [Finset.sum_congr rfl hEq,Finset.sum_add_distrib,two_mul]
  exact add_le_add hSource hTarget

end YauGap.Endpoint
