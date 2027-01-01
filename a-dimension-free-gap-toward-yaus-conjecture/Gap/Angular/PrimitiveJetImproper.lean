module

public import Gap.Angular.PrimitiveJetQuadrature

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Limit

variable {n : ℕ}

/-- The improper integral up to the physical positive time has uniform
first-jet approximation, by a common integrable time bound at zero. -/
theorem smooth_primitive_jet_improper {t : ℝ} (ht : 0 < t)
    (J : ℝ → Amb n → ℝ × Amb n) (D : ℝ → ℝ)
    (hD : IntegrableOn D (Ioo 0 t))
    (hDI : ∀ l ∈ Ioo 0 t, ∀ x, ‖x‖ = Real.sqrt n → ‖J l x‖ ≤ D l)
    (hJI : ∀ x, ‖x‖ = Real.sqrt n → IntegrableOn (fun l ↦ J l x) (Ioo 0 t))
    (hJ : ∀ a ∈ Ioo 0 t,
      ContinuousOn (Function.uncurry J) (Icc a t ×ˢ Metric.sphere (0:Amb n) (Real.sqrt n)))
    (hApprox : ∀ l ∈ Ioc 0 t, ∀ δ > 0, ∃ f : SmoothSphereTests n,
      ∀ x, ‖x‖ = Real.sqrt n → ‖J l x-firstSmoothJet x f‖ ≤ δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : SmoothSphereTests n, ∀ x, ‖x‖ = Real.sqrt n →
      ‖(∫ l in Ioo 0 t, J l x)-firstSmoothJet x f‖ ≤ δ := by
  have hD' : IntervalIntegrable D volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    unfold IntegrableOn
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hD
  have hC₀ := intervalIntegral.continuousOn_primitive_interval' hD' left_mem_uIcc
  rw [uIcc_of_le ht.le] at hC₀
  have hC : ContinuousWithinAt (fun b ↦ ∫ l in 0..b,D l) (Icc 0 t) 0 :=
    hC₀ 0 ⟨le_rfl,ht.le⟩
  obtain ⟨r,hr,hStep⟩ := Metric.continuousWithinAt_iff.mp hC (δ/2) (by positivity)
  let a := min (t/2) (r/2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hat : a < t := (min_le_left _ _).trans_lt (by linarith only [ht])
  have har : a < r := (min_le_right _ _).trans_lt (by linarith only [hr])
  have hda : dist a 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.le]
    exact har
  have hSmall := hStep (show a ∈ Icc 0 t from ⟨ha.le,hat.le⟩) hda
  rw [intervalIntegral.integral_same,Real.dist_eq,sub_zero] at hSmall
  have hTail (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖∫ l in 0..a,J l x‖ ≤ δ/2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le ha.le ?_ (hD'.mono_set ?_)).trans
      ((le_abs_self _).trans hSmall.le)
    · exact ae_of_all _ fun l hl ↦ hDI l ⟨hl.1,hl.2.trans_lt hat⟩ x hx
    · rw [uIcc_of_le ha.le,uIcc_of_le ht.le]
      exact Icc_subset_Icc_right hat.le
  obtain ⟨f,hf⟩ := smooth_primitive_jet_quadrature hat.le J (hJ a ⟨ha,hat⟩)
    (fun l hl ↦ hApprox l ⟨ha.trans_le hl.1,hl.2⟩) (show 0 < δ/2 by positivity)
  refine ⟨f,?_⟩
  intro x hx
  have hi : IntervalIntegrable (fun l ↦ J l x) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    unfold IntegrableOn
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hJI x hx
  have h₀ : IntervalIntegrable (fun l ↦ J l x) volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha.le,uIcc_of_le ht.le]; exact Icc_subset_Icc_right hat.le)
  have h₁ : IntervalIntegrable (fun l ↦ J l x) volume a t :=
    hi.mono_set (by rw [uIcc_of_le hat.le,uIcc_of_le ht.le]; exact Icc_subset_Icc_left ha.le)
  rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add (hTail x hx) (hf x hx)).trans_eq (by ring))

end YauGap.Geometry
