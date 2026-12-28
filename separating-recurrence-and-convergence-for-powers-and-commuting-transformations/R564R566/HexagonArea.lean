module
public import Mathlib
@[expose] public section
noncomputable section
open scoped ENNReal
open Set MeasureTheory Filter Topology

namespace PTZ.R564R566

def realHexagon (h : ℝ) : Set (ℝ×ℝ) :=
  {z| |z.1|<h ∧ |z.2|<h ∧ |z.1+z.2|<h}

theorem realHexagon_measurable (h : ℝ) : MeasurableSet (realHexagon h) := by
  exact (measurableSet_lt measurable_fst.abs measurable_const).inter
    ((measurableSet_lt measurable_snd.abs measurable_const).inter
      (measurableSet_lt (measurable_fst.add measurable_snd).abs measurable_const))

def hexagonWidth (h : ℝ) (x : ℝ) : ℝ :=
  (Ioo (-h) h).indicator (fun x=>2*h-|x|) x

theorem realHexagon_section {h : ℝ} (hh : 0<h) (x : ℝ) :
    volume (Prod.mk x ⁻¹' realHexagon h) = ENNReal.ofReal (hexagonWidth h x) := by
  classical
  by_cases hx : x∈Ioo (-h) h
  · have hxa : |x|<h := abs_lt.mpr hx
    have he : Prod.mk x ⁻¹' realHexagon h =
        Ioo (max (-h) (-h-x)) (min h (h-x)) := by
      ext y; simp only [mem_preimage,realHexagon,mem_setOf_eq,mem_Ioo,max_lt_iff,lt_min_iff,hxa,true_and]
      rw [abs_lt,abs_lt]
      constructor <;> intro h <;> rcases h with ⟨⟨h1,h2⟩,h3,h4⟩ <;>
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    rw [he,Real.volume_Ioo,hexagonWidth,indicator_of_mem hx]
    congr 1
    rcases le_total x 0 with h|h
    · rw [max_eq_right (by linarith),min_eq_left (by linarith),abs_of_nonpos h]; ring
    · rw [max_eq_left (by linarith),min_eq_right (by linarith),abs_of_nonneg h]; ring
  · have he : Prod.mk x ⁻¹' realHexagon h = ∅ := by
      ext y; simp [realHexagon,show ¬|x|<h from fun h=>hx (abs_lt.mp h)]
    rw [he,measure_empty,hexagonWidth,indicator_of_notMem hx,ENNReal.ofReal_zero]

theorem hexagonWidth_integrable {h : ℝ} (hh : 0<h) :
    Integrable (hexagonWidth h) volume := by
  have hC : Continuous (fun x : ℝ=>2*h-|x|) := by fun_prop
  have hI : IntegrableOn (fun x : ℝ=>2*h-|x|) (Ioo (-h) h) :=
    (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact hI.integrable_indicator measurableSet_Ioo

theorem hexagonWidth_nonneg {h : ℝ} (hh : 0<h) (x : ℝ) : 0≤hexagonWidth h x := by
  classical
  unfold hexagonWidth
  by_cases hx : x∈Ioo (-h) h
  · rw [indicator_of_mem hx]; have := abs_lt.mpr hx; linarith
  · simp [indicator_of_notMem hx]

theorem hexagonWidth_integral {h : ℝ} (hh : 0<h) :
    (∫ x : ℝ,hexagonWidth h x)=3*h^2 := by
  unfold hexagonWidth
  rw [integral_indicator measurableSet_Ioo]
  have he : (volume : Measure ℝ).restrict (Ioo (-h) h) =
      volume.restrict (Ioc (-h) h) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [he,←intervalIntegral.integral_of_le (by linarith)]
  have hf : Continuous (fun x : ℝ => 2*h-|x|) := by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-h) 0) (hf.intervalIntegrable 0 h)]
  have hleft : ∫ x in -h..0,(2*h-|x|) = ∫ x in -h..0,(2*h+x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : -h≤0)] at hx
    change 2*h-|x|=2*h+x
    rw [abs_of_nonpos hx.2]; ring
  have hright : ∫ x in 0..h,(2*h-|x|) = ∫ x in 0..h,(2*h-x) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hh.le] at hx
    change 2*h-|x|=2*h-x
    rw [abs_of_nonneg hx.1]
  have hla : (∫ x in -h..0, (2*h+x)) = (∫ _ : ℝ in -h..0, 2*h) + ∫ x in -h..0,x :=
    intervalIntegral.integral_add (f:=fun _ : ℝ=>2*h) (g:=fun x:ℝ=>x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  have hra : (∫ x in 0..h, (2*h-x)) = (∫ _ : ℝ in 0..h, 2*h) - ∫ x in 0..h,x :=
    intervalIntegral.integral_sub (f:=fun _ : ℝ=>2*h) (g:=fun x:ℝ=>x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  rw [hleft,hright,hla,hra,intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,integral_id]
  simp
  ring

theorem realHexagon_area {h : ℝ} (hh : 0<h) :
    volume (realHexagon h) = ENNReal.ofReal (3*h^2) := by
  change (volume.prod volume) (realHexagon h) = _
  rw [Measure.prod_apply (realHexagon_measurable h)]
  simp_rw [realHexagon_section hh]
  rw [←ofReal_integral_eq_lintegral_ofReal (hexagonWidth_integrable hh) (ae_of_all _ (hexagonWidth_nonneg hh)),
    hexagonWidth_integral hh]

end PTZ.R564R566
