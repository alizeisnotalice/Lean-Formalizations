module

public import Gap.Angular.ShortDyadicPrimitive
public import Gap.Angular.CommonShortProjectedScore
public import Gap.Moving.MovingBivector
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Moving.HeatErrorMoments

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The literal short primitive with the same central scale and weight.
Its derivative is not an independently chosen field. -/
def commonShortProjectedPrimitive (Q : CommonPhysicalSources hn p pair s ι)
    (h t : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : Amb n ⊗[ℝ] Amb n :=
  lineComplement e (sphereBivector n x (stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x))

theorem common_short_gradient_integrable (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    IntegrableOn (fun l=>gradS (stressHeatApply (weighted ρ) Q.weight l) x) (Ioo 0 t) := by
  let τ:=weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let M:=∑i∈Q.indices,Q.c i*(Q.component i).M^4
  have hM:0≤M:=Finset.sum_nonneg fun i hi=>mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _)
  have hW:MemLp Q.weight 2 τ:=MemLp.of_bound (Q.weight_bounded hs.le).2.1 M
    ((Q.weight_bounded hs.le).2.2.mono fun y hy=>by rw [Real.norm_of_nonneg ((Q.weight_bounded hs.le).1 y)];exact hy)
  have hI:=stressHeatPrimitive_gradient_integrable hn p pair (commonWeight_integrable Q hs.le) hW hM
    (ae_of_all _ (Q.weight_bounded hs.le).1) (Q.weight_bounded hs.le).2.2 ht ht hx
  apply hI.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 t) measurableSet_Ioo] with l hl
  rw [timeKernel_eq_one hl.1 hl.2.le,one_smul]

theorem common_short_primitive_integral (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t h : ℝ} (ht : 0 < t) (hh:h∈Ioc 0 1) {x : Amb n} (hx : ‖x‖=Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    commonShortProjectedPrimitive Q h t x e =
      ∫ l in Ioo 0 (h*t),lineComplement e (sphereBivector n x (gradS (stressHeatApply (weighted ρ) Q.weight l) x)) := by
  let L:= (lineComplement e).comp (sphereBivectorCLM n x)
  let F:=fun l=>gradS (stressHeatApply (weighted ρ) Q.weight l) x
  have hI:IntegrableOn F (Ioo 0 (h*t)):=(common_short_gradient_integrable Q hs ht hx).mono_set
    (Ioo_subset_Ioo_right (mul_le_of_le_one_left ht.le hh.2))
  have he : stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x = ∫ l in Ioo 0 (h*t),F l := by
    unfold stressHeatPrimitiveGradient
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 (h*t)) measurableSet_Ioo] with l hl
    rw [timeKernel_eq_one hl.1 (hl.2.le.trans (mul_le_of_le_one_left ht.le hh.2)),one_smul]
  change L (stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x)=_
  rw [he]
  exact (L.integral_comp_comm hI).symm

theorem common_short_projected_bin (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t h : ℝ} (ht : 0 < t) (hh:h∈Ioc 0 1) {x : Amb n} (hx : ‖x‖=Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    commonShortProjectedPrimitive Q h t x e-commonShortProjectedPrimitive Q (h/2) t x e =
      (∫ l in Ioc (h*t/2) (h*t),lineComplement e (normalScoreVector n (weighted ρ) A Q.weight l x))+
      (∫ l in Ioc (h*t/2) (h*t),lineComplement e (commonTangentialHeat Q l x)) := by
  let L := (lineComplement e).comp (sphereBivectorCLM n x)
  let g := fun l=>L (gradS (stressHeatApply (weighted ρ) Q.weight l) x)
  let H:=h*t
  let J:=Ioc (H/2) H
  have hH:0<H:=mul_pos hh.1 ht
  have hJH: H≤t:=mul_le_of_le_one_left ht.le hh.2
  have hh₂:h/2∈Ioc (0:ℝ) 1:=⟨half_pos hh.1,by linarith only [hh.2]⟩
  have hI:IntegrableOn g (Ioo 0 H):= L.integrable_comp ( (common_short_gradient_integrable Q hs ht hx).mono_set (Ioo_subset_Ioo_right hJH))
  have hI₁:IntervalIntegrable g volume 0 H:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hH.le).mpr hI
  have hI₂:IntervalIntegrable g volume 0 (H/2):=(intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos hH).le).mpr
    (hI.mono_set (Ioo_subset_Ioo_right (half_le_self hH.le)))
  rw [common_short_primitive_integral Q hs ht hh hx e,common_short_primitive_integral Q hs ht hh₂ hx e]
  change (∫ l in Ioo 0 H,g l)-(∫ l in Ioo 0 (h/2*t),g l)=_
  rw [show h/2*t=H/2 by unfold H;ring,←integral_Ioc_eq_integral_Ioo,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hH.le,←intervalIntegral.integral_of_le (half_pos hH).le,
    intervalIntegral.integral_interval_sub_left hI₁ hI₂,intervalIntegral.integral_of_le (half_le_self hH.le)]
  let N:=fun l=>lineComplement e (normalScoreVector n (weighted ρ) A Q.weight l x)
  let V:=fun l=>lineComplement e (commonTangentialHeat Q l x)
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hWi:MemLp Q.weight 2 (weighted ρ):=MemLp.of_bound (Q.weight_bounded hs.le).2.1 _
    ((Q.weight_bounded hs.le).2.2.mono fun y hy=>by rw [Real.norm_of_nonneg ((Q.weight_bounded hs.le).1 y)];exact hy)
  have hNi:IntegrableOn N J:= (((lineComplement e).continuous.comp_continuousOn
    (weak_score_time_continuous hn pair (L:=H) (half_pos hH) hx hWi e).2.2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hVi:IntegrableOn V J:= (((lineComplement e).continuous.comp_continuousOn
    (common_tangential_heat_continuous Q hs (L:=H) (half_pos hH) hx)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [←integral_add hNi hVi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Ioc] with l hl
  unfold g L N V
  simp only [ContinuousLinearMap.comp_apply,sphereBivectorCLM_apply]
  rw [common_tangential_heat_split Q hs ((half_pos hH).trans hl.1) x,map_add]
  exact add_comm _ _

theorem common_short_projected_bins_tendsto (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t h : ℝ} (ht : 0 < t) (hh:h∈Ioc 0 1) {x : Amb n} (hx : ‖x‖=Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    Tendsto (fun N:ℕ=>∑j∈Finset.range N,
      (commonShortProjectedPrimitive Q (shortDyadicFraction h j) t x e -
      commonShortProjectedPrimitive Q (shortDyadicFraction h (j+1)) t x e))
      atTop (𝓝 (commonShortProjectedPrimitive Q h t x e)) := by
  let L:=(lineComplement e).comp (sphereBivectorCLM n x)
  let g:=fun l=>L (gradS (stressHeatApply (weighted ρ) Q.weight l) x)
  let H:=h*t
  have hH:0<H:=mul_pos hh.1 ht
  have hI:IntegrableOn g (Ioo 0 H):=L.integrable_comp ((common_short_gradient_integrable Q hs ht hx).mono_set
    (Ioo_subset_Ioo_right (mul_le_of_le_one_left ht.le hh.2)))
  have he (j:ℕ):commonShortProjectedPrimitive Q (shortDyadicFraction h j) t x e -
      commonShortProjectedPrimitive Q (shortDyadicFraction h (j+1)) t x e =
      ∫ l in Ioc (shortDyadicFraction H j/2) (shortDyadicFraction H j),g l:=by
    have hj (k:ℕ):shortDyadicFraction h k∈Ioc (0:ℝ) 1:=
      ⟨shortDyadicFraction_pos hh.1 k,(shortDyadicFraction_le hh.1 k).trans hh.2⟩
    rw [common_short_primitive_integral Q hs ht (hj j) hx e,common_short_primitive_integral Q hs ht (hj (j+1)) hx e]
    have hE (k:ℕ):shortDyadicFraction h k*t=shortDyadicFraction H k:=by unfold H shortDyadicFraction;ring
    change (∫ l in Ioo 0 (shortDyadicFraction h j*t),g l)-
      (∫ l in Ioo 0 (shortDyadicFraction h (j+1)*t),g l)=_
    rw [hE,hE,shortDyadicFraction_succ]
    have hK (a:ℝ)(ha:0≤a)(hAH:a≤H):IntervalIntegrable g volume 0 a:=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr (hI.mono_set (Ioo_subset_Ioo_right hAH))
    have hk:=shortDyadicFraction_pos hH j
    rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le hk.le,←intervalIntegral.integral_of_le (half_pos hk).le,
      intervalIntegral.integral_interval_sub_left
        (hK _ hk.le (shortDyadicFraction_le hH j)) (hK _ (half_pos hk).le ((half_le_self hk.le).trans (shortDyadicFraction_le hH j))),
      intervalIntegral.integral_of_le (half_le_self hk.le)]
  simp_rw [he]
  rw [common_short_primitive_integral Q hs ht hh hx e]
  exact short_dyadic_primitive_telescope g hH hI

end YauGap.Geometry
