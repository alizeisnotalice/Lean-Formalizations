module

public import Gap.Angular.ShortDyadicSum
public import Gap.Angular.VariablePrimitiveGradientBorel

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Heat

def shortDyadicFraction (h : ℝ) (j : ℕ) := h*(1/2:ℝ)^j

theorem shortDyadicFraction_pos {h : ℝ} (hh : 0 < h) (j : ℕ) :
    0 < shortDyadicFraction h j := by unfold shortDyadicFraction; positivity

theorem shortDyadicFraction_le {h : ℝ} (hh : 0 < h) (j : ℕ) :
    shortDyadicFraction h j ≤ h := by
  unfold shortDyadicFraction
  exact mul_le_of_le_one_right hh.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem shortDyadicFraction_succ (h : ℝ) (j : ℕ) :
    shortDyadicFraction h (j+1) = shortDyadicFraction h j/2 := by
  unfold shortDyadicFraction
  rw [pow_succ]
  ring

theorem shortDyadicFraction_tendsto (h : ℝ) :
    Tendsto (shortDyadicFraction h) atTop (𝓝 0) := by
  unfold shortDyadicFraction
  simpa using (tendsto_const_nhds (x:=h)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num))

theorem short_dyadic_primitive_telescope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) {h : ℝ} (hh : 0 < h) (hI : IntegrableOn g (Ioo 0 h)) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,∫ l in Ioc (shortDyadicFraction h j/2) (shortDyadicFraction h j),g l)
      atTop (𝓝 (∫ l in Ioo 0 h,g l)) := by
  let G := fun a : ℝ => ∫ l in 0..a,g l
  have hInt : IntervalIntegrable g volume 0 h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).mpr hI
  have hCont : ContinuousOn G (Icc 0 h) := by
    simpa [G,uIcc_of_le hh.le] using intervalIntegral.continuousOn_primitive_interval' hInt (left_mem_uIcc)
  have hGI (j : ℕ) : IntervalIntegrable g volume 0 (shortDyadicFraction h j) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (shortDyadicFraction_pos hh j).le).mpr
      (hI.mono_set (Ioo_subset_Ioo_right (shortDyadicFraction_le hh j)))
  have hD (j : ℕ) : (∫ l in Ioc (shortDyadicFraction h j/2) (shortDyadicFraction h j),g l) =
      G (shortDyadicFraction h j)-G (shortDyadicFraction h (j+1)) := by
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hGI j) (hGI (j+1)),shortDyadicFraction_succ,
      intervalIntegral.integral_of_le (half_le_self (shortDyadicFraction_pos hh j).le)]
  have hSum (N : ℕ) : (∑ j ∈ Finset.range N,∫ l in Ioc (shortDyadicFraction h j/2) (shortDyadicFraction h j),g l) =
      G h-G (shortDyadicFraction h N) := by
    induction N with
    | zero => simp [shortDyadicFraction]
    | succ k ih => rw [Finset.sum_range_succ,ih,hD];abel
  have hG : Tendsto (fun N =>G (shortDyadicFraction h N)) atTop (𝓝 (G 0)) :=
    (hCont 0 ⟨le_rfl,hh.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨shortDyadicFraction_tendsto h,Eventually.of_forall
        (fun j=>⟨(shortDyadicFraction_pos hh j).le,shortDyadicFraction_le hh j⟩)⟩)
  simp_rw [hSum]
  have h0 : G 0 = 0 := intervalIntegral.integral_same
  have hH : G h = ∫ l in Ioo 0 h,g l := by unfold G;rw [intervalIntegral.integral_of_le hh.le,integral_Ioc_eq_integral_Ioo]
  have hLim := (tendsto_const_nhds (x:=G h)).sub hG
  rw [h0,sub_zero] at hLim
  rw [←hH]
  exact hLim

theorem short_dyadic_integral_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure X}
    (u : ℕ → X → E) (hU : ∀ j,Measurable (u j))
    (v : X → E) (hLim : ∀ᵐ x ∂μ,Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,u j x) atTop (𝓝 (v x)))
    (w : X → ℝ) (hm : Measurable w) (hw : ∀ x, 0 ≤ w x)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) {A : ℝ≥0∞}
    (hB : ∀ j,(∫⁻ x,ENNReal.ofReal (w x*‖u j x‖^2) ∂μ) ≤ A*ENNReal.ofReal ((b^2)^j)) :
    (∫⁻ x,ENNReal.ofReal (w x*‖v x‖^2) ∂μ) ≤ A*ENNReal.ofReal ((1-b)⁻¹)^2 := by
  let f (N : ℕ) (x : X) := ENNReal.ofReal (w x*‖∑ j ∈ Finset.range N,u j x‖^2)
  have hfm (N : ℕ) : Measurable (f N) :=
    (hm.mul ((Finset.measurable_sum _ (fun j _ => hU j)).norm.pow_const 2)).ennreal_ofReal
  have hC (N : ℕ) := short_dyadic_integral_sq u (fun j => (hU j).norm) w hm hw hb hb₁ hB N
  have hp : ∀ᵐ x ∂μ,ENNReal.ofReal (w x*‖v x‖^2)≤liminf (fun N=>f N x) atTop := by
    filter_upwards [hLim] with x hx
    have hh : Tendsto (fun N => f N x) atTop (𝓝 (ENNReal.ofReal (w x*‖v x‖^2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hx.norm.pow 2))
    exact hh.liminf_eq.symm.le
  exact (lintegral_mono_ae hp).trans ((lintegral_liminf_le hfm).trans
    ((liminf_le_liminf (Eventually.of_forall hC)).trans_eq (liminf_const _)))

end YauGap.Geometry
