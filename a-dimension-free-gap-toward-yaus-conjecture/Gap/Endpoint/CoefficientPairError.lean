module

public import Gap.Endpoint.ResponseGradientProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Mixed Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

private theorem square_weight_memLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {e w : X → ℝ} (he : AEStronglyMeasurable e μ) (hw : AEStronglyMeasurable w μ)
    (hw₀ : ∀ᵐ z ∂μ, 0 ≤ w z) {B : ℝ} (hB : 0 ≤ B)
    (hCost : (∫⁻ z,ENNReal.ofReal (w z)*ENNReal.ofReal ((e z)^2) ∂μ) ≤ ENNReal.ofReal B) :
    MemLp (fun z => e z*Real.sqrt (w z)) 2 μ ∧
      (∫ z,(e z*Real.sqrt (w z))^2 ∂μ) ≤ B := by
  let g z := e z*Real.sqrt (w z)
  have hg : AEStronglyMeasurable g μ := he.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hw)
  have hEq : (fun z => ENNReal.ofReal ((g z)^2)) =ᵐ[μ]
      fun z => ENNReal.ofReal (w z)*ENNReal.ofReal ((e z)^2) := hw₀.mono fun z hz => by
    change ENNReal.ofReal ((e z*Real.sqrt (w z))^2) = _
    rw [mul_pow,Real.sq_sqrt hz,ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  have hC : (∫⁻ z,ENNReal.ofReal ((g z)^2) ∂μ) ≤ ENNReal.ofReal B :=
    (lintegral_congr_ae hEq).trans_le hCost
  have hPos : ∀ᵐ z ∂μ, 0 ≤ (g z)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun z => (g z)^2) μ :=
    ⟨hg.pow 2,(hasFiniteIntegral_iff_ofReal hPos).mpr (hC.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hg).mpr hi,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hPos).trans_le hC)

private theorem abs_integral_le_square_product {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Q U V : X → ℝ} (hQ : AEStronglyMeasurable Q μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hLe : ∀ᵐ z ∂μ, |Q z| ≤ |U z| * |V z|) :
    Integrable Q μ ∧
      |∫ z,Q z ∂μ| ≤ Real.sqrt (∫ z,(U z)^2 ∂μ)*Real.sqrt (∫ z,(V z)^2 ∂μ) := by
  have hP := hU.abs.integrable_mul hV.abs
  have hi : Integrable Q μ := hP.mono' hQ hLe
  refine ⟨hi,abs_integral_le_integral_abs.trans ?_⟩
  exact (integral_mono_ae hi.abs hP hLe).trans (integral_abs_mul_le_sqrt_mul_sqrt hU hV)

variable {T : Type*} [MeasurableSpace T] {n : ℕ}
  {ρ a : Amb n → ℝ} {A : Amb n → End n}

private theorem stress_pair_energy_integrable_on_product (ν : Measure T) [SFinite ν]
    (pair : SmoothPair ρ A) {Y : Amb n × T → Amb n}
    (hY : MemLp Y 2 ((weighted ρ).prod ν)) :
    Integrable (fun z => ⟪A z.1 (Y z),Y z⟫_ℝ) ((weighted ρ).prod ν) := by
  have hM := ((pair.2.1.continuous.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable
    : AEStronglyMeasurable (fun z : Amb n × T => A z.1) ((weighted ρ).prod ν))
  have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  refine (hY.integrable_norm_pow (p := 2) (by norm_num)).mono'
    ((hApply.comp_aestronglyMeasurable (hM.prodMk hY.aestronglyMeasurable)).inner hY.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1] with z hz
  rw [Real.norm_of_nonneg (hz.2.2.1 _)]
  exact hz.2.2.2.1 _

/-- Removing the coefficient approximation has a quantitative error
on the true stress and volume products. The error is squared against
the original common response gradient law, with no amplitude weights.
The physical test derivative carries its own amplitude factors. -/
theorem response_coefficient_pair_error (ν : Measure T) [SFinite ν]
    (pair : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) {s : ℝ} (hs : 0 < s)
    (e : Amb n × T → ℝ) (he : Measurable e)
    (Y : Amb n × T → Amb n) (hY : MemLp Y 2 ((round n).prod ν))
    {B : ℝ} (hB : 0 ≤ B)
    (hCost : (∫⁻ z,ENNReal.ofReal ((e z)^2) ∂(responseGradientLaw ρ A s a).prod ν) ≤ ENNReal.ofReal B) :
    let AErr z := e z*⟪A z.1 (gradS a z.1),Y z⟫_ℝ
    let RErr z := s*e z*⟪gradS a z.1,Y z⟫_ℝ
    Integrable AErr ((weighted ρ).prod ν) ∧ Integrable RErr ((round n).prod ν) ∧
      |∫ z,AErr z ∂(weighted ρ).prod ν| ≤ Real.sqrt B*
        Real.sqrt (∫ z,⟪A z.1 (Y z),Y z⟫_ℝ ∂(weighted ρ).prod ν) ∧
      |∫ z,RErr z ∂(round n).prod ν| ≤ Real.sqrt B*Real.sqrt
        (s*(∫ z,‖Y z‖^2 ∂(round n).prod ν)) := by
  let τ := weighted ρ
  let vol := round n
  let v (z : Amb n × T) := gradS a z.1
  let E (z : Amb n × T) := ⟪A z.1 (v z),v z⟫_ℝ
  let V (z : Amb n × T) := s*‖v z‖^2
  let U (z : Amb n × T) := ⟪A z.1 (Y z),Y z⟫_ℝ
  let W (z : Amb n × T) := s*‖Y z‖^2
  let X (z : Amb n × T) := e z*⟪A z.1 (v z),Y z⟫_ℝ
  let Z (z : Amb n × T) := s*e z*⟪v z,Y z⟫_ℝ
  obtain ⟨P⟩ := exists_roundDensityBounds pair.1.continuous (fun x hx => (pair.2.2.2 x hx).1)
  let _ := pair.2.2.1.1
  have hYτ : MemLp Y 2 (τ.prod ν) := by
    apply (hY.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono P.weighted_le le_rfl
  have hFail := hCost
  rw [lintegral_responseGradient_product ν pair ha s _ (he.pow_const 2).ennreal_ofReal] at hFail
  have hAerr : (∫⁻ z,ENNReal.ofReal (E z)*ENNReal.ofReal ((e z)^2) ∂τ.prod ν) ≤ ENNReal.ofReal B :=
    (le_add_right le_rfl).trans hFail
  have hRerr : (∫⁻ z,ENNReal.ofReal (V z)*ENNReal.ofReal ((e z)^2) ∂vol.prod ν) ≤ ENNReal.ofReal B := by
    simp_rw [V,ENNReal.ofReal_mul hs.le,mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_add_left le_rfl).trans hFail
  have hAdmis : ∀ᵐ z ∂τ.prod ν, Admissible z.1 (A z.1) :=
    Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1
  have hE : Measurable E := by
    exact (((pair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).inner
      (contDiff_gradS ha).continuous).measurable.comp measurable_fst)
  have hV : Measurable V := measurable_const.mul
    (((contDiff_gradS ha).continuous.norm.pow 2).measurable.comp measurable_fst)
  obtain ⟨hAB,hABcost⟩ := square_weight_memLp (τ.prod ν) he.aestronglyMeasurable hE.aestronglyMeasurable
    (hAdmis.mono fun _ hx => hx.2.2.1 _) hB hAerr
  obtain ⟨hRB,hRBcost⟩ := square_weight_memLp (vol.prod ν) he.aestronglyMeasurable hV.aestronglyMeasurable
    (Eventually.of_forall fun _ => mul_nonneg hs.le (sq_nonneg _)) hB hRerr
  have hU := stress_pair_energy_integrable_on_product ν pair hYτ
  have hW : Integrable W (vol.prod ν) :=
    (hY.integrable_norm_pow (p := 2) (by norm_num)).const_mul s
  have hU₀ : ∀ᵐ z ∂τ.prod ν, 0 ≤ U z := hAdmis.mono fun _ hx => hx.2.2.1 _
  have hW₀ (z : Amb n × T) : 0 ≤ W z := mul_nonneg hs.le (sq_nonneg _)
  have hUsq : (fun z => (Real.sqrt (U z))^2) =ᵐ[τ.prod ν] U :=
    hU₀.mono fun _ hz => Real.sq_sqrt hz
  have hWsq : (fun z => (Real.sqrt (W z))^2) =ᵐ[vol.prod ν] W :=
    Eventually.of_forall fun z => Real.sq_sqrt (hW₀ z)
  have hUlp : MemLp (fun z => Real.sqrt (U z)) 2 (τ.prod ν) :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hU.aestronglyMeasurable)).mpr
      (hU.congr hUsq.symm)
  have hWlp : MemLp (fun z => Real.sqrt (W z)) 2 (vol.prod ν) :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hW.aestronglyMeasurable)).mpr
      (hW.congr hWsq.symm)
  have hAv : StronglyMeasurable (fun z : Amb n × T => A z.1 (v z)) :=
    (pair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).stronglyMeasurable.comp_measurable measurable_fst
  have hv : StronglyMeasurable v := (contDiff_gradS ha).continuous.stronglyMeasurable.comp_measurable measurable_fst
  have hX : AEStronglyMeasurable X (τ.prod ν) :=
    he.aestronglyMeasurable.mul (hAv.aestronglyMeasurable.inner hYτ.aestronglyMeasurable)
  have hZ : AEStronglyMeasurable Z (vol.prod ν) :=
    (he.aestronglyMeasurable.const_mul s).mul (hv.aestronglyMeasurable.inner hY.aestronglyMeasurable)
  obtain ⟨hXI,hXE⟩ := abs_integral_le_square_product (τ.prod ν) (Q := X) (U := fun z => e z*Real.sqrt (E z))
    (V := fun z => Real.sqrt (U z)) hX hAB hUlp (by
    filter_upwards [hAdmis] with z hz
    unfold X
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (stress_inner_abs_le_sqrt hz.2.1 hz.2.2.1 _ _) (abs_nonneg _))
  obtain ⟨hZI,hZE⟩ := abs_integral_le_square_product (vol.prod ν) (Q := Z) (U := fun z => e z*Real.sqrt (V z))
    (V := fun z => Real.sqrt (W z)) hZ hRB hWlp (by
    filter_upwards [] with z
    unfold Z
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hs.le,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [V,W,Real.sqrt_mul hs.le,Real.sqrt_sq (norm_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v z) (Y z))
      (mul_nonneg hs.le (abs_nonneg (e z)))
    calc
      _ ≤ _ := h
      _ = _ := by nth_rw 1 [← Real.sq_sqrt hs.le]; ring)
  refine ⟨hXI,hZI,?_,?_⟩
  · exact hXE.trans (mul_le_mul (Real.sqrt_le_sqrt hABcost)
      (Real.sqrt_le_sqrt ((integral_congr_ae hUsq).le)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact hZE.trans (mul_le_mul (Real.sqrt_le_sqrt hRBcost)
      (Real.sqrt_le_sqrt (by rw [integral_congr_ae hWsq]; exact (integral_const_mul _ _).le))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end YauGap.Endpoint
