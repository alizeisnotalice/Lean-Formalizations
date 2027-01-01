module
public import Gap.Recovery.ActualDyadicExteriorCosts
public import Gap.Endpoint.OverlapBochnerCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Measurable actual physical scalar/vector fields need no measurable
choice of L² representatives: directly integrate their slice costs
against the original amplitude-weighted retained bracket. -/
theorem dyadic_product_square_cost {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure X) [SFinite μ]
    (R : Finset ℕ) (T : ℝ) (m : ℕ→ℝ) (hm : ∀ i,0≤m i)
    (F : X×(ℕ×ℝ)→V) (hF : Measurable F)
    {C B : ℝ} (hC : 0≤C) (hB : 0≤B) (U : ℕ→ℝ→ℝ) (hU : ∀ i,Measurable (U i))
    (hBU : recoveryBracket R (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal (U i t))≤ENNReal.ofReal B)
    (hi : ∀ i∈R,∀ t∈Ioc 0 T,Integrable (fun x=>‖F (x,i,t)‖^2) μ)
    (hCost : ∀ i∈R,∀ t∈Ioc 0 T,(∫ x,‖F (x,i,t)‖^2 ∂μ)≤C*(m i*U i t)) :
    MemLp F 2 (μ.prod (dyadicLogTime R T)) ∧
    (∫ z,‖F z‖^2 ∂μ.prod (dyadicLogTime R T))≤C*B := by
  let ν := dyadicLogTime R T
  have hE : (∫⁻ z,ENNReal.ofReal (‖F z‖^2) ∂μ.prod ν)≤ENNReal.ofReal (C*B) := by
    rw [lintegral_prod_symm _ (hF.norm.pow_const 2).ennreal_ofReal.aemeasurable,ENNReal.ofReal_mul hC]
    apply dyadic_integral_dom_recoveryBracket R T _ (fun i t=>ENNReal.ofReal (U i t))
      (fun i=>(hU i).ennreal_ofReal) hBU
    intro i hiz t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i hiz t ht) (ae_of_all _ fun _=>sq_nonneg _),
      mul_assoc,← ENNReal.ofReal_mul (hm i),← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hCost i hiz t ht)
  have hP := ae_of_all (μ.prod ν) (fun z : X×(ℕ×ℝ)=>sq_nonneg ‖F z‖)
  have hI : Integrable (fun z=>‖F z‖^2) (μ.prod ν) :=
    ⟨hF.aestronglyMeasurable.norm.pow 2,(hasFiniteIntegral_iff_ofReal hP).mpr
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨(memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hI,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)).mp ((ofReal_integral_eq_lintegral_ofReal hI hP).trans_le hE)⟩

/-- The physical overlap controls every stationary integrable density
multiplied by a nonnegative supported bounded time factor. -/
theorem overlap_stationary_density_cost {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure T) [SFinite μ] [SFinite ν]
    (S : Set (X×T)) (hS : MeasurableSet S) {L : ℝ} (hL : 0≤L)
    (hO : ∀ᵐ x ∂μ,ν {t|(x,t)∈S}≤ENNReal.ofReal L)
    (g : X→ℝ) (hg : Measurable g) (hgi : Integrable g μ) (hg₀ : ∀ᵐ x ∂μ,0≤g x)
    (v : X×T→ℝ) (hv : Measurable v) {M : ℝ} (hM : 0≤M)
    (hV : ∀ᵐ z ∂μ.prod ν,0≤v z ∧ v z≤M)
    (hSupp : ∀ᵐ z ∂μ.prod ν,z∉S→v z=0) :
    Integrable (fun z=>g z.1*v z) (μ.prod ν) ∧
    (∫ z,g z.1*v z ∂μ.prod ν)≤M*L*(∫ x,g x ∂μ) := by
  let W (z : X×T) := g z.1*v z
  have hWm : Measurable W := (hg.comp measurable_fst).mul hv
  have hW₀ : ∀ᵐ z ∂μ.prod ν,0≤W z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg₀,hV] with z hgz hvz
    exact mul_nonneg hgz hvz.1
  have hlim : (∫⁻ z,ENNReal.ofReal (W z) ∂μ.prod ν)≤
      ENNReal.ofReal M*ENNReal.ofReal L*(∫⁻ x,ENNReal.ofReal (g x) ∂μ) := by
    rw [lintegral_prod _ hWm.ennreal_ofReal.aemeasurable,← lintegral_const_mul'' _
      hg.ennreal_ofReal.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hO,hg₀,Measure.ae_ae_of_ae_prod hV,Measure.ae_ae_of_ae_prod hSupp] with x hx hx₀ hvx hsx
    have hSx : MeasurableSet {t|(x,t)∈S} := hS.preimage (measurable_const.prodMk measurable_id)
    calc
      _ ≤ ∫⁻ t,({t|(x,t)∈S}:Set T).indicator (fun _=>ENNReal.ofReal (g x*M)) t ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hvx,hsx] with t ht hst
        by_cases hz : (x,t)∈S
        · rw [Set.indicator_of_mem (show t∈{t|(x,t)∈S} from hz)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht.2 hx₀)
        · rw [Set.indicator_of_notMem (show t∉{t|(x,t)∈S} from hz)]
          unfold W
          rw [hst hz,mul_zero,ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (g x*M)*ν {t|(x,t)∈S} := by rw [lintegral_indicator_const hSx]
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hx₀]
        exact (mul_le_mul' le_rfl hx).trans_eq (by ac_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hg₀,← ENNReal.ofReal_mul hM,
    ← ENNReal.ofReal_mul (mul_nonneg hM hL)] at hlim
  have hB := mul_nonneg (mul_nonneg hM hL) (integral_nonneg_of_ae hg₀)
  have hI : Integrable W (μ.prod ν) :=
    ⟨hWm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hW₀).mpr (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_integral_eq_lintegral_ofReal hI hW₀).trans_le hlim)⟩

end YauGap.Recovery
