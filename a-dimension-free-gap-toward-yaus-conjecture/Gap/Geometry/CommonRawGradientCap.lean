module

public import Gap.Geometry.CommonAuxiliaryScore
public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Moving.StressHeatPointBounds

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Selection YauGap.Moving YauGap.Endpoint
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonWeightCap (Q : CommonPhysicalSources hn p pair s ι) :=
  ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4

def commonCorrectionCap (Q : CommonPhysicalSources hn p pair s ι) :=
  ∑ i ∈ Q.indices,Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*(Q.component i).M^4)

theorem commonCorrectionCap_nonneg (Q : CommonPhysicalSources hn p pair s ι) :
    0 ≤ commonCorrectionCap Q := by
  unfold commonCorrectionCap
  apply Finset.sum_nonneg
  intro i hi
  have hC : 0 ≤ commonAuxiliaryCorrectionCoeff (Q.component i).ε := by unfold commonAuxiliaryCorrectionCoeff; positivity
  exact mul_nonneg (Q.positive i hi).le (mul_nonneg hC (pow_nonneg (Q.component i).M_nonneg 4))

theorem common_correction_cap (Q : CommonPhysicalSources hn p pair s ι) (l : ℝ) :
    ∀ᵐ y ∂weighted ρ, Q.correction l y ≤ commonCorrectionCap Q*l^4 := by
  have hEach : ∀ᵐ y ∂weighted ρ, ∀ i ∈ Q.indices,
      weightedH2Value p ((Q.component i).auxiliary l) y ≤ (Q.component i).M :=
    (Filter.eventually_all_finset Q.indices).mpr fun i _ => intrinsicAuxiliaryGraph_le_const hn p pair
      (pow_pos (Q.component i).ε_pos 2) l (Q.component i).M (commonObstacle_absolute_bounds (Q.component i))
  filter_upwards [hEach] with y hy
  unfold CommonPhysicalSources.correction commonCorrectionCap
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hC : 0 ≤ commonAuxiliaryCorrectionCoeff (Q.component i).ε := by unfold commonAuxiliaryCorrectionCoeff; positivity
  have h := pow_le_pow_left₀
    (le_max_right (weightedH2Value p ((Q.component i).auxiliary l) y) 0)
    (max_le (hy i hi) (Q.component i).M_nonneg) 4
  change Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*l^4*
    (max (weightedH2Value p ((Q.component i).auxiliary l) y-0) 0)^4) ≤ _
  rw [sub_zero]
  have hl₀ : 0 ≤ l^4 := by
    rw [show l^4 = (l^2)^2 by ring]
    exact sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (mul_nonneg hC hl₀)) (Q.positive i hi).le).trans_eq (by ring)

theorem common_raw_gradient_cap (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {l : ℝ} (hl : l ∈ Ioc 0 Q.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let B := commonWeightCap Q+commonCorrectionCap Q*Q.U^4
    ‖gradS (Q.raw l) x‖ ≤ (B*p.upper)/Real.sqrt l ∧
      ‖gradS (commonHeatedCorrection Q l) x‖ ≤ (B*p.upper)/Real.sqrt l ∧
      commonHeatedCorrection Q l x ≤ (commonCorrectionCap Q*p.upper)*l^4 := by
  intro B
  have hC := commonCorrectionCap_nonneg Q
  have hU : 0 ≤ commonCorrectionCap Q*Q.U^4 := mul_nonneg hC (pow_nonneg Q.U_pos.le 4)
  have hW : 0 ≤ commonWeightCap Q :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg 4)
  have hB := add_nonneg hW hU
  have hp : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hWi := commonWeight_integrable Q hs.le
  obtain ⟨hW₀,_,hWB⟩ := Q.weight_bounded hs.le
  obtain ⟨hRi,hR₀,_⟩ := Q.correction_integral_bound hl
  have hRB := common_correction_cap Q l
  have hRc : commonCorrectionCap Q*l^4 ≤ commonCorrectionCap Q*Q.U^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.1.le hl.2 4) hC
  have hSrc : ∀ᵐ y ∂weighted ρ, (Q.weight+Q.correction l) y ≤ B := by
    filter_upwards [hWB,hRB] with y hw hr
    exact add_le_add hw (hr.trans hRc)
  have hH := stressHeatApply_bounded_positive hn p pair (hWi.add hRi) hB
    (hR₀.mono fun y hy => add_nonneg (hW₀ y) hy) hSrc hl.1 hx
  have hR := stressHeatApply_bounded_positive hn p pair hRi
    (mul_nonneg hC (pow_nonneg hl.1.le 4)) hR₀ hRB hl.1 hx
  refine ⟨?_,hR.2.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hRc.trans (le_add_of_nonneg_left hW)) hp) (Real.sqrt_nonneg _)),hR.2.1.trans_eq (by ring)⟩
  rw [Q.raw_eq_density hl,show Q.density l = stressHeatApply (weighted ρ) (Q.weight+Q.correction l) l
    from funext (Q.density_eq_stressHeat hs.le hl)]
  exact hH.2.2

end YauGap.Geometry
