module

public import Gap.Geometry.CommonAngleParetoRow
public import Gap.Geometry.CommonGaussianOccupation
public import Gap.Geometry.CommonParetoFourth

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison YauGap.Transfer
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonAngleParetoCost (η D c C : ℝ) : ℝ :=
  (96/92)*8*commonAngleErrorCoeff η D C*commonGaussianOccupationConstant c C

theorem commonAngleParetoCost_nonneg {η D c C : ℝ}
    (hη : 0 < η) (hD : 0 ≤ D) (hc : 0 < c) (hcc : c ≤ C) :
    0 ≤ commonAngleParetoCost η D c C := by
  have hO := commonGaussianOccupationConstant_nonneg hc hcc
  have hC := hc.trans_le hcc
  unfold commonAngleParetoCost commonAngleErrorCoeff
  positivity

set_option maxHeartbeats 1250000 in
theorem common_angle_pareto_occupation (X : CommonPhysicalSources hn p pair s ι)
    {c C T D : ℝ} {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T D F)
    {η : ℝ} (hη : 0 < η) {z : ℝ} (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ w in Iic (Real.log T),ENNReal.ofReal
      (commonAngleErrorCoeff η D C*s*z*commonAngleDilationDecay X.scale s c C (Real.exp w) z x)) ≤
      ENNReal.ofReal ((8*commonAngleErrorCoeff η D C*commonGaussianOccupationConstant c C*s)*z^4) := by
  have hD := (m.mask T ⟨m.hT,le_rfl⟩).hd
  have hC := m.hc.trans_le m.hcc
  have hK : 0 ≤ commonAngleErrorCoeff η D C := by unfold commonAngleErrorCoeff; positivity
  have hz₀ := zero_lt_one.trans_le hz
  have hL : 0 ≤ commonAngleErrorCoeff η D C*s*z := mul_nonneg (mul_nonneg hK m.hs.le) hz₀.le
  simp_rw [ENNReal.ofReal_mul hL]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := common_gaussian_occupation X m.hs m.hc m.hcc m.hT m.hTU (z := 2*z)
    (by linarith only [hz]) hx
  rw [logTime_formula m.hT] at h
  have hSub : (∫⁻ w in Iic (Real.log T),ENNReal.ofReal
      (commonAngleDilationDecay X.scale s c C (Real.exp w) z x)) ≤
      ENNReal.ofReal (commonGaussianOccupationConstant c C*(2*z)^3) := by
    refine le_trans ?_ h
    apply lintegral_mono
    intro w
    apply ENNReal.ofReal_le_ofReal
    unfold commonAngleDilationDecay
    apply Real.exp_le_exp.mpr
    simp only [neg_div]
    apply neg_le_neg
    rw [show (1000000000:ℝ)*(2*z) = 2000000000*z by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (le_max_left _ _) _ 2
    apply max_le_max le_rfl
    linarith only [hz]
  refine (mul_le_mul_right hSub _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  ring

set_option maxHeartbeats 1250000 in
theorem common_angle_pareto_cost (X : CommonPhysicalSources hn p pair s ι)
    {c C T D : ℝ} {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T D F)
    {w : Amb n → ℝ} (hw : Charge w) (hLaw : raw w = X.law) {η : ℝ} (hη : 0 < η) :
    let Y := ENNReal.ofReal (commonAngleParetoCost η D c C*s)*X.law univ
    let E := fun q => ∫⁻ x,movingError hn η A w F q x ∂X.law
    let R := fun q => ∫⁻ x,movingReverseError hn η A w F q x ∂X.law
    average T E ≤ Y ∧ average T R ≤ Y := by
  intro Y E R
  let B := 8*commonAngleErrorCoeff η D C*commonGaussianOccupationConstant c C*s
  have hD := (m.mask T ⟨m.hT,le_rfl⟩).hd
  have hC := m.hc.trans_le m.hcc
  have hO := commonGaussianOccupationConstant_nonneg m.hc m.hcc
  have hs := m.hs
  have hB : 0 ≤ B := by unfold B commonAngleErrorCoeff; positivity
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget m.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hSupp : ∀ᵐ x ∂X.law, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hS : ENNReal.ofReal ((96/92:ℝ)*B)*X.law univ = Y := by
    unfold Y B commonAngleParetoCost
    congr 2
    ring
  have hRows (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (z : ℝ) (hz : 1 < z) :
      (∫⁻ a in Iic (Real.log T),movingError hn η A w F (a,z) x) ≤ ENNReal.ofReal (B*z^4) ∧
      (∫⁻ a in Iic (Real.log T),movingReverseError hn η A w F (a,z) x) ≤ ENNReal.ofReal (B*z^4) := by
    have hb := common_angle_pareto_occupation X m hη hz.le hx
    constructor <;> refine le_trans ?_ hb <;> apply lintegral_mono_ae <;>
      filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
    · have ht : Real.exp a ∈ Ioc 0 T :=
        ⟨Real.exp_pos _,(Real.le_log_iff_exp_le m.hT).mp ha⟩
      exact (common_angle_pareto_row X m hw hLaw hη ht hz.le hx).1
    · have ht : Real.exp a ∈ Ioc 0 T :=
        ⟨Real.exp_pos _,(Real.le_log_iff_exp_le m.hT).mp ha⟩
      exact (common_angle_pareto_row X m hw hLaw hη ht hz.le hx).2
  exact ⟨(average_cost_fourth (movingError_measurable hn pair η hw m.meas) hB
    (hSupp.mono fun x hx z hz => (hRows x hx z hz).1)).trans_eq hS,
    (average_cost_fourth (movingReverseError_measurable hn pair η hw m.meas) hB
      (hSupp.mono fun x hx z hz => (hRows x hx z hz).2)).trans_eq hS⟩

set_option maxHeartbeats 1350000 in
/-- Actual common W11 for the complete Pareto average, both directions,
using one shared mask and the very same normal distribution. -/
theorem common_angle_pareto_comparison (X : CommonPhysicalSources hn p pair s ι)
    {c C T D : ℝ} {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T D F)
    {W : Amb n → ℝ} (hW : Charge W) (hLaw : raw (ρ*W) = X.law) {η : ℝ} (hη : 0 < η) :
    let I := average T (fun q => ENNReal.ofReal (RoundNormal.angularI n hn ρ A
      (q.2*Real.exp q.1) ((W*F (Real.exp q.1)) ∘ radial n) (W ∘ radial n)))
    let J := average T (fun q => ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A
      (q.2*Real.exp q.1) ((W*F (Real.exp q.1)) ∘ radial n) (W ∘ radial n)))
    let P := ENNReal.ofReal (commonAngleParetoCost η D c C*s)*X.law univ
    J ≤ ENNReal.ofReal (1+η)*I+P ∧ I ≤ ENNReal.ofReal (1+η)*J+P := by
  intro I J P
  let w := ρ*W
  have hw : Charge w := (rho_charge p pair).mul hW
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget m.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨hE,hR⟩ := common_angle_pareto_cost X m hw hLaw hη
  have he := (movingError_measurable hn pair η hw m.meas).lintegral_prod_right'
    (ν := X.law)
  have hr := (movingReverseError_measurable hn pair η hw m.meas).lintegral_prod_right'
    (ν := X.law)
  have h₁ : movingPair hn T w F (tangentLoss A) = I := by
    unfold movingPair I
    apply average_eq m.hT
    intro a ha z
    dsimp only [w]
    rw [mul_assoc]
    exact (actual_pair hn p pair _ (hW.mul (m.mask _ ha).charge) hW).1
  have h₂ : movingPair hn T w F (exteriorLoss A) = J := by
    unfold movingPair J
    apply average_eq m.hT
    intro a ha z
    dsimp only [w]
    rw [mul_assoc]
    exact (actual_pair hn p pair _ (hW.mul (m.mask _ ha).charge) hW).2
  rw [← h₁,← h₂]
  unfold movingPair
  constructor
  · refine (average_add ENNReal.ofReal_ne_top he ?_).trans (add_le_add le_rfl hE)
    intro a ha z hz
    have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le m.hT).mp ha⟩
    exact pair_replace_raw hn pair hη (z*Real.exp a) (hw.mul (m.mask _ ht).charge) hw hLaw
  · refine (average_add ENNReal.ofReal_ne_top hr ?_).trans (add_le_add le_rfl hR)
    intro a ha z hz
    have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le m.hT).mp ha⟩
    exact pair_replace_raw_reverse hn pair hη (z*Real.exp a) (hw.mul (m.mask _ ht).charge) hw hLaw

end YauGap.Geometry
