module

public import Gap.Geometry.CommonWeakStressGreen
public import Gap.Geometry.CommonWeakTangential
public import Gap.Moving.HeatObstacleMajorant

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonFixedHeatAverage (O : CommonObstacle hn p pair s) : Lp ℝ 2 (weighted ρ) :=
  obstacleForcing (O.ε^2) (fun r => intrinsicHeatFlow hn p pair r.toNNReal) |weightedH2Value p O.q|

def commonFixedFourth (X : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  ∑ i ∈ X.indices, X.c i*((4*1600^3*((X.component i).ε⁻¹)^4)*(commonFixedHeatAverage (X.component i) x)^4)

theorem common_fixed_fourth_nonneg (X : CommonPhysicalSources hn p pair s ι) (x : Amb n) :
    0 ≤ commonFixedFourth X x :=
  Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le (by positivity)

private theorem common_component_fixed_heat_bounds (O : CommonObstacle hn p pair s) {t : ℝ}
    (ht : 0 < t) (htU : t ≤ O.ε^2/32) :
    let H := commonFixedHeatAverage O
    let G := weightedH2Value p (O.auxiliary t)
    let V := weightedH2Value p
    let F := V (intrinsicHeatAverageGraph hn p pair (O.ε^2) O.q)
    (∀ᵐ x ∂weighted ρ, 0 ≤ H x ∧ F x ≤ H x ∧ H x ≤ Real.exp 2*G x) := by
  intro H G V F
  have hθ := pow_pos O.ε_pos 2
  have hFH : |F| ≤ H := by
    unfold F V H commonFixedHeatAverage
    rw [value_intrinsicHeatAverageGraph]
    exact obstacleForcing_abs_le hn p pair hθ (weightedH2Value p O.q)
  have hHG : |H| ≤ Real.exp 2 • G := by
    have h := obstacleForcing_le_auxiliary hn p pair hθ |weightedH2Value p O.q| ht.le htU
    simpa only [abs_abs,H,G,commonFixedHeatAverage,CommonObstacle.auxiliary] using h
  filter_upwards [(Lp.coeFn_le _ _).mpr hFH,(Lp.coeFn_le _ _).mpr hHG,Lp.coeFn_abs F,Lp.coeFn_abs H,
    Lp.coeFn_smul (Real.exp 2) G] with x h1 h2 h3 h4 h5
  rw [h3] at h1
  rw [h4,h5,Pi.smul_apply,smul_eq_mul] at h2
  exact ⟨(abs_nonneg _).trans h1,(le_abs_self _).trans h1,(le_abs_self _).trans h2⟩

private theorem common_component_fixed_stress (O : CommonObstacle hn p pair s) {t : ℝ}
    (ht : 0 < t) (htU : t ≤ O.ε^2/32) :
    ∀ᵐ x ∂weighted ρ, obstacleStressExpression O.b p pair O.u x ≤
      O.weight x/(400*t)+t^3*(4*1600^3*(O.ε⁻¹)^4)*(commonFixedHeatAverage O x)^4-
        (3/4)*obstacleRelativeEnergy O.b p A O.u x := by
  let V := weightedH2Value p
  let L := weightedH2L p A pair.2.1.continuous
  let F := V (intrinsicHeatAverageGraph hn p pair (O.ε^2) O.q)
  let H := commonFixedHeatAverage O
  have hY : obstacleY p pair O.ε O.u = V O.u + O.ε • L O.u := rfl
  filter_upwards [O.obstacle_eq,common_component_fixed_heat_bounds O ht htU,
    Lp.coeFn_add (V O.u) (O.ε • L O.u), Lp.coeFn_smul O.ε (L O.u)]
    with x hu hF hadd hsmul
  have hRes : obstacleY p pair O.ε O.u x-F x ≤ 0 := (le_max_left _ _).trans_eq hu
  rw [hY,hadd,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul] at hRes
  let z := max (V O.u x-O.b) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hL : (4*z^3)*(L O.u x) ≤ (4*z^3)*(O.ε⁻¹*H x) := by
    by_cases hx : O.b < V O.u x
    · have hu₀ : 0 ≤ V O.u x := O.b_nonneg.trans hx.le
      have h := hF.2.1
      change F x ≤ H x at h
      have hLe : O.ε*L O.u x ≤ H x := by linarith only [hRes,hu₀,h]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ O.ε_pos).mpr
      linarith only [hLe]
    · have he : z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))
      simp [he]
  have hA := common_quartic_heat_absorption hz (show 0 ≤ H x from hF.1) ht (inv_nonneg.mpr O.ε_pos.le)
  have h := hL.trans hA
  unfold obstacleStressExpression CommonObstacle.weight obstacleRelativeEnergy
  rw [obstacleWeightedGrad_score]
  change _ ≤ z^4/(400*t)+t^3*(4*1600^3*(O.ε⁻¹)^4)*H x^4-(3/4)*(16*z^2*_)
  linarith only [h]

set_option maxHeartbeats 2500000 in
/-- The common weak stress bound uses a single fixed fourth-power
forcing, exactly the heat average of each absolute input on its own
positive time interval. Its size is paid by the same correction. -/
theorem actual_common_fixed_fourth_M5 (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : t ∈ Ioc 0 X.U) :
    (∀ᵐ x ∂weighted ρ, commonStressSource X x ≤ X.weight x/(400*t)+
      t^3*commonFixedFourth X x-(3/4)*commonRelativeStrain X x) ∧
    (∀ᵐ x ∂weighted ρ, t^4*commonFixedFourth X x ≤ X.correction t x) := by
  let E i := obstacleRelativeEnergy (X.component i).b p A (X.component i).u
  have h1 (i : ι) (hi : i ∈ X.indices) := common_component_fixed_stress (X.component i) ht.1
    (ht.2.trans (X.within_times i hi))
  have h2 (i : ι) (hi : i ∈ X.indices) := common_component_fixed_heat_bounds (X.component i) ht.1
    (ht.2.trans (X.within_times i hi))
  have hA₁ := (eventually_all_finset X.indices).mpr h1
  have hA₂ := (eventually_all_finset X.indices).mpr h2
  constructor
  · filter_upwards [hA₁,pair.2.2.1.2.1] with x hx hx'
    have hA := (pair.2.2.2 x hx').2.1
    let W i := (X.component i).weight x
    let d i := obstacleWeightedGrad (X.component i).b p (X.component i).u x
    have hZero (i : ι) (_hi : i ∈ X.indices) (hz : W i = 0) : d i = 0 := by
      change (max (weightedH2Value p (X.component i).u x-(X.component i).b) 0)^4 = 0 at hz
      have he := (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp hz
      simp [d,obstacleWeightedGrad,he]
    have hRel := stress_fisher_sum (A x) hA.2.1 hA.2.2.1 X.indices X.c W d
      (fun i hi => (X.positive i hi).le) (fun _ _ => obstacleWeight_nonneg _ _ _) hZero
    change commonRelativeStrain X x ≤ ∑ i ∈ X.indices,X.c i*E i x at hRel
    have hS := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (X.positive i hi).le
    unfold commonStressSource
    apply hS.trans
    refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hRel (by norm_num)) _)
    apply le_of_eq
    change _ = ((∑ i ∈ X.indices,X.c i*W i)/(400*t)+t^3*commonFixedFourth X x)-
      (3/4)*(∑ i ∈ X.indices,X.c i*E i x)
    unfold commonFixedFourth
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold W E
    ring
  · filter_upwards [hA₂] with x hx
    unfold commonFixedFourth CommonPhysicalSources.correction
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    let O := X.component i
    let H := commonFixedHeatAverage O x
    let G := weightedH2Value p (O.auxiliary t) x
    have hH : 0 ≤ H := (hx i hi).1
    have hHG : H ≤ Real.exp 2*G := (hx i hi).2.2
    have hG : 0 ≤ G := nonneg_of_mul_nonneg_right (hH.trans hHG) (Real.exp_pos 2)
    have hPow := pow_le_pow_left₀ hH hHG 4
    let C' := 4*1600^3*(O.ε⁻¹)^4
    have hC' : 0 ≤ C' := by unfold C'; positivity
    have hp := mul_le_mul_of_nonneg_left hPow (mul_nonneg (X.positive i hi).le (mul_nonneg (pow_nonneg ht.1.le 4) hC'))
    refine le_trans (by change t^4*(X.c i*(C'*H^4)) ≤ X.c i*(t^4*C')*H^4; ring_nf; exact le_rfl) hp |>.trans_eq ?_
    unfold auxiliaryQuartic obstacleWeight
    change X.c i*(t^4*C')*(Real.exp 2*G)^4 = X.c i*(commonAuxiliaryCorrectionCoeff O.ε*t^4*(max (G-0) 0)^4)
    rw [sub_zero,max_eq_left hG]
    unfold C' commonAuxiliaryCorrectionCoeff
    simp only [div_eq_mul_inv]
    ring

end YauGap.Geometry
