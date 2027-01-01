module

public import Gap.Recovery.AnnulusDerivativeIdentity
public import Gap.Recovery.AnnulusAngularMass
public import Gap.Angular.SampledWedgeEnergy
public import Gap.Core.Transfer.Directions

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving Transfer InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

theorem sampled_annulus_projection (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {w : Amb n} (hw : ⟪w,x⟫_ℝ = 0) {A : End n}
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (ν : ι → Amb n)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪ν i,x⟫_ℝ = 0) (hP : ∑ i,p i = 1)
    (hB : (∑ i,p i • rankOne ℝ (ν i) (ν i)) = proj x-A) :
    (∑ i,p i*‖lineComplement (sphereBivector n x (ν i)) (sphereBivector n x w)‖^2) =
      ⟪w,A w⟫_ℝ := by
  let J := bivectorBilinear n (unitPoint x)
  have hJ (z : Amb n) : J z = sphereBivector n x z := rfl
  have he (i : ι) : ‖lineComplement (J (ν i)) (J w)‖^2 =
      ‖w-(rankOne ℝ (ν i) (ν i)) w‖^2 := by
    have hInner : ⟪J (ν i),J w⟫_ℝ = ⟪ν i,w⟫_ℝ := by
      rw [hJ,hJ,sphereBivector,sphereBivector,inner_bivector_bivector,
        real_inner_self_eq_norm_sq,show (Real.sqrt (n:ℝ))⁻¹ • x = unitPoint x from rfl,
        unitPoint_norm hn hx,one_pow,one_mul]
      have hxx : ⟪x,w⟫_ℝ = 0 := (real_inner_comm _ _).trans hw
      rw [unitPoint_perp hxx,zero_mul,sub_zero]
    have hEq : lineComplement (J (ν i)) (J w) = J (w-(rankOne ℝ (ν i) (ν i)) w) := by
      rw [lineComplement_apply,hInner,rankOne_apply,map_sub,map_smul]
    have hT : ⟪w-(rankOne ℝ (ν i) (ν i)) w,x⟫_ℝ = 0 := by
      rw [rankOne_apply,inner_sub_left,real_inner_smul_left,hw,(hν i).2,mul_zero,sub_zero]
    exact congrArg (fun v : AnnulusBivector n => ‖v‖^2) hEq |>.trans
      (sphereBivector_norm_sq_tangent hn hx hT)
  simp_rw [← hJ,he]
  exact projected_sampled_normal_energy p ν (fun i => (hν i).1) hP w A hw hB

theorem annulusAngleDensity_continuousOn_time (hn : 0 < n) {ρ V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hV : Continuous V)
    {η : AnnulusBivector n} {a b : ℝ} (ha : 0 < a) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ContinuousOn (fun t => annulusAngleDensity (weighted ρ) A V η t x) (Icc a b) := by
  let F := fun g : TensorRotationGroup n => (ρ*V) ((g : End n) x)*projectedLineGap n A η ((g : End n) x)
  have hc : Continuous (fun g : TensorRotationGroup n => (g : End n) x) :=
    continuous_subtypeVal.clm_apply continuous_const
  have hF : Continuous F := (((h.1.continuous.mul hV).comp hc).mul
    ((continuous_projectedLineGap h.2.1.continuous η).comp hc))
  refine (tensorHeatLaw_integral_continuous hn hF).continuousOn.congr ?_
  intro t ht
  exact projected_annulusAngleDensity_eq_rotation hn h hV (ha.trans_le ht.1) hx

set_option maxHeartbeats 650000 in
/-- Pointwise comparison of the true annulus gradient with its transported
derivative and the integrated exterior and normal-score rows. -/
theorem actual_annulus_pointwise_budget (hn : 0 < n) {ρ V e p : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V) (he : ContDiff ℝ ∞ e) (hp : ContDiff ℝ ∞ p)
    {l C : ℝ} (hl : 0 < l) (hC : 0 ≤ C)
    (hVpos : ∀ᵐ y ∂weighted ρ, 0 ≤ V y)
    (hpBound : ∀ᵐ y ∂weighted ρ, p y ^ 2 ≤ C^2 * e y ^ 2 * V y)
    (x : UnitRound n) :
    let x₀ := radial n x
    let Z := chargeAnnulusPrimitive n l ρ p
    let R := chargeCurrent ρ A p
    let T := ∫ t in l/2..l, fixedSpaceHeat n t (killingCurrent R) x₀
    let Q := ∫ t in l/2..l, ∫ y,normalScoreEnergy n A x₀ t y*e y^2 ∂weighted ρ
    ⟪gradS Z x₀,A x₀ (gradS Z x₀)⟫_ℝ ≤
      2*‖T‖^2+2*C^2*annulusExteriorRowMass hn ρ V A l x*Q := by
  obtain ⟨w,ν,_,hν,hw,hMass,hMom⟩ := smoothPair_normal_sampling_unitSphere hn h
  let x₀ := radial n x
  let Z := chargeAnnulusPrimitive n l ρ p
  let R := chargeCurrent ρ A p
  let T := ∫ t in l/2..l, fixedSpaceHeat n t (killingCurrent R) x₀
  let S := fun t => normalScoreVector n (weighted ρ) A p t x₀
  let Q := ∫ t in l/2..l, ∫ y, normalScoreEnergy n A x₀ t y*e y^2 ∂weighted ρ
  let η := fun i => sphereBivector n x₀ (ν x i)
  let D := fun i t => annulusAngleDensity (weighted ρ) A V (η i) t x₀
  let H := annulusExteriorRowMass hn ρ V A l x
  have hx : ‖x₀‖ = Real.sqrt n := norm_radial x
  have hpT (i : Fin (n+2)) : ⟪ν x i,x₀⟫_ℝ = 0 := by
    change ⟪ν x i, Real.sqrt (n:ℝ) • x.1⟫_ℝ = 0
    rw [real_inner_smul_right,real_inner_comm x.1 (ν x i),(hν x i).2,mul_zero]
  have hη (i : Fin (n+2)) : ‖η i‖ = 1 :=
    norm_sphereBivector hn hx (hν x i).1 ((real_inner_comm _ _).trans (hpT i))
  have hη' (i : Fin (n+2)) : η i = bivector x.1 (ν x i) := by
    change bivector ((Real.sqrt (n:ℝ))⁻¹ • (Real.sqrt (n:ℝ) • x.1)) (ν x i) = _
    rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne',one_smul]
  obtain ⟨hSplit,hSI⟩ := actual_annulus_Killing_split hn h hp hl x₀
  have hProj := sampled_annulus_projection hn hx (proj_tangent hn hx (gradient Z x₀))
    (w x) (ν x) (fun i => ⟨(hν x i).1,hpT i⟩) (hMass x) (hMom x)
  have hDsum : (∑ i,w x i*(∫ t in l/2..l,D i t)) = H := by
    have hi (i : Fin (n+2)) : IntervalIntegrable (fun t => w x i*D i t) volume (l/2) l := by
      have hc : ContinuousOn (D i) (Icc (l/2) l) :=
        annulusAngleDensity_continuousOn_time hn h hV.continuous (half_pos hl) hx
      exact (hc.const_mul (w x i)).intervalIntegrable_of_Icc (by linarith)
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    unfold H annulusExteriorRowMass
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show l/2 ≤ l by linarith)] at ht
    simp_rw [D,hη']
    exact projected_annulusAngleDensity_average hn h hV.continuous w ν hMass hMom
      ((half_pos hl).trans_le ht.1) x
  have hI (i : Fin (n+2)) :
      ‖lineComplement (η i) (sphereBivector n x₀ (gradS Z x₀))‖^2 ≤
        2*‖T‖^2+2*C^2*(∫ t in l/2..l,D i t)*Q := by
    have hS := actual_annulus_projected_score_integral hn h hV.continuous he hp.continuous
      hl hC hx (hη i) hVpos hpBound
    let P := lineComplement (η i)
    let N := ∫ t in l/2..l,S t
    have hN : ‖P N‖^2 ≤ C^2*(∫ t in l/2..l,D i t)*Q := by
      unfold N
      rw [← P.intervalIntegral_comp_comm hSI]
      exact hS
    have hDlt : ‖P T‖ ≤ ‖T‖ := norm_lineComplement_le (hη i) T
    have hDsq := pow_le_pow_left₀ (norm_nonneg _) hDlt 2
    change ‖P (sphereBivector n x₀ (gradS Z x₀))‖^2 ≤ _
    change sphereBivector n x₀ (gradS Z x₀) = T+N at hSplit
    rw [hSplit,map_add]
    have hTri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P T) (P N)) 2
    refine hTri.trans ?_
    nlinarith [sq_nonneg (‖P T‖-‖P N‖)]
  change ⟪gradS Z x₀,A x₀ (gradS Z x₀)⟫_ℝ ≤ _
  change (∑ i,w x i*‖lineComplement (η i) (sphereBivector n x₀ (gradS Z x₀))‖^2) =
    ⟪gradS Z x₀,A x₀ (gradS Z x₀)⟫_ℝ at hProj
  rw [← hProj]
  change (∑ i,w x i*‖lineComplement (η i) (sphereBivector n x₀ (gradS Z x₀))‖^2) ≤ _
  calc
    _ ≤ ∑ i,w x i*(2*‖T‖^2+2*C^2*(∫ t in l/2..l,D i t)*Q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hI i) (hw x i)
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hMass,one_mul]
      have he (i : Fin (n+2)) : w x i * (2*C^2*(∫ t in l/2..l,D i t)*Q) =
          (2*C^2*Q)*(w x i*(∫ t in l/2..l,D i t)) := by ring
      simp_rw [he]
      rw [← Finset.mul_sum,hDsum]
      ring

end YauGap.Recovery
