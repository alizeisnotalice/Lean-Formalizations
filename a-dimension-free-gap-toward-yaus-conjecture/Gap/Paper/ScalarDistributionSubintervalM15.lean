module
public import Gap.Paper.ScalarDistributionNativeJet
public import Gap.Selection.RotationTensorSubintervalM15

@[expose] public noncomputable section
namespace YauGap.Components
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

set_option maxHeartbeats 3000000 in
/-- True scalar M15 on every measurable nonnegative subinterval for every supported bounded
distribution, with no regularity of the source beyond its negative norm
and Borel smooth-test pairings. Both output jets are the native scalar H1
jets, extracted via the normalized identity tensor representation. -/
theorem scalarDistribution_subinterval_Borel_M15 {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ a b:ℝ→ℝ,Measurable a→Measurable b→∀ ha:∀r,0≤a r,∀ hb:∀r,0≤b r,(∀r,a r≤b r)→(∀r,b r≤L r)→
    ∀ Y:ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
       F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y r F=0)→
    (∀ F:SmoothScalarFields n,Measurable (fun r=>Y r F))→
    ∀ N:ℝ→ℝ,Integrable (fun r=>(N r)^2) τ→
    (∀ r,Real.exp r≤T→0≤N r)→(∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y r F|≤N r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:(r:ℝ)→tensorSobolevSpace n (L r),
    (∀ r,Real.exp r≤T→∀ W,⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ=Y r (tensorScalarExtract n W)) ∧
    let U r:=tensorDistributionPrimitive hn (hL r) (hb r) (Z r)-tensorDistributionPrimitive hn (hL r) (ha r) (Z r)
    let P r:=tensorScalarNativeJet hn (hL r) (U r)
    let Q r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U r))
    @Measurable ℝ (JetLp n) _ (borel _) Q ∧
    ∃ J:JetLp n,J∈graph n ∧
      Integrable (fun r=>‖P r‖^2) τ ∧
      (∫r,‖P r‖^2∂τ)+‖J‖^2≤C*(∫r,(N r)^2∂τ) ∧
      ∀ W:JetLp n,Integrable (fun r=>⟪Q r,W⟫_ℝ) τ ∧
        ⟪J,W⟫_ℝ=∫r,⟪Q r,W⟫_ℝ∂τ:=by
  obtain ⟨C,hC,hEstimate⟩:=tensorDistribution_subinterval_Borel_M15 hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL a b ham hbm ha hb hab hbL Y hSupp hBorel N hN hN₀ hCost
  have hex (r:ℝ)(hr:Real.exp r≤T):∃ Z:tensorSobolevSpace n (L r),‖Z‖≤N r ∧
      ∀ W:SmoothTensorFields n,⟪Z,tensorSobolevJet n (L r) W⟫_ℝ=Y r (tensorScalarExtract n W):=
    exists_scalarDistribution_lift hn (hL r) (hN₀ r hr) (Y r) (hCost r hr)
  choose Z₀ hZNorm hZ using hex
  let Z(r:ℝ):tensorSobolevSpace n (L r):=if hr:Real.exp r≤T then Z₀ r hr else 0
  have hZ' (r:ℝ)(hr:Real.exp r≤T):Z r=Z₀ r hr:=dif_pos hr
  refine ⟨Z,?_,?_⟩
  · intro r hr W
    rw [hZ' r hr,hZ r hr]
  intro U P Q
  have hSupport(r:ℝ)(hr:Real.exp r≤T):TensorDistributionSupported (Z r)
      {x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁}:=by
    rw [hZ' r hr]
    exact scalarDistribution_lift_supported (hZ r hr) (hSupp r hr)
  have hBorel₂ (W:SmoothTensorFields n):Measurable (fun r=>⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ):=by
    have he:(fun r=>⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ)=
      fun r=>if Real.exp r≤T then Y r (tensorScalarExtract n W) else 0:=by
      funext r
      by_cases hr:Real.exp r≤T
      · rw [hZ' r hr,hZ r hr,if_pos hr]
      · simp [Z,hr]
    rw [he]
    exact Measurable.ite (measurableSet_le Real.measurable_exp measurable_const) (hBorel _) measurable_const
  have hZCost(r:ℝ)(hr:Real.exp r≤T):‖Z r‖≤N r:=by rw [hZ' r hr];exact hZNorm r hr
  let A := tensorSobolevSpace n 1
  let B := Lp (ValueJet n) 2 (round n)
  let : SecondCountableTopology (Lp (TensorValueJet n) 2 (round n)) := roundLp_two_secondCountable n (TensorValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI : SecondCountableTopology B := roundLp_two_secondCountable n (ValueJet n)
  let X r := tensorRescale n (hL r) (U r)
  have hLm : Measurable L := measurable_const.mul Real.measurable_exp
  have hX : Measurable X := by
    have hA := tensorPrimitive_rescaled_borel hn ham ha hL Z hBorel₂
    have hB := tensorPrimitive_rescaled_borel hn hbm hb hL Z hBorel₂
    have hm : Measurable (fun u:A×A=>u.1-u.2):=(continuous_fst.sub continuous_snd).measurable
    convert hm.comp (hB.prodMk hA) using 1
    funext r
    exact map_sub (tensorRescale n (hL r)) _ _
  let R := tensorScalarNativeJet hn zero_lt_one
  have hQ : Measurable Q := R.continuous.measurable.comp hX
  refine ⟨hQ,?_⟩
  obtain ⟨J₃,hI,hE,hTest⟩ := hEstimate n hn V T hT hT₁ h hh hh₁ hLim a b ham hbm ha hb hab hbL Z hSupport hBorel₂ N hN hZCost
  let J := R J₃
  have hP : Measurable P := by
    have he : P = (fun r => scaleFirstSquare (Real.sqrt (L r)⁻¹) (Q r)) :=
      funext (fun r => tensorScalarNativeJet_unscale hn (hL r) (U r))
    rw [he]
    exact scaleFirstSquare_measurable (Real.continuous_sqrt.measurable.comp hLm.inv) hQ
  have hnP (r : ℝ) : ‖P r‖^2 ≤ 1*‖U r‖^2 := by
    have hb := ((tensorScalarNativeJet hn (hL r)).le_opNorm (U r)).trans
      (mul_le_mul_of_nonneg_right (tensorScalarNativeJet_norm hn (hL r)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
  have hIP : Integrable (fun r => ‖P r‖^2) τ :=
    (hI.const_mul 1).mono' (hP.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun r => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hnP r))
  have hnJ : ‖J‖^2 ≤ 1*‖J₃‖^2 := by
    have hb := (R.le_opNorm J₃).trans
      (mul_le_mul_of_nonneg_right (tensorScalarNativeJet_norm hn zero_lt_one) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
  have hE' : (∫ r,‖P r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) := by
    have hv := (integral_mono hIP (hI.const_mul 1) hnP).trans_eq (integral_const_mul _ _)
    calc
      _ ≤ 1*(∫ r,‖U r‖^2 ∂τ)+1*‖J₃‖^2 := add_le_add hv hnJ
      _ = 1*((∫ r,‖U r‖^2 ∂τ)+‖J₃‖^2) := by ring
      _ ≤ C*(∫ r,(N r)^2 ∂τ) := by
        simpa only [one_mul] using hE
  refine ⟨J,tensorScalarNativeJet_graph hn J₃,hIP,hE',?_⟩
  intro W
  let Cw := ContinuousLinearMap.adjoint R W
  have he (r : ℝ) : ⟪Q r,W⟫_ℝ = ⟪(X r).val,Cw.val⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right R (X r) W).symm
  have hj : ⟪J,W⟫_ℝ = ⟪J₃.val,Cw.val⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right R J₃ W).symm
  have hw := hTest Cw.val
  exact ⟨by simp_rw [he]; exact hw.1,by simp_rw [he,hj]; exact hw.2⟩

end YauGap.Components
