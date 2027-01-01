module

public import Gap.Angular.W20LogIntegration
public import Gap.Angular.ActualAngularCutoffBridge
public import Gap.Angular.ActualW20InitialReal
public import Gap.Angular.ActualW20CurvatureReal
public import Gap.Angular.ActualW16ProfileAbsorption
public import Gap.Angular.W16SquareRootBudget
public import Gap.Angular.ActualTimeEnergyFubini
public import Gap.Moving.W16InitialEnergyBudget
public import Gap.Moving.ActualTimeEnergySplit
public import Gap.Moving.PhysicalBandMeasure

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Heat YauGap.Recovery YauGap.Comparison YauGap.Selection YauGap.Endpoint

/-- Weighted mixed terms of the actual moving identity with the
original retained cutoff. -/
def actualW20Mixed {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (s : ℝ) (v : ℝ → Amb n → ℝ) (c C : ℝ)
    (W : Amb n → ℝ) (dW : Amb n → Amb n) (F : ℝ → Amb n → ℝ) (t : ℝ) : ℝ :=
  let χ := sharpHighMovingCutoff s t (v t)
  let G := W*F t
  let H x := (1-χ x)*W x
  let dG x := F t x • dW x+W x • actualProfileGradient c C s v t x
  let dH x := (1-χ x) • dW x+W x • (-gradS χ x)
  (∫ x,⟪dG x,A x (stressHeatPrimitiveGradient (weighted ρ) H t (cutoffTime t) x)⟫_ℝ ∂weighted ρ)+
    (∫ x,⟪dH x,A x (stressHeatPrimitiveGradient (weighted ρ) G t (cutoffTime t) x)⟫_ℝ ∂weighted ρ)

/-- The signed profile contribution in the original time identity. -/
def actualW20Profile {n : ℕ} {A : Amb n → End n} (σ : Measure (Amb n))
    (s : ℝ) (v : ℝ → Amb n → ℝ) (c C : ℝ) (t : ℝ) : ℝ :=
  ∫ x,(deriv (actualCentralProfile c C) (scalePrimitive v t x/s)/s)*movingPrimitiveEnergy A v t x ∂σ

set_option maxHeartbeats 2400000 in
/-- Physical full angular budget from W20 once its two mixed terms
have been compared with the corresponding signed profile term. -/
theorem actual_W20_full_log_bound {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ P₀ P₁ : ℝ, 0 < P₀ ∧ 0 < P₁ ∧
      ∀ {n : ℕ} (hn₂ : 2 ≤ n) {ρ W : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {pair : SmoothPair ρ A} {s T : ℝ}
      (B : Band hn pair s ε b M (c/768) (768*C) T)
      (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
      (hsmall : (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1)
      (hshort : (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1)
      (hSmall₂ : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
      (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (768*C) ≤ 3*(-Real.log T))
      {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
      (hF : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
        F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
      (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
      (hLaw : raw (ρ*W) = B.law)
      {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
      (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
      (y : RoundDomain n) (hEq : weightedH2Value B.p B.q = weightedH2X B.p pair.1.continuous s y)
      (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X B.p pair.1.continuous s B.q x| ≤ M)
      (hK : ⟪weightedH2Value B.p y,weightedH2L B.p A pair.2.1.continuous y⟫_ℝ +
        ⟪weightedH2Value B.p B.q,weightedH2L B.p A pair.2.1.continuous B.q⟫_ℝ ≤ K)
      (hy : s*‖roundH2Gradient y‖^2 ≤ K)
      {ι : Type*} [Fintype ι]
      (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
      (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
      (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
      (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
      (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val),
      let O := Iic (Real.log T)
      let μ := volume.restrict O
      let σ := physicalBandLaw B
      let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
      let Ā := ∫ p : ℝ × PhysicalSphere n,(timeComponentValues (weighted ρ) A W₀ B.scale
        (actualCentralProfile c C) s r ν (Real.exp p.1) p.2).1 ∂μ.prod σ
      let U w := actualW20Mixed (A := A) (ρ := ρ) s B.scale c C W (obstacleWeightedGrad b B.p B.u) F (Real.exp w)
      let V w := actualW20Profile (A := A) B.law s B.scale c C (Real.exp w)
      let I w := ∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (z*Real.exp w)
        ((W*F (Real.exp w)) ∘ radial n) (W ∘ radial n)
      ∀ {M₀ M₁ : ℝ}, 0 ≤ Ā → Integrable U μ → Integrable V μ →
        (∫ w,V w ∂μ)-(∫ w,U w ∂μ) ≤ M₀*s*K+M₁*Real.sqrt (s*K)*Real.sqrt (s*K+Ā) →
        (∫ w,I w ∂μ)+(∫ w,V w ∂μ) ≤
          (P₀+M₀)*s*K+(P₁+M₁)*Real.sqrt (s*K)*Real.sqrt (s*K+Ā) := by
  obtain ⟨C₀,hC₀,hW16⟩ := actual_single_W16 hε hε₁ hb hM hc hcC
  obtain ⟨Cᵢ,hCᵢ,hAbsorb⟩ := actual_W16_profile_absorption hc hcC
  let Cₑ := 2+144*M^2+b⁻¹^2*M^4
  let Ccut := angularCutoffNearCoeff (768*C)+angularCutoffFarCoeff (768*C)
  let Cinit := M^6*movingBandResidence (c/768) (768*C)
  let Ccurv := (96/94:ℝ)*bandLogTimeConstant (c/768) (768*C)
  let P₀ := |Ccut| *M^2+|Cinit| + |Ccurv| *M^2+1
  let P₁ := C₀*(1+Cₑ+M^2+Cᵢ)
  have hCₑ : 0 ≤ Cₑ := by unfold Cₑ; positivity
  refine ⟨P₀,P₁,by unfold P₀; positivity,by unfold P₁; positivity,?_⟩
  intro n hn₂ ρ W A hn pair s T B hT₁ hCut hsmall hshort hSmall₂ hN hLog F m hF hW hWL hLaw K hqK hE
    y hEq hXq hK hy ι _ r ν hrm hνm hr hν hB
  intro O μ σ W₀ Ā U V I M₀ M₁ hA hU hV hMixed
  let H t x := (1-sharpHighMovingCutoff s t (B.scale t) x)*W x
  let I' w := ∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*Real.exp w) (cutoffTime (Real.exp w)))
    ((W*F (Real.exp w)) ∘ radial n) (H (Real.exp w) ∘ radial n)
  let Iinit w := RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) (H (Real.exp w) ∘ radial n)
  let Icurv w := ∫ l in Ioo 0 (cutoffTime (Real.exp w)),timeKernel (Real.exp w) l*
    actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H (Real.exp w))
  let dH w x := actualProfileGradient c C s B.scale (Real.exp w) x
  let E w := ∫ x in centralBand (c/1536) (1536*C) s B.scale (Real.exp w),
    W₀ x*⟪A x (dH w x),dH w x⟫_ℝ ∂weighted ρ
  let E₀ := singleMellinEnergy B.p pair s T b M B.u B.q y
  have htU' : 2*cutoffTime T ≤ ε^2/32 := by
    have htC : 0 ≤ cutoffTime T := Real.rpow_nonneg B.hT.le _
    linarith only [htC,hCut]
  have hwi : Integrable W (weighted ρ) := by
    let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    obtain ⟨K₀,hK₀⟩ := hW.bdd
    exact Integrable.of_bound hW.meas.aestronglyMeasurable K₀
      (pair.2.2.1.2.1.mono fun x hx => hK₀ x hx)
  have hWM := (actual_obstacle_mass_budget hn B.p pair B.hs hε hb.le hM B.u B.q B.hq hqK B.hu hE).2.1
  have hMass : ((raw (ρ*W)) univ).toReal ≤ M^2*K := by
    rw [raw_mul (rho_charge B.p pair) hW.meas,show raw ρ = weighted ρ from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi (pair.2.2.1.2.1.mono hW.pos),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (pair.2.2.1.2.1.mono hW.pos)),integral_congr_ae hWL]
    exact hWM
  have hK₀ := (sq_nonneg ‖weightedH2Value B.p B.q‖).trans hqK
  have hSk := mul_nonneg B.hs.le hK₀
  obtain ⟨F₃,F₁,hF₃m,hF₁m,hFpair,_,_,hDualInt,hDualBound⟩ :=
    hW16 hn hn₂ B.p pair B.hs B.u B.q y B.hq hXq B.hq₀ B.hu hEq B.hT hT₁ B.hTU hCut hsmall hshort
  let D₃ w := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z w
  let D₁ w := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z w
  have hEqO : {w : ℝ | Real.exp w ≤ T} = O := Set.ext fun _ => (Real.le_log_iff_exp_le B.hT).symm
  rw [hEqO] at hDualInt hDualBound
  change Integrable (fun w => |D₃ w| + |D₁ w|) μ at hDualInt
  change (∫ w,|D₃ w| + |D₁ w| ∂μ) ≤ C₀*Real.sqrt (E₀+s*(∫ x,W₀ x ∂weighted ρ))*
    Real.sqrt (E₀+s*∫ w,E w ∂μ) at hDualBound
  have hDMeas (F : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry F)) :
      Measurable (fun w => ∫ z in Ioi (1:ℝ),(96/z^97)*F z w) := by
    have h : Measurable (fun z : ℝ × ℝ => (96/z.1^97)*F z.1 z.2) :=
      (measurable_const.div (measurable_fst.pow_const 97)).mul hf
    exact (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi (1:ℝ)))).measurable
  have D₃i : Integrable D₃ μ := hDualInt.mono' (hDMeas F₃ hF₃m).aestronglyMeasurable
    (ae_of_all _ fun w => le_add_of_nonneg_right (abs_nonneg (D₁ w)))
  have D₁i : Integrable D₁ μ := hDualInt.mono' (hDMeas F₁ hF₁m).aestronglyMeasurable
    (ae_of_all _ fun w => le_add_of_nonneg_left (abs_nonneg (D₃ w)))
  have hE₀ : E₀ ≤ Cₑ*(s*K) := (actual_W16_initial_energy_budget hn B.p pair B.hs hε hb.le hM hT₁ B.u B.q y B.hq hEq
    hqK hE hK hy B.hu).trans_eq (by unfold Cₑ; ring)
  have hEm : s*(∫ x,W₀ x ∂weighted ρ) ≤ M^2*(s*K) :=
    (mul_le_mul_of_nonneg_left hWM B.hs.le).trans_eq (by ring)
  have hEf : s*(∫ w,E w ∂μ) ≤ Cᵢ*Ā := by
    have he := hAbsorb B hT₁ hCut hSmall₂ r ν hrm hνm hr hν hB
    rw [hEqO] at he
    have hEF := actual_time_energy_fubini B hc hcC hT₁ r ν hrm hνm hr hν
    unfold Ā
    rw [hEF]
    exact he
  have hDualCost : (∫ w,|D₃ w| + |D₁ w| ∂μ) ≤ P₁*Real.sqrt (s*K)*Real.sqrt (s*K+Ā) := by
    have he := w16_square_root_budget hSk hA hCₑ (sq_nonneg M) hCᵢ.le hE₀ hEm hEf
    have he' : C₀*((1+Cₑ+M^2+Cᵢ)*Real.sqrt (s*K)*Real.sqrt (s*K+Ā)) =
        P₁*Real.sqrt (s*K)*Real.sqrt (s*K+Ā) := by unfold P₁; ring
    have he₀ := (mul_le_mul_of_nonneg_left he hC₀.le).trans_eq he'
    exact hDualBound.trans (by simpa only [mul_assoc] using he₀)
  obtain ⟨_,_,hFCap⟩ := actual_angular_cutoff_log_bridge B hc hcC hT₁ htU' hN hLog m hF hW hWL hLaw hqK hE
  obtain ⟨hInitI,hInitB⟩ := actual_W20_initial_real B zero_le_one hW hWL m hqK y hEq hK
  obtain ⟨hCurvI,hCurvB⟩ := actual_W20_curvature_real B zero_le_one hW hLaw m
  have hBw (w : ℝ) (hw : w ∈ O) : Real.exp w ≤ T := (Real.le_log_iff_exp_le B.hT).mp hw
  have hId : ∀ᵐ w ∂μ, I' w = Iinit w+(1/2)*D₃ w+D₁ w-U w+Icurv w := by
    filter_upwards [ae_restrict_mem (s := O) measurableSet_Iic] with w hw
    have he := actual_single_signed_pareto_W20 B m hF hW hWL hqK hE (hBw w hw)
      (F₃ := F₃) (F₁ := F₁) (hFpair w (hBw w hw))
    unfold U actualW20Mixed
    linarith only [he]
  have hFCap' : (∫ w,I w ∂μ) ≤ (∫ w,I' w ∂μ)+(|Ccut| *M^2)*(s*K) := by
    refine hFCap.trans (add_le_add_right ?_ _)
    have h₁ : T^7/7 ≤ 1 := by
      have h := pow_le_one₀ B.hT.le hT₁ (n := 7)
      linarith only [h]
    have h₂ : Ccut*s*(M^2*K) ≤ |Ccut| *s*(M^2*K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Ccut) B.hs.le)
        (mul_nonneg (sq_nonneg M) hK₀)
    have h₃ : 0 ≤ |Ccut| *s*(M^2*K) := by have := B.hs; positivity
    have hTail : Ccut*s*(M^2*K)*(T^7/7) ≤ (|Ccut| *M^2)*(s*K) := by
      calc
        _ ≤ |Ccut| *s*(M^2*K)*(T^7/7) := mul_le_mul_of_nonneg_right h₂ (by have := B.hT; positivity)
        _ ≤ |Ccut| *s*(M^2*K) := mul_le_of_le_one_right h₃ h₁
        _ = _ := by ring
    exact hTail
  have hInitCost : (∫ w,Iinit w ∂μ) ≤ |Cinit| *(s*K) := by
    have he : (∫ w,Iinit w ∂μ) ≤ Cinit*(s*K) := by simpa only [Iinit,Icc,one_mul,mul_assoc,Cinit] using hInitB
    exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self Cinit) hSk)
  have hCurvCost : (∫ w,|Icurv w| ∂μ) ≤ (|Ccurv| *M^2)*(s*K) := by
    have he : (∫ w,|Icurv w| ∂μ) ≤ Ccurv*s*((raw (ρ*W)) univ).toReal := by
      simpa only [Icurv,Ccurv,one_mul,mul_assoc] using hCurvB
    calc
      _ ≤ |Ccurv| *s*((raw (ρ*W)) univ).toReal := he.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Ccurv) B.hs.le) ENNReal.toReal_nonneg)
      _ ≤ |Ccurv| *s*(M^2*K) := mul_le_mul_of_nonneg_left hMass (by have := B.hs; positivity)
      _ = _ := by ring
  have hh := angular_log_integral_bound hInitI D₃i D₁i hU hV hCurvI hId hFCap' hInitCost hDualCost hMixed hCurvCost
  exact hh.trans (by unfold P₀; nlinarith only [hSk])

end YauGap.Geometry
