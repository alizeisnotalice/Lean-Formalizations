module
public import Gap.Moving.ActualW20MixedReceiver
public import Gap.Moving.ActualW3Absorb
public import Gap.Moving.ActualCentralAngleBound
public import Gap.Angular.ActualW20LogBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

set_option maxHeartbeats 5000000 in
/-- The full single positive-weight estimate (W3). Its constant precedes
the dimension, scale, stress density, and all weak data. -/
theorem actual_W3 {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ A₀ > 0, ∀ {n : ℕ} (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {pair : SmoothPair ρ A} {s T : ℝ} (B : Band hn pair s ε b M (c/768) (768*C) T)
      (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
      (hsmall : (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1)
      (hshort : (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1)
      (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
      (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (768*C) ≤ 3*(-Real.log T))
      {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
      (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
      (y : RoundDomain n) (hEq : weightedH2Value B.p B.q = weightedH2X B.p pair.1.continuous s y)
      (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X B.p pair.1.continuous s B.q x| ≤ M)
      (hK : ⟪weightedH2Value B.p y,weightedH2L B.p A pair.2.1.continuous y⟫_ℝ +
        ⟪weightedH2Value B.p B.q,weightedH2L B.p A pair.2.1.continuous B.q⟫_ℝ ≤ K)
      (hy : s*‖roundH2Gradient y‖^2 ≤ K),
      let Ω t := centralBand c C s B.scale t
      let Q w x := (movingPrimitiveEnergy A B.scale (Real.exp w) x+
        ⟪A x (gradS (B.scale (Real.exp w)) x),gradS (B.scale (Real.exp w)) x⟫_ℝ)/s
      ∃ W : Amb n → ℝ, Charge W ∧
        W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u) ∧
        raw (ρ*W) = B.law ∧
        let I p := RoundNormal.angularI n hn ρ A (p.2*Real.exp p.1)
          (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
        let J p := RoundNormal.angularIHat n hn ρ A (p.2*Real.exp p.1)
          (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
        (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal (Q w x) ∂B.law.restrict (Ω (Real.exp w)))+
          Comparison.average T (fun p => ENNReal.ofReal (I p))+
          Comparison.average T (fun p => ENNReal.ofReal (J p)) ≤ ENNReal.ofReal (A₀*s*K) := by
  have hC := hc.trans_le hcc
  obtain ⟨M₀,M₁,hM₀,hM₁,hMixed⟩ := actual_W20_mixed_receiver hε hM hc hcc
  obtain ⟨P₀,P₁,hP₀,hP₁,hW20⟩ := actual_W20_full_log_bound hε hε₁ hb hM hc hcc
  let C₀ := 768*C
  let c₀ := c/768
  let X := auxiliaryCorrectionCoeff ε
  let Q := (24*C₀*Real.exp 1935000)*M^2
  let A₇ := ENNReal.ofReal (3*C₀*96^2*48*(Q*(1+X*(ε^2/32)^4)/96)/7)
  let A₃ := ENNReal.ofReal (3*C₀*96^2*10*(Q*X/92)/3)
  let Aₑ := ENNReal.ofReal (3*C₀*(96/94:ℝ)*bandLogTimeConstant c₀ C₀*(144*M^2))
  let Aerr := (A₇+A₃+Aₑ).toReal
  let e := (8/c₀)*Aerr
  let S₀ := 2*(24*C₀*Real.exp 1935000)*M^2
  let R₀ := constant (1/6400) 1 c₀ C₀ M
  let V₀ := constant 1 1 c₀ C₀ M
  let L := 3200*(e+R₀+(P₀+M₀)+(P₁+M₁)+1600*(P₁+M₁)^2)
  let A₀ := (1+97*C)*L+3*(L+S₀)+V₀+1
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hcC₀ : c₀ ≤ C₀ := by unfold c₀ C₀; linarith only [hc,hC,hcc]
  have hS₀ : 0 ≤ S₀ := by unfold S₀ C₀; positivity
  have hR₀ : 0 ≤ R₀ := by
    unfold R₀ constant
    exact mul_nonneg (mul_nonneg (by norm_num) (budget_nonneg (by norm_num) (by norm_num) hc₀ hcC₀)) (sq_nonneg _)
  have hV₀ : 0 ≤ V₀ := by
    unfold V₀ constant
    exact mul_nonneg (mul_nonneg (by norm_num) (budget_nonneg (by norm_num) (by norm_num) hc₀ hcC₀)) (sq_nonneg _)
  have he : 0 ≤ e := mul_nonneg (div_nonneg (by norm_num) hc₀.le) ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨A₀,by unfold A₀; positivity,?_⟩
  intro n hn₂ ρ A hn pair s T B hT₁ hCut hsmall hshort hSmall hN hLog K hqK hE y hEq hXq hK hy
  intro Ω qGrad
  have hK₀ := (sq_nonneg ‖weightedH2Value B.p B.q‖).trans hqK
  have hSk := mul_nonneg B.hs.le hK₀
  obtain ⟨W,hW,hWL,hLaw⟩ := B.exists_density
  refine ⟨W,hW,hWL,hLaw,?_⟩
  obtain ⟨F,m,hFh⟩ := actual_profile_moving_mask B hc hcc
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
    (hFh t ht x hx).1
  have hF₁ (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
    (hFh t ht x hx).2
  obtain ⟨r,ν,hm,hNormals,hErr⟩ := actual_sampled_time_error hn B.p pair B.hs hε B.hb hM B.u B.q B.hq hqK B.hq₀ B.hu hE
    B.hc B.hcc B.hT hT₁ B.hTU hCut B.hsmall hSmall
  -- Unpack the unique shared law before any use of either angle.
  have hrm (i : Fin (n+2)) := (hm i).1
  have hνm (i : Fin (n+2)) := (hm i).2
  have hr (x : PhysicalSphere n) : (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1 :=
    ⟨(hNormals x).1,(hNormals x).2.1⟩
  have hν (x : PhysicalSphere n) := (hNormals x).2.2.1
  have hrB (x : PhysicalSphere n) := (hNormals x).2.2.2
  let σ := physicalBandLaw B
  let μ := volume.restrict (Iic (Real.log T))
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let E := ∫ p : ℝ × PhysicalSphere n,(timeComponentValues τ A W₀ B.scale h s r ν
    (Real.exp p.1) p.2).1 ∂μ.prod σ
  let I w := ∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (z*Real.exp w)
    ((W*F (Real.exp w)) ∘ radial n) (W ∘ radial n)
  let tI := ∫ w,I w ∂μ
  let J t l := RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)
  let g w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)),movingHeatTimeDensity (Real.exp w) l*J (Real.exp w) l
  let tJ := ∫ w,g w ∂μ
  let D w x := (deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
    movingPrimitiveEnergy A B.scale (Real.exp w) x
  let tD := ∫ w,∫ x,D w x ∂B.law ∂μ
  let G := Comparison.average T (fun p => ENNReal.ofReal (J (Real.exp p.1) (p.2*Real.exp p.1)))
  have hAerr : ENNReal.ofReal Aerr = A₇+A₃+Aₑ :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩,ENNReal.ofReal_ne_top⟩)
  have hErra : (∫⁻ w,∫⁻ x,averageTimeIdentityError τ A W₀ B.scale r ν
      (Real.exp w) (cutoffTime (Real.exp w)) x ∂B.law.restrict (B.central (Real.exp w)) ∂μ) ≤
      ENNReal.ofReal (Aerr*s^2*K) := by
    have hE' : (∫⁻ w,∫⁻ x,averageTimeIdentityError τ A W₀ B.scale r ν
        (Real.exp w) (cutoffTime (Real.exp w)) x ∂B.law.restrict (B.central (Real.exp w)) ∂μ) ≤
        (A₇+A₃+Aₑ)*ENNReal.ofReal (s^2*K) := hErr
    rw [← hAerr,← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hE'
    simpa only [mul_assoc] using hE'
  obtain ⟨hEa,hgi,hDi,hJle,hU,h19⟩ := actual_time_component_budget B hc hcc hT₁ hCut hSmall r ν
    hrm hνm hr hν hrB hW hWL m hF (show 0 ≤ Aerr*s^2*K by positivity) hErra
  have hDsp : Integrable (fun p : ℝ × PhysicalSphere n => D p.1 p.2.val) (μ.prod σ) :=
    (actual_time_component_log B hc hcc hT₁ hCut hSmall r ν hrm hνm hr hν hrB).2.2.2.1
  obtain ⟨hPi,hQi,hPb⟩ := hMixed B hT₁ hCut hSmall hN hLog hqK hEa hE hW hWL hLaw m hF hDsp hU
  have h20 : tI+tD ≤ (P₀+M₀)*s*K+(P₁+M₁)*Real.sqrt (s*K)*Real.sqrt (s*K+E) := hW20 hn₂ B hT₁ hCut hsmall hshort hSmall hN hLog m hF hW hWL hLaw hqK hE
    y hEq hXq hK hy r ν hrm hνm hr hν hrB hEa (hPi.add hQi) hDi hPb
  have h19' : (1/1600:ℝ)*E ≤ tJ+tD+e*(s*K) := by
    have he' : (8/((c/768)*s))*(Aerr*s^2*K) = e*(s*K) := by
      unfold e c₀
      field_simp [B.hs.ne',hc.ne']
    simpa only [he'] using h19
  have h20' : tI+tD ≤ (P₀+M₀)*(s*K)+(P₁+M₁)*Real.sqrt (s*K)*Real.sqrt (s*K+E) := by
    simpa only [mul_assoc] using h20
  obtain ⟨hI₀,hIeq⟩ := actual_rotational_angle_real B hc hcc hW hLaw m hF
  have hI₁ : 0 ≤ tI := hI₀
  have hCmp := (actual_angle_comparisons B hW hLaw m hqK (η := 1/6400) (by norm_num)).1
  have hRev := (actual_angle_comparisons B hW hLaw m hqK (η := 1) (by norm_num)).2
  rw [← hIeq] at hCmp hRev
  have hCmp' : G ≤ ENNReal.ofReal (1+(1/6400:ℝ))*ENNReal.ofReal tI+
      ENNReal.ofReal (R₀*(s*K)) := by
    simpa only [R₀,mul_assoc] using hCmp
  have hRev' : ENNReal.ofReal tI ≤ ENNReal.ofReal (2:ℝ)*G+ENNReal.ofReal (V₀*(s*K)) := by
    simpa only [V₀,mul_assoc,show (1+1:ℝ) = 2 by norm_num] using hRev
  have hMass : ((raw (ρ*W)) univ).toReal ≤ M^2*K := by
    rw [hLaw]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (B.mass hqK)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) hK₀))
  obtain ⟨hJG,hTail⟩ := actual_bivector_tail_bridge B hT₁ hW hLaw m
    (show 0 ≤ M^2*K by positivity) hMass hgi
  have hTail' : G ≤ ENNReal.ofReal tJ+ENNReal.ofReal (S₀*(s*K)) := by
    refine hTail.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hT₇ : T^7/7 ≤ 1 := by
      have h₇ := pow_le_pow_left₀ B.hT.le hT₁ 7
      norm_num at h₇
      linarith only [h₇]
    calc
      _ = S₀*(s*K)*(T^7/7) := by unfold S₀ C₀; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hS₀ hSk) hT₇
  obtain ⟨hA,hG,hI⟩ := actual_W3_absorb hEa hI₁ hSk hR₀ hS₀ hV₀
    (add_nonneg hP₀.le hM₀) (add_nonneg hP₁.le hM₁) hJle hJG hTail' hCmp' hRev' h19' h20'
  have hVar := actual_W3_gradient_budget B hc hcc hT₁ hCut hSmall r ν hrm hνm hr hν hrB
  obtain ⟨hCI,hCJ⟩ := actual_central_angle_bound B hW m hF₁
  have hFirst : (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal (qGrad w x)
      ∂B.law.restrict (Ω (Real.exp w))) ≤ ENNReal.ofReal ((1+97*C)*(L*(s*K))) := by
    exact hVar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA (by positivity)))
  have hIS : Comparison.average T (fun p => ENNReal.ofReal (RoundNormal.angularI n hn ρ A
      (p.2*Real.exp p.1) ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n))) ≤
      ENNReal.ofReal ((2*(L+S₀)+V₀)*(s*K)) :=
    (le_of_eq hIeq.symm).trans hI
  dsimp only
  refine (add_le_add (add_le_add hFirst (hCI.trans hIS)) (hCJ.trans hG)).trans ?_
  have h₁ : 0 ≤ (1+97*C)*(L*(s*K)) := by positivity
  have h₂ : 0 ≤ (2*(L+S₀)+V₀)*(s*K) := by positivity
  have h₃ : 0 ≤ (L+S₀)*(s*K) := by positivity
  rw [← ENNReal.ofReal_add h₁ h₂,← ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃]
  apply ENNReal.ofReal_le_ofReal
  unfold A₀
  linarith only [hSk]

end YauGap.Moving
