module

public import Gap.Angular.DyadicObstacleMultiplier
public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.ActualCentralProfileBand
public import Gap.Moving.ActualScaleUniformJet
public import Gap.Moving.MovingMixedEnergyCosts
public import Gap.Moving.SampledStressEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true first jet of the positive primitive profile. -/
def actualProfileGradient (c C s : ℝ) (v : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) : Amb n :=
  deriv (actualCentralProfile c C) (scalePrimitive v t x/s) • (s⁻¹ • scalePrimitiveGradient v t x)

theorem actual_profile_deriv_square {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ D > 0, ∀ r, (deriv (actualCentralProfile c C) r)^2 ≤ D*actualCentralProfile c C r := by
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb : 4*C < 8*C := by linarith only [hc.trans_le hcC]
  refine ⟨(2*((L:ℝ)/(c/96-c/192)+(L:ℝ)/(8*C-4*C)))^2+1,by positivity,?_⟩
  intro r
  have hD := movingCentralProfile_derivative_sq (r := r) ha hb hL
  exact hD.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (movingCentralProfile_bounds _ _ _ _ r).1)

/-- At each fixed physical input, the original central-cutoff energy of
(W16) is integrable on the whole logarithmic time interval. The enlarged
central band can be omitted in this energy because the jet vanishes outside. -/
theorem actual_W16_profile_energy_integrable
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T c C : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hSmall : (768*C)*(2^52:ℝ)*T^48 ≤ 1) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let O := {r : ℝ | Real.exp r ≤ T}
    let W := obstacleWeight b (weightedH2Value p u)
    let σ := obstacleMeasure τ b (weightedH2Value p u)
    let dH r x := actualProfileGradient c C s v (Real.exp r) x
    let I r := ∫ x in centralBand (c/1536) (1536*C) s v (Real.exp r), W x*⟪A x (dH r x),dH r x⟫_ℝ ∂τ
    IntegrableOn I O ∧ ∀ r ∈ O,
      Integrable (fun x ↦ ⟪A x (dH r x),dH r x⟫_ℝ) σ ∧
      I r = ∫ x, ⟪A x (dH r x),dH r x⟫_ℝ ∂σ := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let O := {r : ℝ | Real.exp r ≤ T}
  let W := obstacleWeight b (weightedH2Value p u)
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let h := actualCentralProfile c C
  let dH r x := actualProfileGradient c C s v (Real.exp r) x
  let S r := centralBand (c/1536) (1536*C) s v (Real.exp r)
  let I r := ∫ x in S r,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂τ
  let d := fun r x => ⟪A x (dH r x),dH r x⟫_ℝ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hUM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hWi : Integrable W τ := obstacleWeight_integrable p pair u b M hUM
  have hσ : σ ≪ τ := withDensity_absolutelyContinuous _ _
  let : IsFiniteMeasure σ := by
    constructor
    have hwm : AEMeasurable W τ := hWi.aestronglyMeasurable.aemeasurable
    change τ.withDensity (fun x => ENNReal.ofReal (W x)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ fun x => obstacleWeight_nonneg _ _ x)]
    exact ENNReal.ofReal_lt_top
  have hsup : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := hσ.ae_le pair.2.2.1.2.1
  obtain ⟨P,hP,hJ⟩ := actual_scale_uniform_jet hn p pair hs hε hb hM u q hq hq₀ hu hT hTU
  obtain ⟨F,hF,hFE⟩ := actual_primitive_value_gradient_measurable hn p pair hs hε hb hM u q hq hq₀ hu T hTU
  obtain ⟨D,hD,hDB⟩ := actual_profile_deriv_square hc hcC
  let J := fun z : ℝ × Amb n => (Real.exp z.1,z.2)
  let D₀ := fun z : ℝ × Amb n => deriv h ((F (J z)).1/s) • (s⁻¹ • (F (J z)).2)
  let f := fun z : ℝ × Amb n => ⟪A z.2 (D₀ z),D₀ z⟫_ℝ
  have hJm : Measurable J := (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hDm : Measurable D₀ := ((measurable_deriv h).comp ((hF.fst.comp hJm).div_const s)).smul
    ((hF.snd.comp hJm).const_smul (s⁻¹ : ℝ))
  have hAm : Measurable (fun z : ℝ × Amb n => A z.2 (D₀ z)) :=
    (show Continuous (fun y : End n × Amb n => y.1 y.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk hDm)
  have hfm : Measurable f := (continuous_inner (𝕜 := ℝ) : Continuous
    (fun z : Amb n × Amb n => ⟪z.1,z.2⟫_ℝ)).measurable.comp (hAm.prodMk hDm)
  have hOt (r : ℝ) (hr : r ∈ O) : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
  have hfEq (r : ℝ) (hr : r ∈ O) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : f (r,x) = d r x := by
    have he := hFE (Real.exp r) (hOt r hr) x hx
    unfold f D₀ J d dH actualProfileGradient
    dsimp only
    rw [he]
  let K := D*s⁻¹^2*(136*P)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hBd (r : ℝ) (hr : r ∈ O) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      |d r x| ≤ K*Real.exp r := by
    have ha := (pair.2.2.2 x hx).2.1
    have h₀ := ha.2.2.1 (dH r x)
    have h₁ := ha.2.2.2.1 (dH r x)
    have ht := hOt r hr
    have hDG : ‖scalePrimitiveGradient v (Real.exp r) x‖^2 ≤ (136*P)^2*Real.exp r := by
      calc
        _ ≤ (136*P*Real.sqrt (Real.exp r))^2 := pow_le_pow_left₀ (norm_nonneg _) (hJ _ ht x hx).2.2 _
        _ = _ := by rw [mul_pow,Real.sq_sqrt ht.1.le]
    have hh := hDB (scalePrimitive v (Real.exp r) x/s)
    have hH : h (scalePrimitive v (Real.exp r) x/s) ≤ 1 := (movingCentralProfile_bounds _ _ _ _ _).2
    have hS := hh.trans (mul_le_of_le_one_right hD.le hH)
    rw [abs_of_nonneg h₀]
    refine h₁.trans ?_
    unfold dH actualProfileGradient K
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    calc
      _ ≤ D*(s⁻¹^2*‖scalePrimitiveGradient v (Real.exp r) x‖^2) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (D*s⁻¹^2)*‖scalePrimitiveGradient v (Real.exp r) x‖^2 := by ring
      _ ≤ (D*s⁻¹^2)*((136*P)^2*Real.exp r) := mul_le_mul_of_nonneg_left hDG (by positivity)
      _ = _ := by ring
  have hLocal (r : ℝ) (hr : r ∈ O) : Integrable (d r) σ := by
    have hrep : f ∘ (fun x : Amb n => (r,x)) =ᵐ[σ] d r := hsup.mono (hfEq r hr)
    have hDmeas := (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hrep
    exact (integrable_const (K*Real.exp r)).mono' hDmeas (hsup.mono fun x hx => hBd r hr x hx)
  have hEq (r : ℝ) (hr : r ∈ O) : I r = ∫ x,d r x ∂σ := by
    have ht := hOt r hr
    have hTr : 2*Real.exp r ≤ ε^2/32 := by linarith only [ht.2,hTU]
    have hSm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ (768*C)*(2^52:ℝ) by have := hc.trans_le hcC; positivity)).trans hSmall
    obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    have hv : Measurable (v (Real.exp r)) := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1
      (by linarith only [hTr,ht.1]) (mem_sphere_zero_iff_norm.mp hx₀)).2.2.1.continuous.measurable
    have hS : MeasurableSet (S r) := (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
    change (∫ x in S r,W x*d r x ∂τ) = _
    rw [← integral_indicator hS,obstacleMeasure_integral τ b (Lp.aestronglyMeasurable _).aemeasurable]
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    by_cases hmem : x ∈ S r
    · exact indicator_of_mem hmem _
    rw [indicator_of_notMem hmem]
    have hHz : h (scalePrimitive v (Real.exp r) x/s) = 0 := by
      have hh : h (scalePrimitive v (Real.exp r) x/s) ∈ Icc (0:ℝ) 1 := movingCentralProfile_bounds _ _ _ _ _
      by_contra hNot
      obtain ⟨hl,hu⟩ := (actual_central_profile_band hn p pair hs hε hb hM u q hq hq₀ hu ht.1 hTr hc hcC hSm hx).2
        (lt_of_le_of_ne hh.1 (Ne.symm hNot))
      exact hmem ⟨(mul_le_mul_of_nonneg_right (by linarith only [hc] : c/1536 ≤ c/768) hs.le).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (by have := hc.trans_le hcC; linarith : 768*C ≤ 1536*C) hs.le)⟩
    have hdZ : deriv h (scalePrimitive v (Real.exp r) x/s) = 0 := by
      have hb := hDB (scalePrimitive v (Real.exp r) x/s)
      change deriv h (scalePrimitive v (Real.exp r) x/s)^2 ≤ D*h (scalePrimitive v (Real.exp r) x/s) at hb
      rw [hHz,mul_zero] at hb
      nlinarith only [hb, sq_nonneg (deriv h (scalePrimitive v (Real.exp r) x/s))]
    simp [d,dH,actualProfileGradient,h,hdZ]
  refine ⟨?_,fun r hr => ⟨hLocal r hr,hEq r hr⟩⟩
  have hν : O = Iic (Real.log T) := Set.ext fun r => (Real.le_log_iff_exp_le hT).symm
  let ν := volume.restrict O
  have hrA : ∀ᵐ r ∂ν, r ∈ O := ae_restrict_mem (by rw [hν]; exact measurableSet_Iic)
  have hInt : Integrable (fun r => K*Real.exp r*σ.real univ) ν := by
    unfold ν
    rw [hν]
    exact ((integrableOn_exp_Iic (Real.log T)).const_mul K).mul_const (σ.real univ)
  let j := fun r => ∫ x,f (r,x) ∂σ
  have hj : Measurable j := hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hjE (r : ℝ) (hr : r ∈ O) : j r = I r := (integral_congr_ae (hsup.mono (hfEq r hr))).trans (hEq r hr).symm
  refine hInt.mono' (hj.aestronglyMeasurable.congr (hrA.mono hjE)) (hrA.mono fun r hr => ?_)
  change ‖I r‖ ≤ K*Real.exp r*σ.real univ
  rw [hEq r hr]
  have h1 := norm_integral_le_integral_norm (fun x => d r x) (μ := σ)
  have h2 := integral_mono_ae (hLocal r hr).norm (integrable_const (K*Real.exp r))
    (hsup.mono (hBd r hr))
  exact h1.trans (h2.trans_eq (by rw [integral_const,smul_eq_mul,mul_comm]))

end YauGap.Geometry
