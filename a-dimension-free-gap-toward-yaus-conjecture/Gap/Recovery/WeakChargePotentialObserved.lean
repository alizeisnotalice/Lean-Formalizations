module

public import Gap.Recovery.WeakPrimitiveAnnularJet
public import Gap.Recovery.WeakChargeAnnuli
public import Gap.Recovery.ChargePotentialObserved

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat Endpoint InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 700000 in
/-- At a fixed positive heat time, the observed law of any supported
finite measure is dominated by a finite multiple of the round law. -/
theorem heatObservationLaw_le_scaled_volume (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, heatObservationLaw μ r ≤ ENNReal.ofReal C • round n := by
  let S : Set (Amb n) := Metric.sphere 0 (Real.sqrt n)
  have hK : Continuous (fun p : Amb n × Amb n => kernel n r p.1 p.2) :=
    ((actual_heat_kernel hn).1 r hr).continuous
  have hS : IsCompact S := isCompact_sphere _ _
  obtain ⟨B,hB⟩ := (hS.prod hS).exists_bound_of_continuousOn hK.continuousOn
  let C := B * μ.real univ
  refine ⟨C,?_⟩
  have hDen : (fun x : Amb n => ENNReal.ofReal (∫ y,kernel n r y x ∂μ)) ≤ᵐ[round n]
      (fun _ => ENNReal.ofReal C) := by
    filter_upwards [round_support n] with x hx
    have hPair : Continuous (fun y : Amb n => (y,x)) := continuous_id.prodMk continuous_const
    have hC := hK.comp hPair
    have hP : MemLp (fun y => kernel n r y x) 2 μ := memLp_roundSupport hμ hC
    have hI : Integrable (fun y => kernel n r y x) μ := hP.integrable (by norm_num)
    have hInt : (∫ y,kernel n r y x ∂μ) ≤ ∫ _ : Amb n,B ∂μ := by
      refine integral_mono_ae hI (integrable_const _) (hμ.mono fun y hy => ?_)
      exact (le_abs_self _).trans (hB (y,x) ⟨mem_sphere_zero_iff_norm.mpr hy,mem_sphere_zero_iff_norm.mpr hx⟩)
    have hCB : (∫ _ : Amb n,B ∂μ) = C := by simp [C,mul_comm]
    exact ENNReal.ofReal_le_ofReal (hInt.trans_eq hCB)
  exact (withDensity_mono hDen).trans_eq (withDensity_const _)

set_option maxHeartbeats 900000 in
/-- The first estimate of (M:33) on the actual closed weak potential and
observed starting law, once their forward density estimates have been
established. The constant and exponent are independent of the dimension. -/
theorem actual_charge_potential_observed_weak (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {s t r D₁ D₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D₁*s/t)*(w/t)^(-(51/100) : ℝ))
    (hTarget : ∀ w ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n (r*t+w/3) y x ∂μ) ≤ (D₂*s/t)*(r+w/t)^(-(51/100) : ℝ)) :
    let U := roundPrimitiveGraphMap hn ht.le (hg₂.toLp (fun y => ρ y*g y))
    (t/s^2)*(∫ x,‖roundH2Gradient U x‖^2 ∂heatObservationLaw μ (r*t)) ≤
      chargePotentialObservationConstant*D₁*D₂*(∫ y,g y^2/V y ∂weighted ρ)*r^(-1/50 : ℝ) := by
  intro U
  let F := fun x => ρ x*g x
  let F₀ := hg₂.toLp F
  let ν := heatObservationLaw μ (r*t)
  have hrt := mul_pos hr ht
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hrt
  obtain ⟨Cν,hDom⟩ := heatObservationLaw_le_scaled_volume hn μ hμ hrt
  let Q : Lp (Amb n) 2 (round n) →L[ℝ] Lp (Amb n) 2 ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hDom
  let W (q : ℝ) := roundPrimitiveGraphMap hn (le_max_left 0 q) F₀
  have hWId (q : ℝ) (hq : 0 ≤ q) : W q = roundPrimitiveGraphMap hn hq F₀ := by
    let W₀ := fun t : NNReal => roundPrimitiveGraphMap hn t.val_nonneg F₀
    change W₀ ⟨max 0 q,le_max_left _ _⟩ = W₀ ⟨q,hq⟩
    exact congrArg W₀ (NNReal.eq (max_eq_right hq))
  let l (q : ℝ) : Lp (Amb n) 2 ν := (Real.sqrt t/s) • Q (roundH2Gradient (W q))
  have hL (q : ℝ) : l q =ᵐ[ν] fun x => (Real.sqrt t/s) • roundH2Gradient (W q) x := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt t/s) (Q (roundH2Gradient (W q))),
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hDom (roundH2Gradient (W q))] with x h₁ h₂
    rw [show l q x = ((Real.sqrt t/s) • Q (roundH2Gradient (W q))) x from rfl,h₁,
      Pi.smul_apply,show Q (roundH2Gradient (W q)) x = roundH2Gradient (W q) x from h₂]
  let u := fun k : ℕ => (1/2 : ℝ)^k
  let z := fun k : ℕ => l (u k*t)
  have hZ : Tendsto z atTop (𝓝 0) := by
    have hT : Tendsto (fun k : ℕ => u k*t) atTop (𝓝[>] (0:ℝ)) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).mul_const t
      apply tendsto_nhdsWithin_iff.2
      exact ⟨by simpa only [zero_mul] using h,
        Eventually.of_forall fun k => mul_pos (pow_pos (by norm_num : (0:ℝ) < 1/2) k) ht⟩
    have hg := (roundPrimitiveGraphMap_initial hn F₀).comp hT
    let G := Q.comp (roundH2Gradient (n := n))
    have he := ((G.continuous.tendsto 0).comp hg).const_smul (Real.sqrt t/s)
    simpa only [z,l,W,G,Function.comp_def,ContinuousLinearMap.comp_apply,map_zero,smul_zero] using he
  let M := ∫ y,g y^2/V y ∂weighted ρ
  let K := (3/4)*(2 : ℝ)^(51/50 : ℝ)*D₁*D₂*M
  let B := Real.sqrt K
  have hM : 0 ≤ M := integral_nonneg_of_ae (hPos.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hStep (k : ℕ) : ‖z (k+1)-z k‖ ≤
      B*(u k)^(49/200 : ℝ)*(r+u k)^(-51/200 : ℝ) := by
    have hu : 0 < u k := pow_pos (by norm_num) _
    have hu₁ : u k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ha : 0 < u k*t/2 := by positivity
    have hab : u k*t/2 ≤ u k*t := by linarith only [mul_nonneg hu.le ht.le]
    have hTimes : u (k+1)*t = u k*t/2 := by
      dsimp only [u,pow_succ]
      ring
    let N := gradS (fun y => ∫ w in (u k*t/2)..(u k*t),heatApply (kernel n) w F y)
    have hNN : (fun x => roundH2Gradient (W (u k*t)) x-roundH2Gradient (W (u (k+1)*t)) x)
        =ᵐ[round n] N := by
      have hGrad := roundPrimitiveGraphMap_gradient_difference hn ha hab hg₂
      have hW₁ : W (u k*t) = roundPrimitiveGraphMap hn (ha.le.trans hab) F₀ :=
        hWId (u k*t) (ha.le.trans hab)
      have hW₂ : W (u (k+1)*t) = roundPrimitiveGraphMap hn ha.le F₀ := by
        rw [hTimes]
        exact hWId (u k*t/2) ha.le
      change roundH2Gradient (roundPrimitiveGraphMap hn (ha.le.trans hab) F₀-
        roundPrimitiveGraphMap hn ha.le F₀) =ᵐ[round n] N at hGrad
      rw [← hW₁,← hW₂,map_sub] at hGrad
      exact (Lp.coeFn_sub (roundH2Gradient (W (u k*t)))
        (roundH2Gradient (W (u (k+1)*t)))).symm.trans (by simpa only [Pi.sub_apply] using hGrad)
    have hEq : ‖z (k+1)-z k‖^2 = (t/s^2)*(∫ x,‖N x‖^2 ∂ν) := by
      rw [hilbert_Lp_normSq,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hL (u (k+1)*t),hL (u k*t),Lp.coeFn_sub (z (k+1)) (z k),
        (withDensity_absolutelyContinuous _ _).ae_le hNN] with x h₁x h₂x hx hNx
      change ‖(z (k+1)-z k) x‖^2 = _
      rw [hx,Pi.sub_apply,show z (k+1) x = _ from h₁x,show z k x = _ from h₂x,norm_sub_rev,← smul_sub,hNx,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,Real.sq_sqrt ht.le]
    have hAnn := actual_local_charge_dyadic_annulus_weak hn h hg hg₂ hV hVInt hPos hgZero hRatio μ hμ
      hs ht hr hu hu₁ hD₁ hD₂ (show 0 ≤ (51/100 : ℝ) by norm_num) hSource hTarget
    have hAnn' : (t/s^2)*(∫ x,‖N x‖^2 ∂ν) ≤ K*(u k)^(49/100 : ℝ)*(r+u k)^(-(51/100 : ℝ)) := by
      rw [show (49/100 : ℝ)=1-51/100 by norm_num]
      unfold K
      rw [show (51/50 : ℝ)=2*(51/100 : ℝ) by norm_num]
      exact hAnn
    have hSq : ‖z (k+1)-z k‖^2 ≤ (B*(u k)^(49/200 : ℝ)*(r+u k)^(-51/200 : ℝ))^2 := by
      rw [hEq,mul_pow,mul_pow,show B^2 = K from Real.sq_sqrt hK]
      rw [← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast (by positivity : 0 ≤ r+u k)]
      norm_num
      exact hAnn'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp hSq
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hsum := charge_dyadic_norm_sum hZ hB hr hr₁ (by norm_num : (0 : ℝ) < 49/200)
    (by norm_num : (49/200 : ℝ) < 51/200) (by simpa only [u,neg_div] using hStep)
  let C := ((1/2 : ℝ)^(-1/100 : ℝ)/((1/2 : ℝ)^(-1/100 : ℝ)-1))+
    (1-(1/2 : ℝ)^(49/200 : ℝ))⁻¹
  have hnorm : ‖l t‖ ≤ B*C*r^(-1/100 : ℝ) := by
    rw [zero_sub,norm_neg] at hsum
    have hz0 : z 0 = l t := by simp [z,u]
    rw [hz0,show (49/200 : ℝ)-51/200 = -1/100 by norm_num] at hsum
    exact hsum
  have hNormSq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hObs : ‖l t‖^2 = (t/s^2)*(∫ x,‖roundH2Gradient U x‖^2 ∂ν) := by
    rw [hilbert_Lp_normSq,← integral_const_mul]
    have hWU : W t = U := hWId t ht.le
    apply integral_congr_ae
    filter_upwards [hL t] with x hx
    change ‖l t x‖^2 = _
    rw [hx,hWU,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,Real.sq_sqrt ht.le]
  rw [hObs,mul_pow,mul_pow,show B^2 = K from Real.sq_sqrt hK,
    ← Real.rpow_mul_natCast hr.le,show (-1/100 : ℝ)*(↑(2 : ℕ) : ℝ) = -1/50 by norm_num] at hNormSq
  refine hNormSq.trans_eq ?_
  dsimp only [K,C,chargePotentialObservationConstant,M]
  ring

end YauGap.Recovery
