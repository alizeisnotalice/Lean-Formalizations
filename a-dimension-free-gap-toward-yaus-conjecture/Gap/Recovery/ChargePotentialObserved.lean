module

public import Gap.Recovery.ChargeDyadicGradient
public import Gap.Geometry.PointwiseRoundBochner

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- Numerical constant for the recovery potential in (M:33). -/
def chargePotentialObservationConstant : ℝ :=
  (3/4)*(2 : ℝ)^(51/50 : ℝ)*
    (((1/2 : ℝ)^(-1/100 : ℝ)/((1/2 : ℝ)^(-1/100 : ℝ)-1))+
      (1-(1/2 : ℝ)^(49/200 : ℝ))⁻¹)^2

set_option maxHeartbeats 900000 in
/-- The first estimate of (M:33) on the actual smooth potential and
observed starting law, once their forward density estimates have been
established. The constant and exponent are independent of the dimension. -/
theorem actual_charge_potential_observed (hn : 0 < n)
    {ρ g V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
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
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt n →
        U x = s⁻¹*Endpoint.roundHeatPrimitive n t (fun y => ρ y*g y) x) ∧
      t*(∫ x, ‖gradS U x‖^2 ∂heatObservationLaw μ (r*t)) ≤
        chargePotentialObservationConstant*D₁*D₂*(∫ y,g y^2/V y ∂weighted ρ)*r^(-1/50 : ℝ) := by
  let F := fun x => ρ x*g x
  obtain ⟨J,hJ,hZero,hRep,hJoint,hDiff⟩ := actual_charge_gradient_profile hn (h.1.mul hg)
  let U := s⁻¹ • J t
  have hU : ContDiff ℝ ∞ U := by
    change ContDiff ℝ ∞ (fun x => (s⁻¹ : ℝ) • J t x)
    exact (hJ t).const_smul s⁻¹
  refine ⟨U,hU,fun x hx => ?_,?_⟩
  · change s⁻¹*J t x = _
    rw [hRep t ht x hx]
  let ν := heatObservationLaw μ (r*t)
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ (mul_pos hr ht)
  have hν := heatObservationLaw_support μ (r*t)
  let L := fun w x => (Real.sqrt t/s) • gradS (J w) x
  have hL : Continuous (Function.uncurry L) := by
    change Continuous ((Real.sqrt t/s) • (fun p : ℝ × Amb n => gradS (J p.1) p.2))
    exact hJoint.const_smul (Real.sqrt t/s)
  have hL0 : ∀ x, L 0 x = 0 := by
    intro x
    simp [L,hZero,gradS,gradient]
  let l := fun s => (memLp_roundSupport hν
    (hL.comp (continuous_const (y := s) |>.prodMk continuous_id))).toLp (L s)
  let u := fun k : ℕ => (1/2 : ℝ)^k
  let z := fun k : ℕ => l (u k*t)
  have hZ : Tendsto z atTop (𝓝 0) := by
    have hT : Tendsto (fun k : ℕ => u k*t) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1)).mul_const t
      simpa only [zero_mul] using h
    exact supported_vector_profile_tendsto_zero hν hL hL0 hT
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
      simp only [u,pow_succ]
      ring
    let N := fun x => gradS (fun y => ∫ w in (u k*t/2)..(u k*t),
      heatApply (kernel n) w F y) x
    have hEq : ‖z (k+1)-z k‖^2 = (t/s^2)*(∫ x,‖N x‖^2 ∂ν) := by
      rw [hilbert_Lp_normSq,← integral_const_mul]
      apply integral_congr_ae
      have h₁ : z (k+1) =ᵐ[ν] L (u (k+1)*t) := MemLp.coeFn_toLp _
      have h₂ : z k =ᵐ[ν] L (u k*t) := MemLp.coeFn_toLp _
      filter_upwards [h₁,h₂,Lp.coeFn_sub (z (k+1)) (z k),hν] with x h₁x h₂x hx hxS
      change ‖(z (k+1)-z k) x‖^2 = _
      rw [hx,Pi.sub_apply,h₁x,h₂x,norm_sub_rev]
      change ‖(Real.sqrt t/s) • gradS (J (u k*t)) x-(Real.sqrt t/s) • gradS (J (u (k+1)*t)) x‖^2 = _
      rw [hTimes,← smul_sub,hDiff _ _ ha hab x hxS,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,
        Real.sq_sqrt ht.le]
    have hAnn := actual_local_charge_dyadic_annulus hn h hg hV hVInt hPos hgZero hRatio μ hμ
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
  have hObs : ‖l t‖^2 = t*(∫ x,‖gradS U x‖^2 ∂ν) := by
    rw [hilbert_Lp_normSq,← integral_const_mul]
    apply integral_congr_ae
    have hLt : l t =ᵐ[ν] L t := MemLp.coeFn_toLp _
    filter_upwards [hLt] with x hx
    change ‖(l t) x‖^2 = _
    rw [hx]
    change ‖(Real.sqrt t/s) • gradS (J t) x‖^2 = t*‖gradS (s⁻¹ • J t) x‖^2
    rw [gradS_const_smul]
    simp only [norm_smul,Real.norm_eq_abs,sq_abs,mul_pow,div_pow,Real.sq_sqrt ht.le,inv_pow]
    ring
  rw [hObs,mul_pow,mul_pow,show B^2 = K from Real.sq_sqrt hK,
    ← Real.rpow_mul_natCast hr.le,show (-1/100 : ℝ)*(↑(2 : ℕ) : ℝ) = -1/50 by norm_num] at hNormSq
  refine hNormSq.trans_eq ?_
  dsimp only [K,C,chargePotentialObservationConstant,M]
  ring

end YauGap.Recovery
