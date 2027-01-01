module

public import Gap.Geometry.CommonTimeErrorBudget
public import Gap.Geometry.CommonPrimitiveErrorBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Selection
open scoped ENNReal NNReal InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonTimeErrorMass (Q : CommonPhysicalSources hn p pair s ι) :=
  (∫ x,Q.weight x ∂weighted ρ)+(∫ x,commonFisherBase Q x ∂weighted ρ)+
    (1+Q.U^4)*commonCorrectionMass Q

def commonTimeErrorConstant (c C : ℝ) (D : ℝ≥0) :=
  let J := 192*C*Real.exp 1935000+bandHeatConstant C
  let L := 24*C*Real.exp 1935000
  let P := 68*(D:ℝ)/Real.log 2
  64*C*J*(3+2*P^2)+4*C*L*(6/(13/4)+10/92)+4*C*L*(48/96)+
    3*C*96^2*48*(L/96)+3*C*96^2*10*(L/92)+3*C*96*commonPositivePrimitiveConstant c C

set_option maxHeartbeats 2200000 in
/-- Both true common errors in (W.18a) on the central receiving law.
The bound is fixed by the band and cutoff profile before the source,
dimension, stress, and number of summands are chosen. -/
theorem common_w18a (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ Q.U) (hCut : 4*cutoffTime T ≤ Q.U)
    (htSmall : C*(2^52:ℝ)*T^48 ≤ 1) (hSmall : C*(2^196:ℝ)*T^36 ≤ 1)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1)
    (hN : (4*10^9:ℝ) ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let v := Q.scale
    let W := Q.weight
    let σ t := Q.law.restrict (centralBand c C s v t)
    let S := {x : Amb n // ‖x‖ = Real.sqrt n}
    let G t x := ENNReal.ofReal (‖scalePrimitiveGradient v t x-
      stressHeatPrimitiveGradient τ (W-commonOmittedWeight Q t) t (cutoffTime t) x‖^2)
    ∃ r : S → Fin (n+2) → ℝ, ∃ ν : S → Fin (n+2) → Amb n,
      (∀ i, Measurable (r · i) ∧ Measurable (ν · i)) ∧
      (∀ x, (∀ i, 0 ≤ r x i) ∧ (∑ i,r x i) = 1 ∧
        (∀ i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0) ∧
        (∑ i,r x i • rankOne ℝ (ν x i) (ν x i)) = complement A x.val) ∧
      ((∫⁻ w in Iic (Real.log T),∫⁻ x,G (Real.exp w) x ∂σ (Real.exp w))+
        ∫⁻ w in Iic (Real.log T),∫⁻ x,averageTimeIdentityError τ A W v r ν (Real.exp w)
          (cutoffTime (Real.exp w)) x ∂σ (Real.exp w)) ≤
        ENNReal.ofReal (commonTimeErrorConstant c C D*s^2*commonTimeErrorMass Q) := by
  intro τ v W σ S G
  obtain ⟨r,ν,hM,hR⟩ := smoothPair_normal_sampling hn pair
  refine ⟨r,ν,hM,hR,?_⟩
  have hr (x : S) : (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1 := ⟨(hR x).1,(hR x).2.1⟩
  have hν (x : S) := (hR x).2.2.1
  have hG := common_primitive_error_log_budget Q hs hT hT₁ hc hcc hTU hCut
    htSmall hSmall hsmall hN hLog hD
  have hE := common_time_error_budget Q hs hc hcc hT hT₁ hTU hCut hsmall hSmall r ν hr hν
  let K₀ := ∫ x,W x ∂τ
  let K₁ := ∫ x,commonFisherBase Q x ∂τ
  let K₂ := commonCorrectionMass Q
  let K := commonTimeErrorMass Q
  let e := ∫ x,commonRelativeStrain Q x ∂τ
  let J := 192*C*Real.exp 1935000+bandHeatConstant C
  let L := 24*C*Real.exp 1935000
  let P := 68*(D:ℝ)/Real.log 2
  let B₂ := (64*C*J)*(2*K₁+(1+2*P^2)*K₀)
  let B₃ := 4*C*L*(6/(13/4)+10/92)*K₂
  let B₇ := 4*C*L*(K₀+K₂*Q.U^4)*(48/96)
  let H₇ := 3*(C*s)*96^2*48*((L*s)*(K₀+K₂*Q.U^4)/96)
  let H₃ := 3*(C*s)*96^2*10*((L*s)*K₂/92)
  let Hₑ := 3*C*96*commonPositivePrimitiveConstant c C
  let N₂ := 64*C*J*(3+2*P^2)
  let N₃ := 4*C*L*(6/(13/4)+10/92)
  let N₇ := 4*C*L*(48/96)
  let R₇ := 3*C*96^2*48*(L/96)
  let R₃ := 3*C*96^2*10*(L/92)
  have hC := hc.trans_le hcc
  have hJ : 0 ≤ J := by unfold J bandHeatConstant; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hK₀ : 0 ≤ K₀ := integral_nonneg (Q.weight_bounded hs.le).1
  have hK₂ : 0 ≤ K₂ := commonCorrectionMass_nonneg Q
  obtain ⟨hi,h₀,_⟩ := common_relative_strain Q hs
  have he₀ : 0 ≤ e := integral_nonneg_of_ae h₀
  have hK₁ : K₁ = K₀+e := by
    have heq : commonFisherBase Q = W+commonRelativeStrain Q := rfl
    unfold K₁ K₀ e
    simp_rw [heq,Pi.add_apply]
    exact integral_add (commonWeight_integrable Q hs.le) hi
  have hK₁₀ : 0 ≤ K₁ := hK₁.symm ▸ add_nonneg hK₀ he₀
  have hU₄ : 0 ≤ Q.U^4 := pow_nonneg Q.U_pos.le 4
  have hKU : 0 ≤ Q.U^4*K₂ := mul_nonneg hU₄ hK₂
  have hK : K = K₀+K₁+K₂+Q.U^4*K₂ := by unfold K commonTimeErrorMass K₀ K₁ K₂ W τ; ring
  have hK₀b : K₀ ≤ K := by linarith only [hK,hK₁₀,hK₂,hKU]
  have hK₁b : K₁ ≤ K := by linarith only [hK,hK₀,hK₂,hKU]
  have hK₂b : K₂ ≤ K := by linarith only [hK,hK₀,hK₁₀,hKU]
  have hKb : K₀+K₂*Q.U^4 ≤ K := by rw [mul_comm K₂]; linarith only [hK,hK₁₀,hK₂]
  have heb : e ≤ K := by linarith only [hK₁,hK₀,hK₁b]
  have hO := commonGaussianOccupationConstant_nonneg hc hcc
  have hCP : 0 ≤ commonPositivePrimitiveConstant c C := by unfold commonPositivePrimitiveConstant; positivity
  have h₂ : B₂ ≤ N₂*K := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hK₁b (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hK₀b (show 0 ≤ 1+2*P^2 by positivity))
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 64*C*J by positivity)).trans_eq (by unfold N₂; ring)
  have h₃ : B₃ ≤ N₃*K := mul_le_mul_of_nonneg_left hK₂b (show 0 ≤ N₃ by unfold N₃; positivity)
  have h₇ : B₇ ≤ N₇*K := by
    have heq : B₇ = N₇*(K₀+K₂*Q.U^4) := by unfold B₇ N₇; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hKb (by unfold N₇; positivity)
  have hB₂ : 0 ≤ B₂ := by unfold B₂; positivity
  have hB₃ : 0 ≤ B₃ := by unfold B₃; positivity
  have hB₇ : 0 ≤ B₇ := by unfold B₇; positivity
  have hGbound : (B₂/2+B₃/3+B₇/7)*s^2 ≤ (N₂+N₃+N₇)*s^2*K := by
    have h := add_le_add (add_le_add h₂ h₃) h₇
    have h' : (B₂/2+B₃/3+B₇/7) ≤ N₂*K+N₃*K+N₇*K := by
      linarith only [h,hB₂,hB₃,hB₇]
    exact (mul_le_mul_of_nonneg_right h' (sq_nonneg s)).trans_eq (by ring)
  have hH₇ : H₇ ≤ R₇*s^2*K := by
    have heq : H₇ = (R₇*s^2)*(K₀+K₂*Q.U^4) := by unfold H₇ R₇; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hKb (by unfold R₇; positivity)
  have hH₃ : H₃ ≤ R₃*s^2*K := by
    have heq : H₃ = (R₃*s^2)*K₂ := by unfold H₃ R₃; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hK₂b (by unfold R₃; positivity)
  have hHₑ : Hₑ*s^2*e ≤ Hₑ*s^2*K := mul_le_mul_of_nonneg_left heb (by unfold Hₑ; positivity)
  have hT₇ : T^7/7 ≤ 1 := (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num)).trans (by norm_num)
  have hT₃ : T^3/3 ≤ 1 := (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num)).trans (by norm_num)
  have hEbound : ENNReal.ofReal H₇*ENNReal.ofReal (T^7/7)+ENNReal.ofReal H₃*ENNReal.ofReal (T^3/3)+
      ENNReal.ofReal (3*(C*s))*ENNReal.ofReal 96*ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*
        ENNReal.ofReal e ≤ ENNReal.ofReal ((R₇+R₃+Hₑ)*s^2*K) := by
    have heq : 3*(C*s)*96*(commonPositivePrimitiveConstant c C*s)*e = Hₑ*s^2*e := by unfold Hₑ; ring
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(C*s)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(C*s)*96),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(C*s)*96*(commonPositivePrimitiveConstant c C*s)),heq]
    have h₇ : ENNReal.ofReal H₇*ENNReal.ofReal (T^7/7) ≤ ENNReal.ofReal (R₇*s^2*K) :=
      (mul_le_of_le_one_right' (by simpa using ENNReal.ofReal_le_ofReal hT₇)).trans (ENNReal.ofReal_le_ofReal hH₇)
    have h₃ : ENNReal.ofReal H₃*ENNReal.ofReal (T^3/3) ≤ ENNReal.ofReal (R₃*s^2*K) :=
      (mul_le_of_le_one_right' (by simpa using ENNReal.ofReal_le_ofReal hT₃)).trans (ENNReal.ofReal_le_ofReal hH₃)
    have hK₀' := hK₀.trans hK₀b
    refine (add_le_add (add_le_add h₇ h₃) (ENNReal.ofReal_le_ofReal hHₑ)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by unfold R₇; positivity) (by unfold R₃; positivity),
      ← ENNReal.ofReal_add (by unfold R₇ R₃; positivity) (by unfold Hₑ; positivity)]
    congr 1
    ring
  refine (add_le_add (hG.trans (ENNReal.ofReal_le_ofReal hGbound)) (hE.trans hEbound)).trans_eq ?_
  have hK₀' := hK₀.trans hK₀b
  rw [← ENNReal.ofReal_add (by unfold N₂ N₃ N₇; positivity) (by unfold R₇ R₃ Hₑ; positivity)]
  congr 1
  unfold commonTimeErrorConstant N₂ N₃ N₇ Hₑ R₇ R₃
  ring

end YauGap.Geometry
