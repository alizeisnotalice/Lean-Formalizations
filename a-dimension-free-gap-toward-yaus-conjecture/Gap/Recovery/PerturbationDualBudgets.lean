module

public import Gap.Recovery.PerturbationCurrentExtraDual
public import Gap.Recovery.PerturbationCurlExtraDual
public import Gap.Recovery.PerturbationRankThreeEnergy
public import Gap.Recovery.VectorHeatAdjoint

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- Squared dual budget of the perturbed charge's actual divergence source,
with the extra derivative priced using the same forward positive heat. -/
theorem actual_perturbation_div_budget (hn : 0 < n)
    {ρ V U Q : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (hQ : Continuous Q)
    {s l q κ E : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hκq : κ*q ≤ 1/2) (hE : 0 ≤ E)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hQU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ Q x ∧ Q x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*Q x - heatApply (kernel n) l (fun y => ρ y*Q y) x)
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (chargeCurrent ρ A V) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    let K := fun x => (1+κ*U x)*V x
    let T := ∫ x,V x*⟪A x (gradS U x),gradS U x⟫_ℝ ∂weighted ρ
    ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (chargeCurrent ρ A K) Y)^2 ≤
        (2*(8+(16+8/(1-Real.exp (-1)))/2)*E+
          2*κ^2*(s*q/(1-Real.exp (-1)))*T)*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
  intro K T Y hY hTan
  let a := fun x => 1+κ*U x
  let Z := fun x => a x • Y x
  let W := fun x => (ρ x*κ*V x) • A x (gradS U x)
  let H := ∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n
  let C := 8+(16+8/(1-Real.exp (-1)))/2
  let D := s*q/(1-Real.exp (-1))
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hZ : ContDiff ℝ ∞ Z := ha.smul hY
  have hZT : ∀ x, ‖x‖ = Real.sqrt n → ⟪Z x,x⟫_ℝ = 0 := fun x hx => by
    change ⟪a x • Y x,x⟫_ℝ = 0
    rw [real_inner_smul_left,hTan x hx,mul_zero]
  have hZenergy := actual_vector_perturbation_factor_energy hn h hV.continuous hQ hU hY hTan
    hs hl hq hκ hκq hVpos hQU hFirst hP
  have h1 := (hDiv Z hZ hZT).trans (mul_le_mul_of_nonneg_left hZenergy hE)
  have h2 := actual_perturbation_current_extra_dual hn h hV.continuous hU hY hTan hs hl hq hκ hVpos hFirst
  have hZI : Integrable (fun x => ⟪chargeCurrent ρ A V x,Z x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((chargeCurrent_smooth h hV).continuous.inner hZ.continuous)
  have hWI : Integrable (fun x => ⟪W x,Y x⟫_ℝ) (round n) := by
    have hW : Continuous W := ((h.1.continuous.mul continuous_const).mul hV.continuous).smul
      (h.2.1.continuous.clm_apply (contDiff_gradS hU).continuous)
    exact (Smoothing.round_param n).integrable (hW.inner hY.continuous)
  have hSplit : roundVectorPair n (chargeCurrent ρ A K) Y =
      roundVectorPair n (chargeCurrent ρ A V) Z+(∫ x,⟪W x,Y x⟫_ℝ ∂round n) := by
    unfold roundVectorPair
    rw [← integral_add hZI hWI]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have he := actual_perturbed_current_product (ρ := ρ) (A := A) hV hU κ x
      change chargeCurrent ρ A K x = a x • chargeCurrent ρ A V x + W x at he
      change ⟪chargeCurrent ρ A K x,Y x⟫_ℝ = ⟪chargeCurrent ρ A V x,a x • Y x⟫_ℝ+⟪W x,Y x⟫_ℝ
      rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  have hH₁ : (roundVectorPair n (chargeCurrent ρ A V) Z)^2 ≤ E*(C*H) := h1
  have hH₂ : (∫ x,⟪W x,Y x⟫_ℝ ∂round n)^2 ≤ κ^2*D*T*H := h2
  change _ ≤ (2*C*E+2*κ^2*D*T)*H
  rw [hSplit]
  nlinarith only [hH₁,hH₂,sq_nonneg (roundVectorPair n (chargeCurrent ρ A V) Z-(∫ x,⟪W x,Y x⟫_ℝ ∂round n))]


/-- Squared dual budget of the perturbed charge's actual covariant curl.
The factor ten converts the rotation energy to the rough gradient energy
at physical heat times at most one. -/
theorem actual_perturbation_curl_budget (hn : 0 < n)
    {ρ V U Q : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (hQ : Continuous Q)
    {s l q κ E : ℝ} (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hκq : κ*q ≤ 1/2) (hE : 0 ≤ E)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hQU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ Q x ∧ Q x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*Q x - heatApply (kernel n) l (fun y => ρ y*Q y) x)
    (hCurl : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A V)) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let K := fun x => (1+κ*U x)*V x
    let T := ∫ x,V x*⟪A x (gradS U x),gradS U x⟫_ℝ ∂weighted ρ
    ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A K)) Y)^2 ≤
        (2*(8+5*(16+8/(1-Real.exp (-1))))*E+
          40*κ^2*(s*q/(1-Real.exp (-1)))*T)*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  intro K T Y hY hTan
  let a := fun x => 1+κ*U x
  let Z := fun x => a x • Y x
  let W := fun x => (ρ x*κ*V x) • wedgeRankThree (gradS U x) (complement A x)
  let S := roundCurlRankThree (normalChargeTensor ρ A V)
  let B := fun x => l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x
  let H := ∫ x,B x ∂round n
  let C := 8+5*(16+8/(1-Real.exp (-1)))
  let D := s*q/(1-Real.exp (-1))
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hZ : ContDiff ℝ ∞ Z := ha.smul hY
  have hZT : TangentRankThree Z := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := hTan x hx
    exact ⟨fun u v => by simp [Z,rankThreePair_smul,h1],
      fun u v => by simp [Z,rankThreePair_smul,h2],fun u v => by simp [Z,rankThreePair_smul,h3]⟩
  have hZenergy := actual_rankThree_perturbation_factor_energy hn h hV.continuous hQ hU hY hTan
    hs hl hl₁ hq hκ hκq hVpos hQU hFirst hP
  have h1 := (hCurl Z hZ hZT).trans (mul_le_mul_of_nonneg_left hZenergy hE)
  have h2 := actual_perturbation_curl_extra_dual hn h hV.continuous hU hY hs hl hq hκ hVpos hFirst
  have hT₀ : 0 ≤ T := integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx =>
    mul_nonneg (hVpos x hx) ((h.2.2.2 x hx).2.1.2.2.1 _))
  have hExp : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hCmp : (∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) ≤ 10*H := by
    have hB : Continuous B := ((hY.continuous.norm.pow 2).const_mul l⁻¹).add (rankThreeGradientSq_continuous hY)
    change _ ≤ 10*(∫ x,B x ∂round n)
    rw [← integral_const_mul]
    refine integral_mono_ae ((Smoothing.round_param n).integrable
      (((hY.continuous.norm.pow 2).const_mul l⁻¹).add (rankThreeLieEnergy_continuous hY)))
      (((Smoothing.round_param n).integrable hB).const_mul 10) ?_
    filter_upwards [round_support n] with x hx
    have hA := rankThreeLieEnergy_upper hn hY hTan hx
    have hInv : 1 ≤ l⁻¹ := (one_le_inv₀ hl).2 hl₁
    have hMass := mul_le_mul_of_nonneg_right hInv (sq_nonneg ‖Y x‖)
    have hR : 0 ≤ rankThreeGradientSq Y x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ≤ 10*B x
    unfold B
    linarith only [hA,hMass,hR]
  have hHI : (∫ x,⟪W x,Y x⟫_ℝ ∂round n)^2 ≤ 20*κ^2*D*T*H := by
    have h2' : (∫ x,⟪W x,Y x⟫_ℝ ∂round n)^2 ≤
        (2*κ^2*D*T)*(∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) := h2
    exact h2'.trans ((mul_le_mul_of_nonneg_left hCmp (by dsimp only [D]; positivity)).trans_eq (by ring))
  have hSI : Integrable (fun x => ⟪S x,Z x⟫_ℝ) (round n) := (Smoothing.round_param n).integrable
    ((roundCurlRankThree_contDiff (normalChargeTensor_smooth h hV)).continuous.inner hZ.continuous)
  have hWI : Integrable (fun x => ⟪W x,Y x⟫_ℝ) (round n) := by
    have hW : Continuous W := ((h.1.continuous.mul continuous_const).mul hV.continuous).smul
      (wedgeRankThree_field_contDiff (contDiff_gradS hU) (contDiff_proj.sub h.2.1)).continuous
    exact (Smoothing.round_param n).integrable (hW.inner hY.continuous)
  have hSplit : roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A K)) Y =
      roundRankThreePair n S Z+(∫ x,⟪W x,Y x⟫_ℝ ∂round n) := by
    unfold roundRankThreePair
    rw [← integral_add hSI hWI]
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      have he := actual_perturbed_curl_product hn h hV hU κ hx
      change roundCurlRankThree (normalChargeTensor ρ A K) x = a x • S x + W x at he
      change ⟪roundCurlRankThree (normalChargeTensor ρ A K) x,Y x⟫_ℝ =
        ⟪S x,a x • Y x⟫_ℝ+⟪W x,Y x⟫_ℝ
      rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  have hH₁ : (roundRankThreePair n S Z)^2 ≤ E*(C*H) := h1
  change _ ≤ (2*C*E+40*κ^2*D*T)*H
  rw [hSplit]
  nlinarith only [hH₁,hHI,sq_nonneg (roundRankThreePair n S Z-(∫ x,⟪W x,Y x⟫_ℝ ∂round n))]

end YauGap.Recovery
