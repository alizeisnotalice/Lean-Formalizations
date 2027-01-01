module

public import Gap.Endpoint.ActualResidualGraphBudget
public import Gap.Endpoint.ActualResidualCurrentBound
public import Gap.Endpoint.ActualResidualCurlBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

set_option maxHeartbeats 1400000 in
/-- The residual's three squared costs in (P:26). A bounded
physical multiplier, its scalar (P:17) testing budget, and the
residual heat constant determine all constants before the sphere
dimension, the data, and the time are chosen. -/
theorem actual_residual_dual_budget {B C R : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) {ρ w m : Amb n → ℝ} {A : Amb n → End n}
      {dw dm : Amb n → Amb n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ t : ℝ}
      (hs : 0 < s) (hδ : δ ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
      (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
      (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1)
      (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
      (hE : Integrable (fun x => ⟪A x (dm x),dm x⟫_ℝ) (weighted ρ))
      (hHeat : let F := (weightedGraphShift (by omega : 0 < n) p h.1.continuous (mul_pos hδ.1 hs)).symm W
        ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y-w y)^2) x ≤
          ENNReal.ofReal (R*δ*s))
      (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
        (∫ x,η x^2*‖dm x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n)),
      let hn₀ : 0 < n := by omega
      let F := (weightedGraphShift hn₀ p h.1.continuous (mul_pos hδ.1 hs)).symm W
      let e := roundH2Value F-w
      let de := roundH2Gradient F-dw
      let q := m*e
      let dq x := e x • dm x+m x • de x
      let J := s*(∫ x,‖dw x‖^2 ∂round n)+
        (∫ x,⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ)+
        (∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)
      let D := K*δ*s*J
      normalDefect ρ A q ≤ D ∧
      (∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A dq) Y)^2 ≤ D*roundFieldCost n t Y) ∧
      ∃ hq : VolumeHOne q dq,
        let curl := weakAnnulusNormalCurl hn₀ h (hq.1.toLp q) (hq.2.1.toLp dq)
        ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
          (roundRankThreePair n curl Y)^2 ≤ D*(∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  let β := 1-Real.exp (-1)
  let c₁ := Real.sqrt (2*(3*C+B^2))+B+Real.sqrt (3*R/β)
  let c₂ := (3*B*Real.sqrt 10+2*Real.sqrt (2*C))+2*B+Real.sqrt 2*Real.sqrt (2*R/β)
  let K := B^2+c₁^2+c₂^2
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n hn ρ w m A dw dm p h s δ t hs hδ ht W hW hw hwB hm hmB hE hHeat hMul
  let μ := round n
  have hn₀ : 0 < n := by omega
  let F := (weightedGraphShift hn₀ p h.1.continuous (mul_pos hδ.1 hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let de := roundH2Gradient F-dw
  let q := m*e
  let dq x := e x • dm x+m x • de x
  let E := ∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ
  let J₀ := s*(∫ x,‖dw x‖^2 ∂μ)+(∫ x,⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ)
  let J := J₀+E
  let L := δ*s*J
  let D := K*δ*s*J
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
  let G := ‖roundH2Gradient y‖
  have hE₀ : 0 ≤ E := integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  have hJ₀ : 0 ≤ J₀ := add_nonneg (mul_nonneg hs.le (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _))
  have hJm : J₀ ≤ J := le_add_of_nonneg_right hE₀
  have hEm : E ≤ J := le_add_of_nonneg_left hJ₀
  have hL₀ : 0 ≤ L := mul_nonneg (mul_nonneg hδ.1.le hs.le) (add_nonneg hJ₀ hE₀)
  have hLU : δ*s*J₀ ≤ L := mul_le_mul_of_nonneg_left hJm (mul_nonneg hδ.1.le hs.le)
  have hRU : 0 ≤ R*δ*s := mul_nonneg (mul_nonneg hR hδ.1.le) hs.le
  obtain ⟨hZ₀,hG₀,hN₀⟩ := actual_residual_graph_budget hn₀ p h hs hδ ht W hW hw hwB
  change ‖Z‖^2+normalDefect ρ A e ≤ δ*s*J₀ at hZ₀
  change (s*Real.sqrt t*G)^2 ≤ δ*s*J₀ at hG₀
  have hZ : ‖Z‖ ≤ Real.sqrt L := by
    have hz := Real.sqrt_le_sqrt ((le_add_of_nonneg_right hN₀).trans (hZ₀.trans hLU) :
      ‖Z‖^2 ≤ L)
    rw [Real.sqrt_sq (norm_nonneg _)] at hz
    exact hz
  have hG : s*Real.sqrt t*G ≤ Real.sqrt L := by
    have hg := Real.sqrt_le_sqrt (hG₀.trans hLU)
    rw [Real.sqrt_sq (by positivity)] at hg
    exact hg
  obtain ⟨he,heB,-⟩ := actual_second_marker_residual_jet hn₀ p h hs hδ.1 W hW hw hwB
  have heρ : MemLp (ρ*e) 2 μ := by
    have hρ : ∀ᵐ x ∂μ, |ρ x| ≤ p.upper :=
      (round_support n).mono fun x hx => by
        rw [abs_of_nonneg (h.2.2.2 x hx).1.le]
        exact p.le_upper x hx
    exact memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable he.1 hρ
  have hQ : VolumeHOne q dq := volumeHOne_mul_bounded hm he hB (by norm_num) hmB heB
  have hT (Y : Amb n → Amb n) (hY : ContDiff ℝ ∞ Y)
      (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
      (∫ x,‖dm x‖^2*‖Y x‖^2 ∂μ) ≤ (3*C)*roundFieldCost n t Y := by
    apply round_integrable_multiplier_to_tangent hn₀ ht.1 ht.2 hC
      (hm.2.1.integrable_norm_pow (p := 2) (by norm_num)) ?_ hY hTan
    intro η hη
    simpa only [mul_comm (‖dm _‖^2)] using hMul hη
  have hScale {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (a*δ*s) = Real.sqrt a*Real.sqrt (δ*s) := by
    rw [mul_assoc,Real.sqrt_mul ha]
  have hMass : Real.sqrt E*Real.sqrt (δ*s) ≤ Real.sqrt L := by
    rw [← Real.sqrt_mul hE₀,mul_comm E (δ*s)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEm (mul_nonneg hδ.1.le hs.le))
  have h1a : Real.sqrt E*Real.sqrt (3*(R*δ*s)/β) ≤ Real.sqrt (3*R/β)*Real.sqrt L := by
    rw [show 3*(R*δ*s)/β=(3*R/β)*δ*s by ring,hScale (div_nonneg (mul_nonneg (by norm_num) hR) hβ.le)]
    exact (le_of_eq (by ring : _ = Real.sqrt (3*R/β)*(Real.sqrt E*Real.sqrt (δ*s)))).trans
      (mul_le_mul_of_nonneg_left hMass (Real.sqrt_nonneg _))
  have h2a : Real.sqrt (2*E)*Real.sqrt (2*(R*δ*s)/β) ≤
      (Real.sqrt 2*Real.sqrt (2*R/β))*Real.sqrt L := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),show 2*(R*δ*s)/β=(2*R/β)*δ*s by ring,
      hScale (div_nonneg (mul_nonneg (by norm_num) hR) hβ.le)]
    exact (le_of_eq (by ring : _ = (Real.sqrt 2*Real.sqrt (2*R/β))*(Real.sqrt E*Real.sqrt (δ*s)))).trans
      (mul_le_mul_of_nonneg_left hMass (by positivity))
  have hBK : B^2 ≤ K := le_add_of_nonneg_right (sq_nonneg _) |>.trans
    (le_add_of_nonneg_right (sq_nonneg _))
  have hc₁K : c₁^2 ≤ K := (le_add_of_nonneg_left (sq_nonneg B)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hc₂K : c₂^2 ≤ K := le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hPow {x W₀ c : ℝ} (hW₀ : 0 ≤ W₀) (hc : 0 ≤ c) (hcK : c^2 ≤ K)
      (hx : |x| ≤ (c*Real.sqrt L)*Real.sqrt W₀) : x^2 ≤ D*W₀ := by
    have hA := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hL₀,Real.sq_sqrt hW₀] at hA
    exact hA.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK hL₀) hW₀).trans_eq
      (by unfold L D; ring))
  change normalDefect ρ A q ≤ D ∧ _ ∧ _
  refine ⟨?_,?_,hQ,?_⟩
  · exact (normal_defect_product_le hn₀ h heρ hm.1.aestronglyMeasurable hmB).trans
      ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg ‖Z‖)).trans
        (hZ₀.trans hLU)) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hBK hL₀).trans_eq (by unfold D L; ring)))
  · intro Y hY hTan
    have hAct := actual_second_marker_residual_current_bound hn₀ p h hs hδ.1 hB (mul_nonneg (by norm_num) hC)
      ht.1 ht.2 hRU W hW hw hwB hm hmB hE hHeat hY hTan (hT Y hY hTan)
    apply hPow (integral_nonneg fun x => add_nonneg
      (mul_nonneg (inv_nonneg.mpr ht.1.le) (sq_nonneg (‖Y x‖))) (sq_nonneg _)) hc₁ hc₁K
    refine hAct.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg (2*(3*C+B^2)))
    have h₂ := mul_le_mul_of_nonneg_left hG hB
    have hh : Real.sqrt (2*(3*C+B^2))*‖Z‖+B*(s*Real.sqrt t*G)+
        Real.sqrt E*Real.sqrt (3*(R*δ*s)/β) ≤ c₁*Real.sqrt L :=
      (add_le_add (add_le_add h₁ h₂) h1a).trans_eq (by unfold c₁; ring)
    change Real.sqrt (2*(3*C+B^2))*‖Z‖+s*B*Real.sqrt t*G+
      Real.sqrt E*Real.sqrt (3*(R*δ*s)/β) ≤ c₁*Real.sqrt L
    rw [show s*B*Real.sqrt t*G = B*(s*Real.sqrt t*G) by ring]
    exact hh
  · intro curl Y hY hTan
    change (roundRankThreePair n
      (weakAnnulusNormalCurl hn₀ h (hQ.1.toLp q) (hQ.2.1.toLp dq)) Y)^2 ≤ _
    rw [weakAnnulusNormalCurl_pair hn₀ h hQ Y]
    have hAct := actual_second_marker_residual_curl_bound hn p h hs hδ.1 hB hC ht.1 ht.2 hRU
      W hW hw hwB hm hmB hE hHeat hMul hY hTan
    apply hPow (integral_nonneg fun x => add_nonneg
      (mul_nonneg (inv_nonneg.mpr ht.1.le) (sq_nonneg (‖Y x‖))) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hc₂ hc₂K
    refine hAct.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 3*B*Real.sqrt 10+2*Real.sqrt (2*C))
    have h₂ := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2*B)
    have hh : (3*B*Real.sqrt 10+2*Real.sqrt (2*C))*‖Z‖+(2*B)*(s*Real.sqrt t*G)+
        Real.sqrt (2*E)*Real.sqrt (2*(R*δ*s)/β) ≤ c₂*Real.sqrt L :=
      (add_le_add (add_le_add h₁ h₂) h2a).trans_eq (by unfold c₂; ring)
    change (3*B*Real.sqrt 10+2*Real.sqrt (2*C))*‖Z‖+2*s*B*Real.sqrt t*G+
      Real.sqrt (2*E)*Real.sqrt (2*(R*δ*s)/β) ≤ c₂*Real.sqrt L
    rw [show 2*s*B*Real.sqrt t*G = (2*B)*(s*Real.sqrt t*G) by ring]
    exact hh

end YauGap.Endpoint
