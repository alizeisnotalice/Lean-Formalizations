module

public import Gap.Recovery.PositivePerturbationStep
public import Gap.Recovery.PerturbationPicardResidual

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The actual positive perturbation estimate (M:39) for smooth nonnegative
charges. Smooth Picard tests remove the need for a smooth perturbation
fixed point, and their successive stress-energy error tends to zero at
each fixed smooth input. -/
theorem actual_positive_angular_perturbation_smooth (hn : 2 ≤ n)
    {ρ V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V)
    {s l q E H : ℝ} (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hFirst : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (hRatio : Integrable (fun x => ⟪A x (gradS V x),gradS V x⟫_ℝ/V x) (weighted ρ))
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (chargeCurrent ρ A V) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A V)) Y)^2 ≤
        H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let g := 1-Real.exp (-1)
    let c := 16+8/g
    s⁻¹*chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A V ≤
      s⁻¹*(4*normalDefect ρ A V+24*(8+c/2)*E+12*(8+5*c)*H) +
        (4*(1+180/g)+8*(264/g+1))*Real.sqrt q*
          ((∫ x,V x ∂weighted ρ)+(∫ x,⟪A x (gradS V x),gradS V x⟫_ℝ/V x ∂weighted ρ)) := by
  intro g c
  have hn₀ : 0 < n := by omega
  let r := Real.sqrt q
  let C := 264/g+1
  let κ := (2*C*r)⁻¹
  let τ := weighted ρ
  let M := ∫ x,V x ∂τ
  let N := ∫ x,⟪A x (gradS V x),gradS V x⟫_ℝ/V x ∂τ
  let B := s⁻¹*(4*normalDefect ρ A V+24*(8+c/2)*E+12*(8+5*c)*H)
  have hg : 0 < g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hrSq : r^2 = q := Real.sq_sqrt hq.le
  have hr₁ : r ≤ 1 := by exact (Real.sqrt_le_iff).2 ⟨by norm_num,by simpa using hq₁⟩
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [div_nonneg (show (0:ℝ) ≤ 264 by norm_num) hg.le]
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hDen : 0 < 2*C*r := by positivity
  have hκ : 0 < κ := inv_pos.mpr hDen
  have hκq : κ*q ≤ 1/2 := by
    dsimp only [κ]
    rw [inv_mul_eq_div,div_le_iff₀ hDen,← hrSq]
    have he := mul_le_mul_of_nonneg_right (hr₁.trans hC₁) hr.le
    nlinarith only [he]
  have hAbsorb : 264/g*q*κ^2-κ ≤ 0 := by
    have hC' : 264/g ≤ C := by dsimp only [C]; linarith
    have hκ₁ : (264/g*q)*κ ≤ 1 := by
      dsimp only [κ]
      rw [← div_eq_mul_inv,div_le_iff₀ hDen,← hrSq]
      have h1 := mul_le_mul_of_nonneg_right hC' (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hr₁) hC.le
      nlinarith only [h1,h2,mul_nonneg hC.le hr.le]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ₁) hκ.le]
  have hρpos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ ρ x := (h.2.2.2 x hx).1.le
  have hFirst' : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q :=
    (round_support n).mono hFirst
  obtain ⟨U,hU₀,hU,hBounds,hRep,hLap⟩ := smooth_perturbation_picard_sequence hn₀ h.1 hV
    hs hl hκ.le hq.le hκq hρpos hVpos hFirst
  have hResidual := smooth_perturbation_picard_cross_residual hn₀ h hV hs hl hq.le hκ.le hκq hVpos hFirst
    U hU₀ hU hBounds hRep hLap
  let K := fun i x => (1+κ*U i x)*V x
  have hKC (i : ℕ) : ContDiff ℝ ∞ (K i) := (contDiff_const.add (contDiff_const.mul (hU i))).mul hV
  have hRep' (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      U (i+1) x = s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*K i y) x := by
    rw [hRep i x hx]
    congr 1
    refine round_heat_primitive_congr hn₀ hl.le
      ((h.1.continuous.mul hV.continuous).mul (continuous_const.add ((hU i).continuous.const_mul κ)))
      (h.1.continuous.mul (hKC i).continuous) (fun y hy => ?_) hx
    change (ρ y*V y)*(1+κ*U i y) = ρ y*((1+κ*U i y)*V y)
    ring
  have hLap' (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      -s*lapS (U (i+1)) x = ρ x*K i x - heatApply (kernel n) l (fun y => ρ y*K i y) x := by
    have he : (fun y => (ρ y*V y)*(1+κ*U i y)) = fun y => ρ y*K i y := by funext y; unfold K; ring
    have hlap := hLap i x hx
    rw [he] at hlap
    have hpt : (ρ x*V x)*(1+κ*U i x) = ρ x*K i x := by unfold K; ring
    rwa [hpt] at hlap
  let err := fun i => mixedEnergy τ A (K (i+1)) (U ((i+1)+1)-U (i+1))
  have hErr : Tendsto err atTop (𝓝 0) := hResidual.comp (tendsto_add_atTop_nat 1)
  have hSeq (i : ℕ) : s⁻¹*chargeAngularAt hn₀ (Real.toNNReal l) ρ A V ≤
      B+4*(1+180/g)*q*M+(4/κ)*N+2*|err i| := by
    have hQ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        0 ≤ K i x ∧ K i x ≤ 2*V x ∧ 0 ≤ U (i+1) x ∧ U (i+1) x ≤ 2*q := by
      have h1 := mul_nonneg hκ.le (hBounds i x hx).1
      have h2 := mul_le_mul_of_nonneg_left (hBounds i x hx).2 hκ.le
      change 0 ≤ (1+κ*U i x)*V x ∧ (1+κ*U i x)*V x ≤ 2*V x ∧ _
      exact ⟨mul_nonneg (by linarith only [h1]) (hVpos x hx),
        mul_le_mul_of_nonneg_right (by nlinarith only [h2,hκq]) (hVpos x hx),hBounds (i+1) x hx⟩
    have hStep := actual_positive_angular_bound_step hn h hV (hU (i+1)) (hU ((i+1)+1))
      (hKC i).continuous hs hl hl₁ hq.le hκ hκq hE hH hVpos hQ hFirst' (hLap' i) (hRep' (i+1))
      hRatio hDiv hCurl
    let T := ∫ x,V x*⟪A x (gradS (U (i+1)) x),gradS (U (i+1)) x⟫_ℝ ∂τ
    have hT : 0 ≤ T := integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx =>
      mul_nonneg (hVpos x hx) ((h.2.2.2 x hx).2.1.2.2.1 _))
    have hTerm := mul_nonpos_of_nonpos_of_nonneg hAbsorb hT
    change _ ≤ B+4*(1+180/g)*q*M+(264/g*q*κ^2-κ)*T+(4/κ)*N+2*|err i| at hStep
    linarith only [hStep,hTerm]
  have hLimit := (hErr.abs.const_mul (2:ℝ)).const_add (B+4*(1+180/g)*q*M+(4/κ)*N)
  simp only [abs_zero,mul_zero,add_zero] at hLimit
  have hFinal : s⁻¹*chargeAngularAt hn₀ (Real.toNNReal l) ρ A V ≤ B+4*(1+180/g)*q*M+(4/κ)*N :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit hSeq
  have hInv : 4/κ = 8*C*r := by dsimp only [κ]; rw [div_inv_eq_mul]; ring
  rw [hInv] at hFinal
  have hM : 0 ≤ M := integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos)
  have hN : 0 ≤ N := integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx =>
    div_nonneg ((h.2.2.2 x hx).2.1.2.2.1 _) (hVpos x hx))
  have hqr : q ≤ r := by rw [← hrSq]; nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hM' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqr
    (show 0 ≤ 4*(1+180/g) by positivity)) hM
  have heM := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ (8:ℝ) by norm_num) hC.le) hr.le) hM
  have heN := mul_nonneg (mul_nonneg (show 0 ≤ 4*(1+180/g) by positivity) hr.le) hN
  change _ ≤ B+(4*(1+180/g)+8*C)*r*(M+N)
  linarith only [hFinal,hM',heM,heN]

end YauGap.Recovery
