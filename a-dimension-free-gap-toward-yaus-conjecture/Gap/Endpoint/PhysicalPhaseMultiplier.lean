module

public import Gap.Endpoint.PhysicalMajorantMultiplier
public import Gap.Endpoint.PhaseTangentMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

private theorem phase_gradient_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {dp df : E} {p c c' k M B : ℝ}
    (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (hM : 0 < M)
    (hCap : p ≠ 0 → M ≤ B) :
    ‖(p*(c'*k)) • df+c • dp‖^2 ≤ 2*‖dp‖^2+2*k^2*B^2*(p^2*‖df‖^2/M^2) := by
  let U := (p*(c'*k)) • df
  let V := c • dp
  have hT := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
  have hV : ‖V‖^2 ≤ ‖dp‖^2 := by
    simp only [V,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs,one_pow] at h
    exact mul_le_of_le_one_left (sq_nonneg _) h
  have hCU : c'^2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hc' 2
  have hU : ‖U‖^2 ≤ k^2*B^2*(p^2*‖df‖^2/M^2) := by
    by_cases hp : p = 0
    · simp [U,hp]
    have hB : M^2 ≤ B^2 := pow_le_pow_left₀ hM.le (hCap hp) 2
    have hn : 0 ≤ p^2*k^2*‖df‖^2 := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hCU hn
    have h₂ := mul_le_mul_of_nonneg_left hB hn
    simp only [U,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [show k^2*B^2*(p^2*‖df‖^2/M^2) = (p^2*k^2*‖df‖^2*B^2)/M^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos hM)).2
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg M),h₂]
  change ‖U+V‖^2 ≤ _
  nlinarith only [hT,hU,hV,sq_nonneg (‖U‖-‖V‖)]

/-- (P:17) for the genuine weak first jet of either real component of
a phase on a physical cutoff. The majorant is capped only on the
nonzero set of the cutoff. -/
theorem physical_weak_phase_scalar_multiplier {n : ℕ} (hn : 0 < n)
    {ρ ζ f : Amb n → ℝ} {dζ : Amb n → Amb n} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s t Hmass Hgrad : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
    (a b c : RoundDomain n)
    (hab : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hbc : weightedH2X p h.1.continuous s b = weightedH2Value p c)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂weighted ρ, |weightedH2Value p a x| ≤ B)
    (hb : ∀ᵐ x ∂weighted ρ, |weightedH2Value p b x| ≤ B)
    (hc : ∀ᵐ x ∂weighted ρ, |weightedH2Value p c x| ≤ B)
    (hf : ContDiff ℝ ∞ f) (hFa : roundH2Gradient a =ᵐ[round n] gradS f)
    (hζ : VolumeHOne ζ dζ) (hζB : ∀ᵐ x ∂round n, |ζ x| ≤ 1)
    (hρHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(ζ y)^2) x ≤
      ENNReal.ofReal (s*Hmass))
    (hζHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ‖dζ y‖^2) x ≤
      ENNReal.ofReal Hgrad)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hq₀ : ∀ v, |q v| ≤ 1) (hq₁ : ∀ v, |deriv q v| ≤ 1)
    {k K : ℝ} (hCap : ∀ᵐ x ∂round n, ζ x ≠ 0 →
      roundH2Value (actualAmplitudeMajorant hn p h hs a b c) x ≤ K) :
    let m x := ζ x*q (k*f x)
    let dm x := (ζ x*(deriv q (k*f x)*k)) • gradS f x+q (k*f x) • dζ x
    let β := 1-Real.exp (-1)
    let D := 18*Hmass/β+80*(Hgrad/β+1)
    VolumeHOne m dm ∧
      ∀ Z : Amb n → ℝ, ContDiff ℝ ∞ Z →
        (∫ x, ‖dm x‖^2*(Z x)^2 ∂round n) ≤
          2*(Hgrad/β+k^2*K^2*D)*(∫ x,t⁻¹*Z x^2+‖gradS Z x‖^2 ∂round n) := by
  let μ := round n
  let fₖ : Amb n → ℝ := k • f
  let φ := q ∘ fₖ
  let dm x := (ζ x*(deriv q (k*f x)*k)) • gradS f x+q (k*f x) • dζ x
  let M := actualAmplitudeMajorant hn p h hs a b c
  let β := 1-Real.exp (-1)
  let D := 18*Hmass/β+80*(Hgrad/β+1)
  let P x := ‖dζ x‖^2
  let R x := ζ x^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2
  let V x := ‖dm x‖^2
  let C := 2*(Hgrad/β+k^2*K^2*D)
  have hfₖ : ContDiff ℝ ∞ fₖ := hf.const_smul k
  have hφ : ContDiff ℝ ∞ φ := hq.comp hfₖ
  have hgrad (x : Amb n) : gradS φ x = (deriv q (k*f x)*k) • gradS f x := by
    unfold φ
    rw [round_gradient_chain (hfₖ.differentiable (by simp)) (hq.differentiable (by simp))]
    rw [show gradS fₖ = k • gradS f from gradS_smul k hf]
    change deriv q (k*f x) • (k • gradS f x) = _
    rw [smul_smul]
  have hJet : VolumeHOne (fun x => ζ x * q (k*f x)) dm := by
    have hh := volumeHOne_mul_smooth hζ hφ
    refine volumeHOne_congr_ae hh (Eventually.of_forall fun _ => rfl) ?_
    exact Eventually.of_forall fun x => by
      change φ x • dζ x+ζ x • gradS φ x = dm x
      rw [hgrad,smul_smul,add_comm]
      rfl
  have hP : Integrable P μ := hζ.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hR : Integrable R μ := by
    have hMb := actual_majorant_bounded_away_from_zero hn p h hs a b c ha hb hc
    let u x := ζ x/(roundH2Value M x)
    have huB : ∀ᵐ x ∂μ, |u x| ≤ 1 := by
      filter_upwards [hMb,hζB] with x hx hy
      change |ζ x/(roundH2Value M x)| ≤ 1
      rw [abs_div,abs_of_nonneg (zero_le_one.trans hx.1),div_le_iff₀ (zero_lt_one.trans_le hx.1),one_mul]
      exact hy.trans hx.1
    have hu : AEStronglyMeasurable u μ :=
      (hζ.1.aestronglyMeasurable.aemeasurable.div
        (Lp.aestronglyMeasurable (roundH2Value M)).aemeasurable).aestronglyMeasurable
    have hG := memLp_round_bdd_smul hu (Lp.memLp (roundH2Gradient a)) huB
    exact (hG.integrable_norm_pow (p := 2) (by norm_num)).congr (Eventually.of_forall fun x => by
      change ‖u x • roundH2Gradient a x‖^2 = R x
      simp only [u,R,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv]
      ring)
  have hV : Integrable V μ := hJet.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hPt : ∀ᵐ x ∂μ, V x ≤ 2*P x+2*k^2*K^2*R x := by
    filter_upwards [hCap,hFa,actual_majorant_bounded_away_from_zero hn p h hs a b c ha hb hc]
      with x hMx he hBnd
    have hp := phase_gradient_sq (hc := hq₀ (k*f x)) (hc' := hq₁ (k*f x))
      (dp := dζ x) (df := gradS f x) (p := ζ x) (k := k)
      (hM := zero_lt_one.trans_le hBnd.1) hMx
    change V x ≤ 2*P x+2*k^2*K^2*(ζ x^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2)
    rw [he]
    exact hp
  have hScalar (Z : Amb n → ℝ) (hZ : ContDiff ℝ ∞ Z) :
      (∫ x,V x*Z x^2 ∂μ) ≤ C*∫ x,t⁻¹*Z x^2+‖gradS Z x‖^2 ∂μ := by
    let E := ∫ x,t⁻¹*Z x^2+‖gradS Z x‖^2 ∂μ
    obtain ⟨Bz,hBz⟩ := norm_ae_bounded_round (round_support n) (hZ.continuous.pow 2).continuousOn
    have hVZ : Integrable (fun x => V x*Z x^2) μ :=
      hV.mul_bdd (hZ.continuous.pow 2).aestronglyMeasurable hBz
    have hPZ : Integrable (fun x => P x*Z x^2) μ :=
      hP.mul_bdd (hZ.continuous.pow 2).aestronglyMeasurable hBz
    have hRZ : Integrable (fun x => R x*Z x^2) μ :=
      hR.mul_bdd (hZ.continuous.pow 2).aestronglyMeasurable hBz
    have hTraceP : (∫ x,P x*Z x^2 ∂μ) ≤ (Hgrad/β)*E :=
      round_positive_trace_integrable hn hP (Eventually.of_forall fun x => sq_nonneg _)
        hZ ht hGrad hζHeat
    have hTraceR : (∫ x,R x*Z x^2 ∂μ) ≤ D*E :=
      (physical_majorant_cutoff_multiplier hn p h hs ht hMass hGrad a b c hab hbc
        hB ha hb hc hζ hζB hZ hρHeat hζHeat).2
    have hI := integral_mono_ae hVZ ((hPZ.const_mul 2).add (hRZ.const_mul (2*k^2*K^2)))
      (hPt.mono fun x hx => (mul_le_mul_of_nonneg_right hx (sq_nonneg (Z x))).trans_eq (by
        change (2*P x+2*k^2*K^2*R x)*Z x^2 = 2*(P x*Z x^2)+(2*k^2*K^2)*(R x*Z x^2)
        ring))
    change (∫ x,V x*Z x^2 ∂μ) ≤
      ∫ x,2*(P x*Z x^2)+(2*k^2*K^2)*(R x*Z x^2) ∂μ at hI
    rw [integral_add (hPZ.const_mul 2) (hRZ.const_mul (2*k^2*K^2)),
      integral_const_mul,integral_const_mul] at hI
    exact hI.trans ((add_le_add (mul_le_mul_of_nonneg_left hTraceP (by norm_num))
      (mul_le_mul_of_nonneg_left hTraceR (by positivity))).trans_eq (by unfold C; ring))
  exact ⟨hJet,hScalar⟩

/-- (P:17) for the genuine weak first jet of either real component of
a phase on a physical cutoff. The majorant is capped only on the
nonzero set of the cutoff. -/
theorem physical_weak_phase_tangent_multiplier {n : ℕ} (hn : 0 < n)
    {ρ ζ f : Amb n → ℝ} {dζ : Amb n → Amb n} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s t Hmass Hgrad : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
    (a b c : RoundDomain n)
    (hab : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hbc : weightedH2X p h.1.continuous s b = weightedH2Value p c)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂weighted ρ, |weightedH2Value p a x| ≤ B)
    (hb : ∀ᵐ x ∂weighted ρ, |weightedH2Value p b x| ≤ B)
    (hc : ∀ᵐ x ∂weighted ρ, |weightedH2Value p c x| ≤ B)
    (hf : ContDiff ℝ ∞ f) (hFa : roundH2Gradient a =ᵐ[round n] gradS f)
    (hζ : VolumeHOne ζ dζ) (hζB : ∀ᵐ x ∂round n, |ζ x| ≤ 1)
    (hρHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(ζ y)^2) x ≤
      ENNReal.ofReal (s*Hmass))
    (hζHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ‖dζ y‖^2) x ≤
      ENNReal.ofReal Hgrad)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hq₀ : ∀ v, |q v| ≤ 1) (hq₁ : ∀ v, |deriv q v| ≤ 1)
    {k K : ℝ} (hCap : ∀ᵐ x ∂round n, ζ x ≠ 0 →
      roundH2Value (actualAmplitudeMajorant hn p h hs a b c) x ≤ K)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    let m x := ζ x*q (k*f x)
    let dm x := (ζ x*(deriv q (k*f x)*k)) • gradS f x+q (k*f x) • dζ x
    let β := 1-Real.exp (-1)
    let D := 18*Hmass/β+80*(Hgrad/β+1)
    VolumeHOne m dm ∧
      (∫ x, ‖dm x‖^2*‖Y x‖^2 ∂round n) ≤
        6*(Hgrad/β+k^2*K^2*D)*roundFieldCost n t Y := by
  let dm x := (ζ x*(deriv q (k*f x)*k)) • gradS f x+q (k*f x) • dζ x
  let β := 1-Real.exp (-1)
  let D := 18*Hmass/β+80*(Hgrad/β+1)
  let C := 2*(Hgrad/β+k^2*K^2*D)
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC : 0 ≤ C := by unfold C D; positivity
  obtain ⟨hJet,hScalar⟩ := physical_weak_phase_scalar_multiplier hn p h hs ht hMass hGrad a b c hab hbc hB
    ha hb hc hf hFa hζ hζB hρHeat hζHeat hq hq₀ hq₁ hCap
  have hV : Integrable (fun x => ‖dm x‖^2) (round n) :=
    hJet.2.1.integrable_norm_pow (p := 2) (by norm_num)
  exact ⟨hJet,(round_integrable_multiplier_to_tangent hn ht ht₁ hC hV hScalar hY hTan).trans_eq (by
    unfold C
    ring)⟩

end YauGap.Endpoint
