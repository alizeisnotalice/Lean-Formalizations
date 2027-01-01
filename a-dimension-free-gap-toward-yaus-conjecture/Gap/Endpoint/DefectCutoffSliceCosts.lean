module

public import Gap.Endpoint.DefectCutoffPointwise
public import Gap.Endpoint.WeakExteriorTermwise

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- Separate round, intrinsic and exterior costs of the exact physical
(P:24) form. The two exterior wedges are the (P:22) wedges, and only
the heat-gradient terms require the (P:20) multipliers. -/
theorem actual_defect_cutoff_slice_costs (hn : 0 < n)
    {ρ p : Amb n → ℝ} {A : Amb n → End n} (pair : SmoothPair ρ A)
    (F J H : RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ x ∂round n, |roundH2Value F x| ≤ B)
    (hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ B)
    (hH : ∀ᵐ x ∂round n, |roundH2Value H x| ≤ B)
    (hp : ContDiff ℝ ∞ p) (hp₁ : ∀ᵐ x ∂round n, p x ∈ Icc 0 1)
    (χ Φ ζ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ)
    {K : ℝ} (hK : 1 ≤ K)
    (hProf : ∀ y, |χ y| ≤ K ∧ |deriv χ y| ≤ K ∧ |Φ y| ≤ K ∧ |deriv Φ y| ≤ K ∧
      |ζ y| ≤ K ∧ |deriv ζ y| ≤ K) :
    ∃ q : Form n, ∃ d : Two n,
      (q =ᵐ[round n] fun x => (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x) ∧
      (d =ᵐ[round n] fun x => wedgeComponents (defectCoefficientGradient Φ ζ J H x)
        (defectCutoffGradient χ F p x)) ∧ Exterior q d ∧
      ‖q‖^2 ≤ 2*K^6*((∫ x,(p x)^2*‖roundH2Gradient F x‖^2 ∂round n)+
        ∫ x,‖gradS p x‖^2 ∂round n) ∧
      intrinsic ρ A q ≤ 2*K^6*((∫ x,⟪A x (roundH2Gradient F x),roundH2Gradient F x⟫_ℝ ∂weighted ρ)+
        ∫ x,(weakProfile F χ x)^2*‖gradS p x‖^2 ∂weighted ρ) ∧
      ‖d‖^2 ≤ 16*K^6*((∫ x,‖wedgeComponents (roundH2Gradient J x) (roundH2Gradient F x)‖^2 ∂round n)+
        (∫ x,‖wedgeComponents (roundH2Gradient H x) (roundH2Gradient F x)‖^2 ∂round n)+
        (∫ x,(weakProfile F χ x)^2*‖roundH2Gradient J x‖^2*‖gradS p x‖^2 ∂round n)+
        ∫ x,(weakProfile F χ x)^2*‖roundH2Gradient H x‖^2*‖gradS p x‖^2 ∂round n) := by
  let vol := round n
  let τ := weighted ρ
  let pD x := ‖gradS p x‖^2
  let Fd := roundH2Gradient F
  let Jd := roundH2Gradient J
  let Hd := roundH2Gradient H
  let c := weakProfile F χ
  let _ := pair.2.2.1.1
  let pS x := (p x)^2*‖Fd x‖^2
  let wJ x := ‖wedgeComponents (Jd x) (Fd x)‖^2
  let wH x := ‖wedgeComponents (Hd x) (Fd x)‖^2
  let gJ x := (c x)^2*‖Jd x‖^2*pD x
  let gH x := (c x)^2*‖Hd x‖^2*pD x
  let Ac x := (c x)^2*pD x
  let hτ : τ ≪ vol := withDensity_absolutelyContinuous _ _
  obtain ⟨q,d,hq,hd,hExt⟩ := actual_defect_cutoff_exterior hn F J H hB hF hJ hH hp χ Φ ζ
    hχ hΦ hζ hχc hΦc hζc
  have hVx x (hx : p x ∈ Icc 0 1) :
      let P := (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x
      let D := wedgeComponents (defectCoefficientGradient Φ ζ J H x) (defectCutoffGradient χ F p x)
      ‖P‖^2 ≤ 2*K^6*(pS x+pD x) ∧
      ‖D‖^2 ≤ 16*K^6*(wJ x+wH x+gJ x+gH x) := by
    have h := actual_defect_cutoff_pointwise F J H χ Φ ζ p x hK hx
      (hProf _).1 (hProf _).2.1 (hProf _).2.2.1 (hProf _).2.2.2.1 (hProf _).2.2.2.2.1
      (hProf _).2.2.2.2.2 (A := 0) (by simp) (by simp)
    refine ⟨h.1,h.2.2.trans_eq ?_⟩
    simp only [pD,c,gJ,gH,wJ,wH,Jd,Hd,Fd]
    ring
  have hAτ : ∀ᵐ x ∂τ, ⟪A x (q x),q x⟫_ℝ ≤ 2*K^6*(⟪A x (Fd x),Fd x⟫_ℝ+Ac x) := by
    have hpτ : ∀ᵐ x ∂τ, p x ∈ Icc 0 1 := hτ.ae_le hp₁
    have hqτ : q =ᵐ[τ] fun x => (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x :=
      hτ.ae_le hq
    filter_upwards [hpτ,hqτ,pair.2.2.1.2.2.2.1] with x hx hqx hAx
    rw [hqx]
    exact (actual_defect_cutoff_pointwise F J H χ Φ ζ p x hK hx
      (hProf _).1 (hProf _).2.1 (hProf _).2.2.1 (hProf _).2.2.2.1 (hProf _).2.2.2.2.1
      (hProf _).2.2.2.2.2 hAx.2.2.1 hAx.2.2.2.1).2.1
  have hpDi : Integrable pD vol :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hp).continuous).integrable_norm_pow (p := 2) (by norm_num)
  have hpf : Integrable pS vol := by
    refine ((Lp.memLp Fd).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hp.continuous.pow 2).aestronglyMeasurable (c := 1) ?_
    filter_upwards [hp₁] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hx.1 hx.2
  have hcm : AEStronglyMeasurable c vol := hχ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hcb : ∀ᵐ x ∂vol, ‖(c x)^2‖ ≤ K^2 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (c x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hProf _).1 2
  have hPd : Continuous pD := (contDiff_gradS hp).continuous.norm.pow 2
  obtain ⟨P,hP⟩ := norm_ae_bounded_round (round_support n) hPd.continuousOn
  have hAc : Integrable Ac τ :=
    (pair.2.2.1.integrable hPd).bdd_mul ((hcm.mono_ac hτ).pow 2) (hτ.ae_le hcb)
  have hg (V : Lp (Amb n) 2 vol) : Integrable (fun x => (c x)^2*‖V x‖^2*pD x) vol :=
    (((Lp.memLp V).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hcm.pow 2) hcb).mul_bdd hPd.aestronglyMeasurable hP
  have hFdτ : MemLp Fd 2 τ := by
    obtain ⟨D⟩ := exists_roundDensityBounds pair.1.continuous (fun x hx => (pair.2.2.2 x hx).1)
    exact ((Lp.memLp Fd).smul_measure ENNReal.ofReal_ne_top).mono_measure D.weighted_le
  have hL {U : RoundDomain n} (hU : ∀ᵐ x ∂vol, |roundH2Value U x| ≤ B) :
      MemLp (roundH2Gradient U) 4 vol := by
    obtain ⟨f,hf,hfu,hfl⟩ := bounded_round_heat_graph_approximation hn U hU
    exact (bounded_round_graph_gradient_L4 hn U hB f hf hfu hfl).1
  have hWJ : Integrable wJ vol := (wedgeComponents_memLp (hL hJ) (hL hF)).integrable_norm_pow (p := 2) (by norm_num)
  have hWH : Integrable wH vol := (wedgeComponents_memLp (hL hH) (hL hF)).integrable_norm_pow (p := 2) (by norm_num)
  refine ⟨q,d,hq,hd,hExt,?_,?_,?_⟩
  · rw [lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl,← integral_add hpf hpDi,← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp q).integrable_norm_pow (p := 2) (by norm_num))
      ((hpf.add hpDi).const_mul _) ?_
    filter_upwards [hp₁,hq] with x hx hqx
    rw [hqx]
    exact (hVx x hx).1
  · obtain ⟨D⟩ := exists_roundDensityBounds pair.1.continuous (fun x hx => (pair.2.2.2 x hx).1)
    have hqτ : MemLp (⇑q) 2 τ :=
      ((Lp.memLp q).smul_measure ENNReal.ofReal_ne_top).mono_measure D.weighted_le
    have hFi := weak_stress_energy_integrable pair hFdτ
    rw [intrinsic,← integral_add hFi hAc,← integral_const_mul]
    exact integral_mono_ae (weak_stress_energy_integrable pair hqτ) ((hFi.add hAc).const_mul _) hAτ
  · have hgJ : Integrable gJ vol := hg Jd
    have hgH : Integrable gH vol := hg Hd
    have hSum : (∫ x,(wJ+wH+gJ+gH) x ∂vol) =
        (∫ x,wJ x ∂vol)+(∫ x,wH x ∂vol)+(∫ x,gJ x ∂vol)+∫ x,gH x ∂vol := by
      calc
        _ = (∫ x,(wJ+wH+gJ) x ∂vol)+∫ x,gH x ∂vol := integral_add ((hWJ.add hWH).add hgJ) hgH
        _ = ((∫ x,(wJ+wH) x ∂vol)+∫ x,gJ x ∂vol)+∫ x,gH x ∂vol := by
          exact congrArg (fun a : ℝ => a+∫ x,gH x ∂vol) (integral_add (hWJ.add hWH) hgJ)
        _ = _ := congrArg (fun a : ℝ => a+(∫ x,gJ x ∂vol)+∫ x,gH x ∂vol) (integral_add hWJ hWH)
    rw [lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl]
    change _ ≤ 16*K^6*((∫ x,wJ x ∂vol)+(∫ x,wH x ∂vol)+(∫ x,gJ x ∂vol)+∫ x,gH x ∂vol)
    rw [← hSum,← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp d).integrable_norm_pow (p := 2) (by norm_num))
      ((((hWJ.add hWH).add hgJ).add hgH).const_mul _) ?_
    filter_upwards [hp₁,hd] with x hx hdx
    rw [hdx]
    exact (hVx x hx).2

end YauGap.Endpoint
