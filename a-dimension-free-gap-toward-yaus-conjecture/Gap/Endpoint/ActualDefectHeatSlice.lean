module

public import Gap.Endpoint.DefectCutoffSliceCosts
public import Gap.Endpoint.DefectCutoffTrace

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection Recovery
open scoped ENNReal Topology ContDiff InnerProductSpace

private theorem defect_heat_scalar_bound {n : ℕ} (hn : 0 < n) {p : Amb n → ℝ}
    (hp : ContDiff ℝ ∞ p) (t : ℝ) :
    (∫ x,t⁻¹*(p x)^2+‖gradS p x‖^2 ∂round n) =
      t⁻¹*(∫ x,(p x)^2 ∂round n)+∫ x,‖gradS p x‖^2 ∂round n := by
  have hpI : Integrable (fun x => (p x)^2) (round n) := (isotropic_round_stress hn).integrable (hp.continuous.pow 2)
  have hDI : Integrable (fun x => ‖gradS p x‖^2) (round n) :=
    (isotropic_round_stress hn).integrable ((contDiff_gradS hp).continuous.norm.pow 2)
  rw [integral_add (hpI.const_mul t⁻¹) hDI,integral_const_mul]

private theorem defect_heat_vector_bound {n : ℕ} (hn : 0 < n) {p : Amb n → ℝ}
    (hp : ContDiff ℝ ∞ p) (t : ℝ) :
    roundFieldCost n t (gradS p) =
      t⁻¹*(∫ x,‖gradS p x‖^2 ∂round n)+∫ x,hsSq (hessS p x) ∂round n := by
  have h := (contDiff_gradS hp).continuous
  have hCov := (contDiff_covD (contDiff_gradS hp)).continuous
  have hT : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hpI : Integrable (fun x => ‖gradS p x‖^2) (round n) := (isotropic_round_stress hn).integrable (h.norm.pow 2)
  have hDI : Integrable (fun x => hsSq (hessS p x)) (round n) :=
    (isotropic_round_stress hn).integrable ((hT.comp hCov).norm.pow 2)
  change (∫ x,t⁻¹*‖gradS p x‖^2+hsSq (hessS p x) ∂round n) = _
  rw [integral_add (hpI.const_mul t⁻¹) hDI,integral_const_mul]

/-- Local (P:24) costs for the actual heat of an arbitrary measurable
exceptional center set. The constants are fixed before the dimension.
The only remaining exterior input is the two true (P:22) wedges. -/
theorem actual_defect_heat_slice {a ε B D Hmass Hgrad K : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad) (hK : 1 ≤ K)
    (χ Φ ζ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≤ a, χ y=0)
    (hProf : ∀ y, |χ y| ≤ K ∧ |deriv χ y| ≤ K ∧ |Φ y| ≤ K ∧ |deriv Φ y| ≤ K ∧
      |ζ y| ≤ K ∧ |deriv ζ y| ≤ K) :
    ∃ C ≥ 0, ∀ {n : ℕ} (_hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      (_pair : SmoothPair ρ A) {s t : ℝ} (_hs : 0 < s) (_ht : 0 < t) (_ht₁ : t ≤ 1)
      (S : Set (Amb n)) (_hS : MeasurableSet S) (F J H : RoundDomain n)
      (_hF : ∀ᵐ x ∂round n, roundH2Value F x ∈ Icc 0 1)
      (_hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ B)
      (_hH : ∀ᵐ x ∂round n, |roundH2Value H x| ≤ B)
      (_hJL : ∀ᵐ x ∂round n, |roundH2D n J x| ≤ D*ρ x/s)
      (_hHL : ∀ᵐ x ∂round n, |roundH2D n H x| ≤ D*ρ x/s)
      (_hFmass : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y)^2/s) x ≤ ENNReal.ofReal Hmass)
      (_hFgrad : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ‖roundH2Gradient F y‖^2) x ≤ ENNReal.ofReal Hgrad),
      let p := heatApply (Heat.kernel n) (ε*t) (S.indicator (fun _ => (1 : ℝ)))
      let X := (s/t^2)*(round n).real S
      ∃ q : Form n, ∃ d : Two n,
        (q =ᵐ[round n] fun x => (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x) ∧
        (d =ᵐ[round n] fun x => wedgeComponents (defectCoefficientGradient Φ ζ J H x)
          (defectCutoffGradient χ F p x)) ∧ Exterior q d ∧
        (s/t)*‖q‖^2 ≤ C*X ∧
        intrinsic ρ A q ≤ C*(X+∫ x,⟪A x (roundH2Gradient F x),roundH2Gradient F x⟫_ℝ ∂weighted ρ) ∧
        s*‖d‖^2 ≤ C*(X+s*((∫ x,‖wedgeComponents (roundH2Gradient J x) (roundH2Gradient F x)‖^2 ∂round n)+
          ∫ x,‖wedgeComponents (roundH2Gradient H x) (roundH2Gradient F x)‖^2 ∂round n)) := by
  obtain ⟨Cχ,hCχ,hFixed⟩ := defect_fixed_gradient_trace ha hχ hχc hχB hχ₀
  let β := 1-Real.exp (-1)
  let A₀ := 1+2/ε+4/ε^2
  let C₀ := Hgrad/β+1
  let C₁ := 3*(a^2)⁻¹*Hmass/β
  let C₂ := 3*(2*B*D*(((a^2)⁻¹*Hmass)/β)+8*B^2*((Cχ^2*Hgrad)/β+1))
  let cv := 2*K^6*C₀*A₀
  let ct := 2*K^6*(1+C₁*A₀)
  let cd := 16*K^6*(1+2*C₂*A₀)
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hB₀ := zero_le_one.trans hB
  have hK₀ := zero_le_one.trans hK
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hcv : 0 ≤ cv := by unfold cv; positivity
  have hct : 0 ≤ ct := by unfold ct; positivity
  have hcd : 0 ≤ cd := by unfold cd; positivity
  refine ⟨cv+ct+cd,by positivity,?_⟩
  intro n hn ρ A pair s t hs ht ht₁ S hS F J H hF hJ hH hJL hHL hFmass hFgrad
  let vol := round n
  let τ := weighted ρ
  let f : RoundL2 n := indicatorConstLp 2 hS.nullMeasurableSet (measure_ne_top vol S) (1 : ℝ)
  let p := heatApply (Heat.kernel n) (ε*t) (S.indicator (fun _ => (1 : ℝ)))
  let X := (s/t^2)*vol.real S
  let Fd := roundH2Gradient F
  let Jd := roundH2Gradient J
  let Hd := roundH2Gradient H
  let Ep := roundFieldCost n t (gradS p)
  let Vp := ∫ x,t⁻¹*(p x)^2+‖gradS p x‖^2 ∂vol
  let wJ := ∫ x,‖wedgeComponents (Jd x) (Fd x)‖^2 ∂vol
  let wH := ∫ x,‖wedgeComponents (Hd x) (Fd x)‖^2 ∂vol
  let eF := ∫ x,⟪A x (Fd x),Fd x⟫_ℝ ∂τ
  have hεt := mul_pos hε ht
  have hEq : heatApply (Heat.kernel n) (ε*t) f = p :=
    heatApply_congr_ae_of_ne_zero (Heat.kernel n) hεt.ne' indicatorConstLp_coeFn
  have hp : ContDiff ℝ ∞ p := hEq ▸ roundHeatL2_smooth (Heat.actual_heat_kernel hn) hεt f
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hf : ∀ᵐ x ∂vol, f x ∈ Icc 0 1 := by
    have he : f =ᵐ[vol] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    filter_upwards [he] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp [indicator_of_mem hxS]
    · simp [indicator_of_notMem hxS]
  have hp₁ : ∀ᵐ x ∂vol, p x ∈ Icc 0 1 := by
    filter_upwards [round_support n] with x hx
    rw [← hEq]
    refine ⟨round_heat_apply_nonnegative_ae hn hεt hx (hf.mono fun _ h => h.1),?_⟩
    exact (round_heat_apply_mono_ae hn hεt hx hi (integrable_const _) (hf.mono fun _ h => h.2)).trans_eq
      (round_heat_apply_const hn hεt.le hx 1)
  have hFB : ∀ᵐ x ∂vol, |roundH2Value F x| ≤ B := hF.mono fun _ hx => by
    rw [abs_of_nonneg hx.1]; exact hx.2.trans hB
  obtain ⟨q,d,hq,hd,hExt,hV,hT,hDcost⟩ := actual_defect_cutoff_slice_costs hn pair F J H hB₀
    hFB hJ hH hp hp₁ χ Φ ζ hχ hΦ hζ hχc hΦc hζc hK hProf
  have hHbudget := actual_exceptional_center_heat_budget hn S hS ht hs.le hε
  have hSum : (s/t)*Vp+s*Ep ≤ A₀*X := by
    rw [show Vp = _ from defect_heat_scalar_bound hn hp t,show Ep = _ from defect_heat_vector_bound hn hp t]
    exact hHbudget
  have hVp : 0 ≤ Vp := integral_nonneg fun _ => add_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)) (sq_nonneg _)
  have hEp : 0 ≤ Ep := integral_nonneg fun _ => add_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)) (sq_nonneg _)
  have hVe := (le_add_of_nonneg_right (mul_nonneg hs.le hEp)).trans hSum
  have hEe := (le_add_of_nonneg_left (mul_nonneg (div_nonneg hs.le ht.le) hVp)).trans hSum
  have hEF : 0 ≤ eF := integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  have hX : 0 ≤ X := mul_nonneg (div_nonneg hs.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hPF : (∫ x,‖Fd x‖^2*(p x)^2 ∂vol) ≤ (Hgrad/β)*Vp :=
    round_positive_trace_integrable hn ((Lp.memLp Fd).integrable_norm_pow (p := 2) (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _) hp ht hGrad hFgrad
  have hpg : (∫ x,‖gradS p x‖^2 ∂vol) ≤ Vp := by
    rw [show Vp = _ from defect_heat_scalar_bound hn hp t]
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg fun _ => sq_nonneg _))
  have hSqrTrace := defect_marker_stress_trace hn pair hp ha hs ht ht₁ hMass F hF hχ.continuous hχB hχ₀ hFmass
  have hρ : ∀ᵐ x ∂vol, 0 ≤ ρ x := (round_support n).mono fun x hx => (pair.2.2.2 x hx).1.le
  have hTJ := hFixed hn pair.1.continuous hs ht ht₁ hB₀ hD hMass hGrad hρ hp F J hF hJ hJL hFmass hFgrad
  have hTH := hFixed hn pair.1.continuous hs ht ht₁ hB₀ hD hMass hGrad hρ hp F H hF hH hHL hFmass hFgrad
  change _ ≤ C₂*Ep at hTJ hTH
  change _ ≤ C₁*(s*Ep) at hSqrTrace
  refine ⟨q,d,hq,hd,hExt,?_,?_,?_⟩
  · have hPQ : (∫ x,(p x)^2*‖Fd x‖^2 ∂vol) ≤ (Hgrad/β)*Vp := by
      simpa only [mul_comm ((p _)^2)] using hPF
    have hQ := hV.trans (mul_le_mul_of_nonneg_left (add_le_add hPQ hpg) (by positivity))
    calc
      _ ≤ (2*K^6*C₀)*((s/t)*Vp) := (mul_le_mul_of_nonneg_left hQ (div_nonneg hs.le ht.le)).trans_eq
        (by unfold C₀; ring)
      _ ≤ cv*X := (mul_le_mul_of_nonneg_left hVe (show 0 ≤ 2*K^6*C₀ by positivity)).trans_eq (by unfold cv; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hct,hcd]) hX
  · have hQ := hT.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hSqrTrace) (by positivity))
    calc
      _ ≤ 2*K^6*(eF+C₁*(A₀*X)) := hQ.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEe hC₁)) (by positivity))
      _ ≤ ct*(X+eF) := by
        unfold ct
        rw [mul_assoc (2*K^6)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h₁ := mul_nonneg (mul_nonneg hC₁ hA₀) hEF
        nlinarith only [h₁,hX]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hcv,hcd]) (add_nonneg hX hEF)
  · have hQ := hDcost.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hTJ) hTH) (by positivity))
    have hW : 0 ≤ s*(wJ+wH) := mul_nonneg hs.le
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    calc
      _ ≤ 16*K^6*(s*(wJ+wH)+2*C₂*(s*Ep)) :=
        (mul_le_mul_of_nonneg_left hQ hs.le).trans_eq (by ring)
      _ ≤ 16*K^6*(s*(wJ+wH)+2*C₂*(A₀*X)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEe (by positivity))) (by positivity)
      _ ≤ cd*(X+s*(wJ+wH)) := by
        unfold cd
        rw [mul_assoc (16*K^6)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ 2*C₂ by positivity) hA₀) hW
        nlinarith only [h₁,hX]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hcv,hct]) (add_nonneg hX hW)

end YauGap.Endpoint
