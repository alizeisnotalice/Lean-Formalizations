module

public import Gap.Endpoint.ObstacleProfileCutoff
public import Gap.Endpoint.CommonResolventHeatCutoff

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The actual two-factor activation cutoff from the positive obstacle
and an interior common moving band. Its heat budget and positive source
level are both available for the next weak factor. -/
theorem exists_initial_weak_activation {c ci di Di Ci C a b : ℝ}
    (hc : 0 < c) (hci : c < ci) (hdi : ci < di) (hii : di ≤ Di) (hDi : Di < Ci) (hCi : Ci < C)
    (ha : 0 < a) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    (hφB : ∀ x, φ x ∈ Icc 0 1) (hφ₀ : ∀ x ≤ b+a, φ x = 0) :
    ∃ G ≥ 0, ∃ U ≥ 0, ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
      i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b →
      (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
      ∀ {T t : ℝ}, Transport.Range Q c C T → t ∈ Ioc 0 T →
        let O := Q.component i
        let level := Q.c i*a^4
        let M := 14*(3*(G + D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
          ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U)))
        ∃ ζ : Amb n → ℝ, ContDiff ℝ ∞ ζ ∧
          (∀ y, ‖y‖ = Real.sqrt n → y ∈ centralBand di Di s Q.scale t → ζ y = 1) ∧
          let f := weakProfile O.u φ
          let df := weakProfileGradient O.u φ
          let Lf := weakProfileLaplacian O.u φ
          let v := ζ*f
          let dv y := f y • gradS ζ y+ζ y • df y
          let Lv y := lapS ζ y*f y+Lf y*ζ y+2*⟪gradS ζ y,df y⟫_ℝ
          BoundedWeakRound v dv Lv 1 ∧
            (∀ᵐ y ∂round n, 0 ≤ v y) ∧
            (∀ᵐ y ∂round n, v y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y) ∧
            ∀ x, ‖x‖ = Real.sqrt n →
              positiveHeatPrimitive n t (fun y => 2*|Lv y|+14*‖dv y‖^2) x ≤ ENNReal.ofReal M := by
  have hCii : ci ≤ Ci := hdi.le.trans (hii.trans hDi.le)
  obtain ⟨G,hG,hSmooth⟩ := exists_common_smooth_band_cutoff (hc.trans hci) hdi hii hDi
  obtain ⟨U,hU,D,hD,hProfile⟩ := obstacle_profile_inner_heat_budget hc hci hCii hCi ha hφ hφC hφ₀
  refine ⟨G,hG,U,hU,D,hD,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hOB hX T t B ht
  let O := Q.component i
  let S := centralBand ci Ci s Q.scale t
  have hCi₀ := (hc.trans hci).le.trans hCii
  have BI : Transport.Range Q ci Ci T :=
    ⟨B.hs,hc.trans hci,hCii,B.hT,B.hU,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi.le
        (Real.exp_pos _).le) (by norm_num)) (pow_nonneg B.hT.le _)).trans B.small⟩
  obtain ⟨ζ,hζ,hζB,hBand⟩ := hSmooth Q BI ht
  let f := weakProfile O.u φ
  let df := weakProfileGradient O.u φ
  let Lf := weakProfileLaplacian O.u φ
  let v := ζ*f
  let dv y := f y • gradS ζ y+ζ y • df y
  let Lv y := lapS ζ y*f y+Lf y*ζ y+2*⟪gradS ζ y,df y⟫_ℝ
  have hb : BoundedWeakRound f df Lf 1 := BoundedWeakRound.profile (hn := hn) O.u hφ hφC
    (Eventually.of_forall fun y => by
      change |φ (roundH2Value O.u y)| ≤ 1
      rw [abs_of_nonneg (hφB _).1]
      exact (hφB _).2)
  have hζR : BoundedWeakRound ζ (gradS ζ) (lapS ζ) 1 := BoundedWeakRound.smooth (hn := hn) hζ
    (Eventually.of_forall fun y => by rw [abs_of_nonneg (hζB y).1]; exact (hζB y).2)
  have hV : BoundedWeakRound v dv Lv 1 := by
    simpa only [one_mul] using hζR.mul (hn := hn) hb (by norm_num) (by norm_num)
  refine ⟨ζ,hζ,fun y hy => (hBand y hy).1,hV,
    Eventually.of_forall fun y => mul_nonneg (hζB y).1 (hφB _).1,?_,?_⟩
  · have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hRep : weightedH2Value p O.u =ᵐ[round n] roundH2Value O.u :=
      hAC.ae_le (p.volumeToWeighted_ae _)
    filter_upwards [round_support n,hRep] with y hy hyRep hVy
    have hζy : ζ y ≠ 0 := fun hz => hVy (by change ζ y*f y = 0; rw [hz,zero_mul])
    have hfy : f y ≠ 0 := fun hz => hVy (by change ζ y*f y = 0; rw [hz,mul_zero])
    have hU : O.b+a ≤ weightedH2Value p O.u y := by
      rw [hyRep,hOB]
      by_contra! he
      exact hfy (hφ₀ _ he.le)
    have hbS := (hBand y hy).2.1 hζy
    have hS₁ : y ∈ centralBand c C s Q.scale t :=
      ⟨(mul_le_mul_of_nonneg_right hci.le B.hs.le).trans hbS.1,
        hbS.2.trans (mul_le_mul_of_nonneg_right hCi.le B.hs.le)⟩
    exact ⟨hS₁,Q.weight_ge_component hi y ha.le hU⟩
  · intro x hx
    have hSupport : ∀ᵐ y ∂round n, y ∉ S → ζ y = 0 ∧ gradS ζ y = 0 := by
      filter_upwards [round_support n] with y hy hny
      have hZero : ζ y = 0 := not_not.mp fun hh => hny ((hBand y hy).2.1 hh)
      have hMin : IsLocalMin ζ y := Eventually.of_forall fun y' => hZero ▸ (hζB y').1
      exact ⟨hZero,by simp only [gradS,gradient,hMin.fderiv_eq_zero,map_zero]⟩
    have hS := band_measurable Q B.hs.le ci Ci t
    have hOldF : Integrable (fun y => |lapS ζ y|+‖gradS ζ y‖^2) (round n) :=
      hζR.integrable.abs.add (hζR.jet.2.1.integrable_norm_pow (p := 2) (by norm_num))
    have hOld : positiveHeatPrimitive n t (fun y => |lapS ζ y|+‖gradS ζ y‖^2) x ≤ ENNReal.ofReal G := by
      have hm : (fun y => |lapS ζ y|+‖gradS ζ y‖^2) ≤ᵐ[round n] fun _ => G/t := by
        filter_upwards [round_support n] with y hy
        have hJ := (hBand y hy).2.2
        linarith only [hJ,abs_nonneg (lapS ζ y),sq_nonneg ‖gradS ζ y‖]
      exact (positiveHeatPrimitive_mono_source hn hx hOldF (integrable_const _) hm).trans_eq
        (positiveHeatPrimitive_const hn ht.1 hx hG)
    let C₀ := D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
      ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U)
    have hC₀ : 0 ≤ C₀ := by
      have := O.ε_pos
      have := Q.positive i hi
      have := O.M_nonneg
      have := hc.trans_le B.hcc
      unfold C₀ massConstant
      positivity
    have hNew := hProfile Q hi hε hOB hX B ht hx
    have hProd := localized_weak_product_budget hn hζR hb hx hG hC₀ hS hSupport hOld hNew
    let J y := |Lv y|+‖dv y‖^2
    let L y := 2*|Lv y|+14*‖dv y‖^2
    have hLv : Integrable Lv (round n) := hV.integrable
    have hdv : Integrable (fun y => ‖dv y‖^2) (round n) :=
      hV.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)
    have hJ : Integrable J (round n) := hLv.abs.add hdv
    have hL : Integrable L (round n) := (hLv.abs.const_mul 2).add (hdv.const_mul 14)
    have hDom : L ≤ᵐ[round n] (14:ℝ) • J := Eventually.of_forall fun y => by
      change 2*|Lv y|+14*‖dv y‖^2 ≤ 14*(|Lv y|+‖dv y‖^2)
      linarith only [abs_nonneg (Lv y)]
    have hStep : positiveHeatPrimitive n t L x ≤ positiveHeatPrimitive n t ((14:ℝ) • J) x :=
      positiveHeatPrimitive_mono_source hn hx hL (hJ.const_mul 14) hDom
    refine hStep.trans ?_
    rw [positiveHeatPrimitive_smul n (by norm_num : (0:ℝ) ≤ 14),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 14)]
    exact mul_le_mul' le_rfl hProd

end YauGap.Endpoint
