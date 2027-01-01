module

public import Gap.Endpoint.LocalizedWeakProduct
public import Gap.Endpoint.ActualObstacleBand

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

theorem cutoff_deriv_eq_zero_top_left {A : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ₀ : ∀ x ≤ A, φ x = 0) :
    ∀ x ≤ A, deriv φ x = 0 ∧ deriv (deriv φ) x = 0 := by
  have hDer : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  have hD : EqOn (deriv φ) (fun _ => 0) (Iio A) := by
    intro x hx
    have he : φ =ᶠ[𝓝 x] fun _ => 0 := (show ∀ᶠ y in 𝓝 x, y ∈ Iio A from Iio_mem_nhds hx).mono fun y hy => hφ₀ y hy.le
    exact he.deriv_eq.trans (deriv_const _ _)
  have hDD : EqOn (deriv (deriv φ)) (fun _ => 0) (Iio A) := by
    intro x hx
    have he : deriv φ =ᶠ[𝓝 x] fun _ => 0 := (show ∀ᶠ y in 𝓝 x, y ∈ Iio A from Iio_mem_nhds hx).mono hD
    exact he.deriv_eq.trans (deriv_const _ _)
  have hD' := hD.closure hDer.continuous continuous_const
  have hDD' := hDD.closure hDer.continuous_deriv_one continuous_const
  rw [closure_Iio] at hD' hDD'
  exact fun x hx => ⟨hD' hx,hDD' hx⟩

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- A smooth bounded profile of the same weak obstacle, localized to
a fixed positive obstacle level on the true inner time band. Its
volume gradient and integrable Laplacian both retain the previous
heat-primitive bound, with constants fixed by the scalar profile. -/
theorem obstacle_profile_inner_heat_budget
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hC : Ci < C)
    {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    (hφ₀ : ∀ y ≤ b+a, φ y = 0) :
    ∃ G ≥ 0, ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
      i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b →
      (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
      ∀ {T t : ℝ}, Transport.Range Q c C T → t ∈ Ioc 0 T →
      ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
        let O := Q.component i
        let S := centralBand ci Ci s Q.scale t
        let z := weakProfile O.u φ
        let dz := weakProfileGradient O.u φ
        let Lz := weakProfileLaplacian O.u φ
        positiveHeatPrimitive n t (S.indicator (fun y => |Lz y|+‖dz y‖^2)) x ≤
          ENNReal.ofReal (D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
            ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*G)) := by
  obtain ⟨G,hG,hBand⟩ := exists_common_obstacle_inner_band_budget hc hci hii hC
  have hφ' : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B,hB,hB'⟩ := exists_abs_bound_of_compact_support hφ'.continuous hφC.deriv
  obtain ⟨D₀,hD₀,hD₀'⟩ := exists_abs_bound_of_compact_support hφ'.continuous_deriv_one hφC.deriv.deriv
  let D := B+B^2+D₀
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨G,hG,D,hD,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hb hX T t Btime ht x hx
  let O := Q.component i
  let U := roundH2Value O.u
  let S := centralBand ci Ci s Q.scale t
  let S₀ := S ∩ {y | O.b+a ≤ U y}
  let z := weakProfile O.u φ
  let dz := weakProfileGradient O.u φ
  let Lz := weakProfileLaplacian O.u φ
  let P := S.indicator (fun y => |Lz y|+‖dz y‖^2)
  let W := S₀.indicator (fun y => ‖roundH2Gradient O.u y‖^2+|roundH2D n O.u y|)
  have hS := band_measurable Q Btime.hs.le ci Ci t
  have hS₀ : MeasurableSet S₀ := hS.inter
    (measurableSet_le measurable_const (Lp.stronglyMeasurable U).measurable)
  have hzW : VolumeHOne z dz := roundVolumeHOne_capped_comp O.u hφ hφC
  have hP : Integrable P (round n) :=
    ((composedWeakLaplacian_integrable O.u hφ hφC).neg.abs.add
      (hzW.2.1.integrable_norm_pow (p := 2) (by norm_num))).indicator hS
  have hW : Integrable W (round n) :=
    (((Lp.memLp (roundH2Gradient O.u)).integrable_norm_pow (p := 2) (by norm_num)).add
      (((Lp.memLp (roundH2D n O.u)).integrable (by norm_num)).abs)).indicator hS₀
  have hDom : P ≤ᵐ[round n] D • W := Eventually.of_forall fun y => by
    change S.indicator (fun y => |Lz y|+‖dz y‖^2) y ≤
      D*S₀.indicator (fun y => ‖roundH2Gradient O.u y‖^2+|roundH2D n O.u y|) y
    by_cases hy : y ∈ S
    · by_cases hyB : O.b+a ≤ U y
      · have hy₀ : y ∈ S₀ := ⟨hy,hyB⟩
        have hGrad : ‖dz y‖^2 ≤ B^2*‖roundH2Gradient O.u y‖^2 := by
          unfold dz weakProfileGradient
          rw [norm_smul,Real.norm_eq_abs,mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB' _) 2) (sq_nonneg _)
        have hLap : |Lz y| ≤ B*|roundH2D n O.u y|+D₀*‖roundH2Gradient O.u y‖^2 := by
          unfold Lz weakProfileLaplacian roundComposedWeakLaplacian
          rw [abs_neg]
          apply (abs_sub _ _).trans
          simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖roundH2Gradient O.u y‖)]
          exact add_le_add (mul_le_mul_of_nonneg_right (hB' _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hD₀' _) (sq_nonneg _))
        rw [indicator_of_mem hy,indicator_of_mem hy₀]
        unfold D
        nlinarith only [hGrad,hLap,mul_nonneg hB (sq_nonneg ‖roundH2Gradient O.u y‖),
          mul_nonneg (sq_nonneg B) (abs_nonneg (roundH2D n O.u y)),
          mul_nonneg hD₀ (abs_nonneg (roundH2D n O.u y))]
      · have hy₀ : y ∉ S₀ := fun hz => hyB hz.2
        have ht₀ : U y ≤ b+a := (le_of_not_ge hyB).trans_eq (by rw [show O.b=b from hb])
        obtain ⟨hd,hdd⟩ := cutoff_deriv_eq_zero_top_left hφ hφ₀ _ ht₀
        have hd' : dz y = 0 := by change deriv φ (U y) • roundH2Gradient O.u y = 0; rw [hd,zero_smul]
        have hL' : Lz y = 0 := by
          change -(deriv φ (U y)*roundH2D n O.u y-deriv (deriv φ) (U y)*‖roundH2Gradient O.u y‖^2) = 0
          rw [hd,hdd]; ring
        rw [indicator_of_mem hy,indicator_of_notMem hy₀,hd',hL']
        norm_num
    · have hy₀ : y ∉ S₀ := fun hy₀ => hy hy₀.1
      rw [indicator_of_notMem hy,indicator_of_notMem hy₀,mul_zero]
  have hHeat := hBand Q hi hε hX Btime ht ha hx
  have hStep : positiveHeatPrimitive n t P x ≤ positiveHeatPrimitive n t (D • W) x :=
    positiveHeatPrimitive_mono_source hn hx hP (hW.const_mul D) hDom
  refine hStep.trans ?_
  rw [positiveHeatPrimitive_smul n hD, mul_assoc,ENNReal.ofReal_mul hD]
  exact mul_le_mul' le_rfl hHeat

end YauGap.Endpoint
