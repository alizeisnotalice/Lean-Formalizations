module

public import Gap.Endpoint.ExactCommonBandProfile
public import Gap.Endpoint.PhysicalCutoffComposition
public import Gap.Endpoint.ObstacleProfileCutoff

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The physical cutoff for the literal moving-band factor, with
the exact weak spatial derivatives of the actual common scale. -/
theorem exists_physical_common_band_cutoff {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ y, φ y ∈ Icc 0 1)
    (hSupp : ∀ y ∉ Icc c C, φ y = 0) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {T t : ℝ},
      Transport.Range Q c C T → t ∈ Ioc 0 T →
      ∃ a : PhysicalCutoff n,
        a.value = (fun y => φ (Q.scale t y/s)) ∧
        (∀ᵐ y ∂round n, a.value y ≠ 0 → y ∈ centralBand c C s Q.scale t) ∧
        ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t a.derivativeSource x ≤ ENNReal.ofReal G := by
  obtain ⟨G,hG,hCut⟩ := exact_common_band_profile hc hcc hφ (fun y => by rw [abs_of_nonneg (hφB y).1]; exact (hφB y).2) hSupp
  refine ⟨G,hG,?_⟩
  intro n ρ A hn p h s ι Q T t B ht
  obtain ⟨hRound,hJet⟩ := hCut Q B ht
  let v := Q.scale t
  let a : PhysicalCutoff n :=
    { value := fun y => φ (v y/s)
      gradient := fun y => (deriv φ (v y/s)/s) • gradS v y
      laplacian := fun y => (deriv φ (v y/s)/s)*lapS v y+
        (deriv (deriv φ) (v y/s)/s^2)*‖gradS v y‖^2
      weak := hRound
      measurable := hφ.continuous.measurable.comp
        ((Q.scale_joint_measurable B.hs.le |>.comp (measurable_const.prodMk measurable_id)).div_const s)
      nonnegative := Eventually.of_forall fun y => (hφB (v y/s)).1
      gradient_zero := Eventually.of_forall fun y hy => by
        change φ (v y/s) = 0 at hy
        rw [nonnegative_cutoff_deriv_zero (fun z => (hφB z).1) hy,zero_div,zero_smul] }
  refine ⟨a,rfl,?_,fun x hx => ?_⟩
  · filter_upwards [round_support n] with y hy hne
    by_contra hOut
    exact hne ((hJet y hy).1 hOut).1
  · have hDom : a.derivativeSource ≤ᵐ[round n] fun _ => G/t :=
      (round_support n).mono fun y hy => (hJet y hy).2
    exact (positiveHeatPrimitive_mono_source hn hx a.derivativeSource_integrable (integrable_const _) hDom).trans_eq
      (positiveHeatPrimitive_const hn ht.1 hx hG)

/-- The first two factors of the literal weak activation. The fixed
analytic outer band and source-level cutoffs can be enlarged without
changing the exact chosen product. -/
theorem actual_exact_band_obstacle_heat
    {c ci Ci C a b : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    (ha : 0 < a) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ x, φ x ∈ Icc 0 1) (hφS : ∀ y ∉ Icc ci Ci, φ y = 0)
    (hψ : ContDiff ℝ 2 ψ) (hψC : HasCompactSupport ψ)
    (hψB : ∀ x, ψ x ∈ Icc 0 1) (hψ₀ : ∀ x ≤ b+a, ψ x = 0) :
    ∃ G ≥ 0, ∃ U ≥ 0, ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
      i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b →
      (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
      ∀ {T t : ℝ}, Transport.Range Q c C T → t ∈ Ioc 0 T →
        let O := Q.component i
        let K := 3*(G+D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
          ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U))
        ∃ w : PhysicalCutoff n,
          w.value = (fun y => φ (Q.scale t y/s)*ψ (roundH2Value O.u y)) ∧
          (∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ centralBand ci Ci s Q.scale t ∧
            b+a ≤ roundH2Value O.u y ∧ Q.c i*a^4 ≤ Q.weight y) ∧
          ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal K := by
  obtain ⟨G,hG,hBand⟩ := exists_physical_common_band_cutoff (hc.trans hci) hii hφ hφB hφS
  obtain ⟨U,hU,D,hD,hProfile⟩ := obstacle_profile_inner_heat_budget hc hci hii hCi ha hψ hψC hψ₀
  refine ⟨G,hG,U,hU,D,hD,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hOb hX T t B ht
  let O := Q.component i
  let S := centralBand ci Ci s Q.scale t
  have BI : Transport.Range Q ci Ci T :=
    ⟨B.hs,hc.trans hci,hii,B.hT,B.hU,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi.le
        (Real.exp_pos _).le) (by norm_num)) (pow_nonneg B.hT.le _)).trans B.small⟩
  obtain ⟨ζ,hζ,hζSupp,hζHeat⟩ := hBand Q BI ht
  let u := PhysicalCutoff.ofGraphProfile hn O.u hψ hψC hψB
  let w := ζ.mul hn u
  refine ⟨w,funext fun y => by change ζ.value y*ψ (roundH2Value O.u y) = _; rw [hζ],?_,?_⟩
  · have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hRep : weightedH2Value p O.u =ᵐ[round n] roundH2Value O.u :=
      hAC.ae_le (p.volumeToWeighted_ae _)
    filter_upwards [hζSupp,hRep] with y hy hyRep hwy
    have hζy : ζ.value y ≠ 0 := fun hz => hwy (by change ζ.value y*u.value y = 0; rw [hz,zero_mul])
    have huy : u.value y ≠ 0 := fun hz => hwy (by change ζ.value y*u.value y = 0; rw [hz,mul_zero])
    have hU : b+a ≤ roundH2Value O.u y := by
      by_contra! hN
      exact huy (hψ₀ _ hN.le)
    exact ⟨hy hζy,hU,Q.weight_ge_component hi y ha.le (by rw [hyRep,hOb]; exact hU)⟩
  · intro x hx
    have hB : 0 ≤ D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
      ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U) := by
      have := Q.positive i hi
      have := O.ε_pos
      have := hc.trans_le B.hcc
      unfold massConstant
      positivity
    exact PhysicalCutoff.mul_heat_budget hn ζ u hx hG hB (band_measurable Q B.hs.le ci Ci t) hζSupp
      (hζHeat x hx) (hProfile Q hi hε hOb hX B ht hx)

end YauGap.Endpoint
