module

public import Gap.Endpoint.WeakSpatialProfile
public import Gap.Endpoint.BandHeatPrimitive
public import Gap.Endpoint.ActivationCutoffs

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

private theorem rescaled_scalar_jets {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s : ℝ}
    (x : ℝ) :
    let F y := φ (y/s)
    deriv F x = deriv φ (x/s)/s ∧ deriv (deriv F) x = deriv (deriv φ) (x/s)/s^2 := by
  let F y := φ (y/s)
  have hD₀ (x : ℝ) : HasDerivAt (fun y : ℝ => y/s) (1/s) x := (hasDerivAt_id x).div_const s
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ ((∞ : ℕ∞ω)+1) φ by simpa using hφ).deriv'
  have hD (x : ℝ) : deriv F x = deriv φ (x/s)/s := by
    have hh := ((hφ.differentiable (by simp) (x/s)).hasDerivAt.comp x (hD₀ x)).deriv
    change deriv (φ ∘ fun y : ℝ => y/s) x = deriv φ (x/s)/s
    rw [hh]
    ring
  refine ⟨hD x,?_⟩
  change deriv (deriv F) x = _
  rw [funext hD]
  have hh := (((hφ₁.differentiable (by simp) (x/s)).hasDerivAt.comp x (hD₀ x)).div_const s).deriv
  change deriv (fun z => (deriv φ ∘ fun y : ℝ => y/s) z / s) x = _
  rw [hh]
  ring

private theorem rescaled_scalar_compact {φ : ℝ → ℝ} (hφC : HasCompactSupport φ) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (fun y => φ (y/s)) := by
  let E := Homeomorph.mulRight₀ s⁻¹ (inv_ne_zero hs.ne')
  have h : (fun y => φ (y/s)) = φ ∘ E := by funext x; simp [E,div_eq_mul_inv]
  rw [h]
  exact hφC.comp_homeomorph E

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The exact prescribed profile of the actual scale divided by s,
including its weak physical jets, central support, and numerical
heat-time derivative budget. -/
theorem exact_common_band_profile {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ y, |φ y| ≤ 1)
    (hSupp : ∀ y ∉ Icc c C, φ y = 0) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {T t : ℝ},
      (B : Transport.Range Q c C T) → t ∈ Ioc 0 T →
        let v := Q.scale t
        let ζ y := φ (v y/s)
        let dζ y := (deriv φ (v y/s)/s) • gradS v y
        let Lζ y := (deriv φ (v y/s)/s)*lapS v y+
          (deriv (deriv φ) (v y/s)/s^2)*‖gradS v y‖^2
        BoundedWeakRound ζ dζ Lζ 1 ∧
          ∀ y, ‖y‖ = Real.sqrt n →
            (y ∉ centralBand c C s Q.scale t → ζ y = 0 ∧ dζ y = 0 ∧ Lζ y = 0) ∧
            |Lζ y|+‖dζ y‖^2 ≤ G/t := by
  have hφC := HasCompactSupport.intro (isCompact_Icc (a := c) (b := C)) hSupp
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ 2 φ from hφ.of_le (by simp)).deriv'
  obtain ⟨D,hD,hD'⟩ := exists_abs_bound_of_compact_support hφ₁.continuous hφC.deriv
  obtain ⟨E,hE,hE'⟩ := exists_abs_bound_of_compact_support hφ₁.continuous_deriv_one hφC.deriv.deriv
  let G := 4752*D*C+4608*E*C^2+4608*D^2*C^2
  have hC := hc.trans_le hcc
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨G,hG,?_⟩
  intro n ρ A hn p h s ι Q T t B ht
  let v := Q.scale t
  let Φ y := φ (y/s)
  let ζ := Φ ∘ v
  let dζ y := (deriv φ (v y/s)/s) • gradS v y
  let Lζ y := (deriv φ (v y/s)/s)*lapS v y+
    (deriv (deriv φ) (v y/s)/s^2)*‖gradS v y‖^2
  have htU : t ≤ Q.U := by have := (B.time ht).1; linarith only [this,ht.1]
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp (contDiff_id.div_const s)
  have hΦC := rescaled_scalar_compact hφC B.hs
  have hJ₁ : (fun y => deriv Φ (v y) • gradS v y) = dζ :=
    funext fun y => congrArg (fun d : ℝ => d • gradS v y) (rescaled_scalar_jets (φ := φ) hφ (s := s) (v y)).1
  have hJ₂ : (fun y => deriv Φ (v y)*lapS v y+deriv (deriv Φ) (v y)*‖gradS v y‖^2) = Lζ := by
    funext y
    rw [(rescaled_scalar_jets (φ := φ) hφ (s := s) (v y)).1,
      (rescaled_scalar_jets (φ := φ) hφ (s := s) (v y)).2]
  have hWeak := Q.weak_profile B.hs ht.1 htU hΦ hΦC (fun y => hφB (y/s))
  change BoundedWeakRound ζ (fun y => deriv Φ (v y) • gradS v y)
    (fun y => deriv Φ (v y)*lapS v y+deriv (deriv Φ) (v y)*‖gradS v y‖^2) 1 at hWeak
  rw [hJ₁,hJ₂] at hWeak
  refine ⟨hWeak,?_⟩
  intro y hy
  have hOutside (hyB : y ∉ centralBand c C s Q.scale t) : ζ y = 0 ∧ dζ y = 0 ∧ Lζ y = 0 := by
    have hb : v y/s ∉ Icc c C :=
      fun h => hyB ⟨(le_div_iff₀ B.hs).mp h.1,(div_le_iff₀ B.hs).mp h.2⟩
    have hZero : φ =ᶠ[𝓝 (v y/s)] fun _ => 0 :=
      (show ∀ᶠ z in 𝓝 (v y/s), z ∈ (Icc c C)ᶜ from isClosed_Icc.isOpen_compl.mem_nhds hb).mono hSupp
    have h₁ : deriv φ (v y/s) = 0 := hZero.deriv_eq.trans (deriv_const _ _)
    have h₂ : deriv (deriv φ) (v y/s) = 0 := by
      have he : deriv φ =ᶠ[𝓝 (v y/s)] deriv (fun _ => (0:ℝ)) := hZero.deriv
      rw [he.deriv_eq,show deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 from funext fun _ => deriv_const _ _,
        deriv_const]
    exact ⟨hSupp _ hb,by simp [dζ,h₁],by simp [Lζ,h₁,h₂]⟩
  refine ⟨hOutside,?_⟩
  change |Lζ y|+‖dζ y‖^2 ≤ G/t
  by_cases hyB : y ∈ centralBand c C s Q.scale t
  · have hv₀ : 0 ≤ v y := (mul_pos hc B.hs).le.trans hyB.1
    have hvB : v y ≤ C*s := hyB.2
    have hV₂ := pow_le_pow_left₀ hv₀ hvB 2
    have hSpatial := Q.spatial B.hs ht.1 htU hy
    have hGrad : ‖gradS v y‖^2 ≤ 4608*(C*s)^2/t := by
      apply (le_div_iff₀ ht.1).mpr
      have hh := hSpatial.1.trans (mul_le_mul_of_nonneg_left hV₂ (by norm_num : (0:ℝ) ≤ 4608))
      simpa only [mul_comm] using hh
    have hLap : |lapS v y| ≤ 4752*(C*s)/t := by
      apply (le_div_iff₀ ht.1).mpr
      have hh := hSpatial.2.1.trans (mul_le_mul_of_nonneg_left hvB (by norm_num : (0:ℝ) ≤ 4752))
      simpa only [mul_comm] using hh
    have hDeriv : |deriv φ (v y/s)/s| ≤ D/s := by
      rw [abs_div,abs_of_pos B.hs]
      exact div_le_div_of_nonneg_right (hD' _) B.hs.le
    have h2Deriv : |deriv (deriv φ) (v y/s)/s^2| ≤ E/s^2 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg s)]
      exact div_le_div_of_nonneg_right (hE' _) (sq_nonneg _)
    have hDζ : ‖dζ y‖^2 ≤ (D/s)^2*(4608*(C*s)^2/t) := by
      rw [show ‖dζ y‖^2 = |deriv φ (v y/s)/s|^2*‖gradS v y‖^2 by
        simp only [dζ,norm_smul,Real.norm_eq_abs,mul_pow]]
      apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hDeriv 2) hGrad (sq_nonneg _) (sq_nonneg _)
    have hLζ : |Lζ y| ≤ (D/s)*(4752*(C*s)/t)+(E/s^2)*(4608*(C*s)^2/t) := by
      unfold Lζ
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖gradS v y‖)]
      exact add_le_add (mul_le_mul hDeriv hLap (abs_nonneg _) (by positivity [B.hs]))
        (mul_le_mul h2Deriv hGrad (sq_nonneg _) (by positivity))
    apply (add_le_add hLζ hDζ).trans_eq
    unfold G
    field_simp [B.hs.ne',ht.1.ne']
  · rw [(hOutside hyB).2.1,(hOutside hyB).2.2]
    simp only [abs_zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero]
    exact div_nonneg hG ht.1.le

end YauGap.Endpoint
