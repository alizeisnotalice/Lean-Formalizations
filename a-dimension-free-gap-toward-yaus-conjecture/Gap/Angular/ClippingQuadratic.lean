module

public import Gap.Angular.MonotoneClipping
public import Gap.Angular.AngularIntegrals
public import Gap.Geometry.RoundCalculus
public import Mathlib.Algebra.QuadraticDiscriminant

open MeasureTheory InnerProductSpace Set Real
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem positiveSymmetric_CS (Q : H →L[ℝ] H)
    (hSym : ∀ u v, ⟪Q u,v⟫ = ⟪u,Q v⟫)
    (hPos : ∀ u, 0 ≤ ⟪Q u,u⟫) (u v : H) :
    ⟪Q u,v⟫^2 ≤ ⟪Q u,u⟫ * ⟪Q v,v⟫ := by
  have hp (s : ℝ) : 0 ≤ ⟪Q v,v⟫ * (s*s) + (2*⟪Q u,v⟫)*s + ⟪Q u,u⟫ := by
    have hh := hPos (u+s • v)
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
      hSym v u, real_inner_comm (Q u) v] at hh
    nlinarith only [hh]
  have hdisc := discrim_le_zero hp
  unfold discrim at hdisc
  nlinarith only [hdisc]

theorem positiveSymmetric_abs_inner_le (Q : H →L[ℝ] H)
    (hSym : ∀ u v, ⟪Q u,v⟫ = ⟪u,Q v⟫)
    (hPos : ∀ u, 0 ≤ ⟪Q u,u⟫) (u v : H) :
    |⟪Q u,v⟫| ≤ Real.sqrt ⟪Q u,u⟫ * Real.sqrt ⟪Q v,v⟫ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (hPos u),Real.sq_sqrt (hPos v)]
  exact positiveSymmetric_CS Q hSym hPos u v

theorem positiveSymmetric_clip_lower (Q : H →L[ℝ] H) (hPos : ∀ u, 0 ≤ ⟪Q u,u⟫)
    (u v : H) {ε a h : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) :
    (if |a| ≤ h then ⟪Q u,u⟫ else 0) ≤
      ⟪Q u, (1-smoothTransition ((a-h)/ε)-smoothTransition ((-a-h)/ε)) • u +
        (smoothTransition ((a-h)/ε)-smoothTransition ((-a-h)/ε)) • v⟫ + |⟪Q u,v⟫| := by
  let θ := 1-smoothTransition ((a-h)/ε)-smoothTransition ((-a-h)/ε)
  let ψ := smoothTransition ((a-h)/ε)-smoothTransition ((-a-h)/ε)
  obtain ⟨hθ0,_,hψ,hInside⟩ := monotoneClip_coefficients hε hh
  change 0 ≤ θ at hθ0
  change |ψ| ≤ 1 at hψ
  change (if |a| ≤ h then ⟪Q u,u⟫ else 0) ≤ ⟪Q u, θ • u + ψ • v⟫ + |⟪Q u,v⟫|
  rw [inner_add_right, real_inner_smul_right,real_inner_smul_right]
  by_cases hc : |a| ≤ h
  · have hθ : θ = 1 := (hInside hc).1
    have hψ' : ψ = 0 := (hInside hc).2
    simp [hc,hθ,hψ']
  · have hprod : -( |⟪Q u,v⟫|) ≤ ψ * ⟪Q u,v⟫ := by
      refine neg_le_of_abs_le ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hψ
    rw [ite_eq_right hc]
    linarith only [mul_nonneg hθ0 (hPos u),hprod]

theorem positiveSymmetric_clip_upper (Q : H →L[ℝ] H)
    (hPos : ∀ u, 0 ≤ ⟪Q u,u⟫)
    (u v : H) {θ ψ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hψ : |ψ| ≤ 1) :
    ⟪Q (θ • u+ψ • v), θ • u + ψ • v⟫ ≤ 2 * (⟪Q u,u⟫ + ⟪Q v,v⟫) := by
  have hp := hPos (θ • u - ψ • v)
  have hU : θ^2 * ⟪Q u,u⟫ ≤ ⟪Q u,u⟫ :=
    mul_le_of_le_one_left (hPos u) (pow_le_one₀ hθ0 hθ1)
  have hV : ψ^2 * ⟪Q v,v⟫ ≤ ⟪Q v,v⟫ :=
    mul_le_of_le_one_left (hPos v) ((sq_le_one_iff_abs_le_one _).mpr hψ)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right] at hp
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  nlinarith only [hp,hU,hV]

namespace Geometry

variable {n : ℕ}

theorem gradS_monotoneClip (ε : ℝ) {a h : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h)
    (x : Amb n) :
    gradS (fun y ↦ monotoneClip ε (a y) (h y)) x =
      (1-smoothTransition ((a x-h x)/ε)-smoothTransition ((-a x-h x)/ε)) • gradS a x +
        (smoothTransition ((a x-h x)/ε)-smoothTransition ((-a x-h x)/ε)) • gradS h x := by
  unfold gradS gradient
  rw [monotoneClip_fderiv ε (ha.differentiable (by simp) x) (hh.differentiable (by simp) x)]
  simp only [map_add,map_smul]

/-- A local clipping energy inequality for any continuously represented
symmetric positive stress on a sphere-supported finite measure. -/
theorem clip_local_energy {τ : Measure (Amb n)} {A Q : Amb n → End n}
    (hStress : IsStress τ A) (hQ : Continuous Q)
    (hS : ∀ᵐ x ∂τ, ∀ u v, ⟪Q x u,v⟫ = ⟪u,Q x v⟫)
    (hP : ∀ᵐ x ∂τ, ∀ u, 0 ≤ ⟪Q x u,u⟫)
    {ε : ℝ} (hε : 0 < ε) {a h : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h) (hh0 : ∀ᵐ x ∂τ, 0 ≤ h x) :
    let c := fun x ↦ monotoneClip ε (a x) (h x)
    (∫ x in {x | |a x| ≤ h x}, ⟪Q x (gradS a x),gradS a x⟫ ∂τ) ≤
      (∫ x, ⟪Q x (gradS a x),gradS c x⟫ ∂τ) +
        Real.sqrt (∫ x, ⟪Q x (gradS a x),gradS a x⟫ ∂τ) *
          Real.sqrt (∫ x, ⟪Q x (gradS h x),gradS h x⟫ ∂τ) := by
  dsimp only
  let c := fun x ↦ monotoneClip ε (a x) (h x)
  let ea x := ⟪Q x (gradS a x),gradS a x⟫
  let eh x := ⟪Q x (gradS h x),gradS h x⟫
  let p x := ⟪Q x (gradS a x),gradS c x⟫
  let s := {x | |a x| ≤ h x}
  have hcs := monotoneClip_smooth ε ha hh
  have hgc (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (gradS f) := (contDiff_gradS hf).continuous
  have hEa : Continuous ea := (hQ.clm_apply (hgc a ha)).inner (𝕜 := ℝ) (hgc a ha)
  have hEh : Continuous eh := (hQ.clm_apply (hgc h hh)).inner (𝕜 := ℝ) (hgc h hh)
  have hpc : Continuous p := (hQ.clm_apply (hgc a ha)).inner (𝕜 := ℝ) (hgc c hcs)
  have hAbs : Continuous (fun x ↦ |⟪Q x (gradS a x),gradS h x⟫|) :=
    ((hQ.clm_apply (hgc a ha)).inner (𝕜 := ℝ) (hgc h hh)).abs
  have hs : MeasurableSet s := (isClosed_le ha.continuous.abs hh.continuous).measurableSet
  have he : (∫ x, s.indicator ea x ∂τ) ≤ (∫ x, p x ∂τ) + ∫ x, |⟪Q x (gradS a x),gradS h x⟫| ∂τ := by
    rw [← integral_add (hStress.integrable hpc) (hStress.integrable hAbs)]
    apply integral_mono_ae ((hStress.integrable hEa).indicator hs) (hStress.integrable (hpc.add hAbs))
    filter_upwards [hh0,hP] with x hx hxQ
    have H := positiveSymmetric_clip_lower (Q x) hxQ (gradS a x) (gradS h x) (a := a x) hε hx
    simpa only [ea,p,c,s,indicator_apply,Set.mem_ofPred_eq,Pi.add_apply,gradS_monotoneClip ε ha hh] using H
  let f := fun x ↦ Real.sqrt (ea x)
  let g := fun x ↦ Real.sqrt (eh x)
  have hF2 : (fun x ↦ f x^2) =ᵐ[τ] ea := hP.mono (fun _ hx ↦ Real.sq_sqrt (hx _))
  have hG2 : (fun x ↦ g x^2) =ᵐ[τ] eh := hP.mono (fun _ hx ↦ Real.sq_sqrt (hx _))
  have hF : MemLp f 2 τ := (memLp_two_iff_integrable_sq hEa.sqrt.aestronglyMeasurable).2
    ((hStress.integrable hEa).congr hF2.symm)
  have hG : MemLp g 2 τ := (memLp_two_iff_integrable_sq hEh.sqrt.aestronglyMeasurable).2
    ((hStress.integrable hEh).congr hG2.symm)
  have hPair := integral_mono_ae (hStress.integrable hAbs)
    (memLp_one_iff_integrable.mp (hF.mul hG)) (hS.mp (hP.mono fun x hp hsym ↦
      positiveSymmetric_abs_inner_le (Q x) hsym hp _ _))
  have hC := integral_abs_mul_le_sqrt_mul_sqrt hF hG
  have hFpos (x : Amb n) : 0 ≤ f x := Real.sqrt_nonneg _
  have hGpos (x : Amb n) : 0 ≤ g x := Real.sqrt_nonneg _
  simp only [abs_of_nonneg (hFpos _),abs_of_nonneg (hGpos _),integral_congr_ae hF2,integral_congr_ae hG2] at hC
  rw [integral_indicator hs] at he
  exact he.trans (add_le_add_right (hPair.trans hC) _)

theorem clip_global_energy {τ : Measure (Amb n)} {A Q : Amb n → End n}
    (hStress : IsStress τ A) (hQ : Continuous Q)
    (hP : ∀ᵐ x ∂τ, ∀ u, 0 ≤ ⟪Q x u,u⟫)
    {ε : ℝ} (hε : 0 < ε) {a h : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h) (hh0 : ∀ᵐ x ∂τ, 0 ≤ h x) :
    let c := fun x ↦ monotoneClip ε (a x) (h x)
    (∫ x, ⟪Q x (gradS c x),gradS c x⟫ ∂τ) ≤
      2 * ((∫ x, ⟪Q x (gradS a x),gradS a x⟫ ∂τ) + ∫ x, ⟪Q x (gradS h x),gradS h x⟫ ∂τ) := by
  dsimp only
  let c := fun x ↦ monotoneClip ε (a x) (h x)
  let ea x := ⟪Q x (gradS a x),gradS a x⟫
  let eh x := ⟪Q x (gradS h x),gradS h x⟫
  let ec x := ⟪Q x (gradS c x),gradS c x⟫
  have hE (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
      Integrable (fun x ↦ ⟪Q x (gradS f x),gradS f x⟫) τ :=
    hStress.integrable ((hQ.clm_apply (contDiff_gradS hf).continuous).inner
      (𝕜 := ℝ) (contDiff_gradS hf).continuous)
  have hiA : Integrable ea τ := hE a ha
  have hiH : Integrable eh τ := hE h hh
  have hiC : Integrable ec τ := hE c (monotoneClip_smooth ε ha hh)
  change (∫ x, ec x ∂τ) ≤ 2 * ((∫ x, ea x ∂τ) + ∫ x, eh x ∂τ)
  rw [← integral_add hiA hiH,← integral_const_mul]
  apply integral_mono_ae hiC ((hiA.add hiH).const_mul 2)
  filter_upwards [hP,hh0] with x hp hx
  obtain ⟨hθ0,hθ1,hψ,_⟩ := monotoneClip_coefficients (a := a x) hε hx
  change ⟪Q x (gradS c x),gradS c x⟫ ≤ _
  dsimp only [c]
  rw [gradS_monotoneClip ε ha hh]
  exact positiveSymmetric_clip_upper (Q x) hp _ _ hθ0 hθ1 hψ

end Geometry
end YauGap
