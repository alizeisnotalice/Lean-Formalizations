module

public import Gap.Recovery.TraceDetection
public import Gap.Angular.AngularIdentity
public import Gap.Geometry.RoundRoughSemigroup
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem round_lapS_const (c : ℝ) : lapS (fun _ : Amb n => c) = 0 := by
  have h : gradS (fun _ : Amb n => c) = 0 := by
    funext x
    change proj x (gradient (fun _ : Amb n => c) x) = 0
    simp [gradient]
  unfold lapS
  rw [h]
  funext x
  simp [divS,covD]

/-- A smooth representative of the actual heat primitive of a smooth
source, and its precise pointwise Poisson equation on the sphere. -/
theorem smooth_scaled_round_heat_primitive (hn : 0 < n)
    {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → U x = s⁻¹*Endpoint.roundHeatPrimitive n l F x) ∧
      ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        s*lapS U x = scalarRotationHeat hn (Real.toNNReal l) F x - F x := by
  let c := ∫ x, F x ∂round n
  let Fc := fun x => F x-c
  have hFc := hF.sub (contDiff_const (c := c))
  have hM : (∫ x, Fc x ∂round n) = 0 := by
    change (∫ x, F x-c ∂round n) = 0
    have hMass : (round n).real Set.univ = 1 := by simp [measureReal_def]
    rw [integral_sub (round_integrable_of_continuous hF.continuous) (integrable_const c),
      integral_const, hMass, one_smul]
    exact sub_self c
  obtain ⟨v,hv,hvLap⟩ := smooth_poisson hn hFc hM
  have hLap (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      lapS v x = c-F x := by
    have he := hvLap x hx
    change -lapS v x = F x-c at he
    linarith only [he]
  let P := scalarRotationHeat hn (Real.toNNReal l)
  let u := fun x => v x-(P v x-l*c)
  let U := s⁻¹ • u
  have hP : ContDiff ℝ ∞ (P v) := scalarRotationHeat_contDiff hn (Real.toNNReal l) hv
  have hu : ContDiff ℝ ∞ u := hv.sub (hP.sub contDiff_const)
  have hU : ContDiff ℝ ∞ U := hu.const_smul s⁻¹
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    rw [round_heat_primitive_charge hn hl hv hF.continuous hLap hx]
    change s⁻¹*(v x-(P v x-l*c)) = _
    ring
  · intro x hx
    rw [congrFun (lapS_smul s⁻¹ hu) x, Pi.smul_apply, smul_eq_mul]
    have huEq : lapS u x = lapS v x - (lapS (P v) x - lapS (fun _ : Amb n => l*c) x) := by
      have hc : ContDiff ℝ ∞ (fun _ : Amb n => l*c) := contDiff_const
      have hPc : ContDiff ℝ ∞ (P v - fun _ => l*c) := hP.sub hc
      rw [show u = v - (P v - fun _ => l*c) from rfl,
        lapS_sub_smooth hv hPc, Pi.sub_apply, lapS_sub_smooth hP hc, Pi.sub_apply]
    rw [huEq,round_lapS_const,Pi.zero_apply,hLap x hx,
      scalarRotationHeat_solution_lap hn (Real.toNNReal l) hv hF.continuous hLap hx]
    change s*(s⁻¹*(c-F x-(c-P F x-0))) = P F x-F x
    field_simp
    ring

/-- The trace detector's upper bound for the actual smooth local charge,
actual round heat primitive, and actual transported tensor. -/
theorem actual_round_charge_trace_detection (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A)
    {f b g ψ : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
    (hψ₀ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x)
    {s l a : ℝ} (hs : 0 < s) (hl : 0 < l) (ha : 0 < a)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x*b x = -s*lapS f x)
    (hLocal : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ψ x ≠ 0 → b x = g x) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        U x = s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*g y) x) ∧
      let S := tensorRotationHeat hn (Real.toNNReal l) (normalChargeTensor ρ A g)
      let Z := correctedTensor ρ A s f b
      let R := correctedTensor ρ A s U g - S
      (∫ x, ψ x*LinearMap.trace ℝ (Amb n)
        ((fderiv ℝ (radialDetector a) (gradS (f-U) x)).comp (S x)).toLinearMap ∂round n) ≤
        2*s*a*(∫ x, ‖gradS ψ x‖ ∂round n) + ∫ x, ψ x*(‖Z x‖+‖R x‖) ∂round n := by
  let F := fun x => ρ x*g x
  obtain ⟨U,hU,hUHeat,hUP⟩ := smooth_scaled_round_heat_primitive hn (h.1.mul hg) hs hl
  refine ⟨U,hU,hUHeat,?_⟩
  let Y := gradS (f-U)
  let Q := tensorRotationHeat hn (Real.toNNReal l)
  let PiG := normalChargeTensor ρ A g
  let S := Q PiG
  let Z := correctedTensor ρ A s f b
  let R := correctedTensor ρ A s U g - S
  have hS : Continuous S := tensorRotationHeat_continuous hn _
    (continuous_normalChargeTensor h hg.continuous)
  have hZ : Continuous Z := ((contDiff_covD (contDiff_gradS hf)).continuous.const_smul s).add
    (continuous_normalChargeTensor h hb.continuous)
  have hR : Continuous R :=
    (((contDiff_covD (contDiff_gradS hU)).continuous.const_smul s).add
      (continuous_normalChargeTensor h hg.continuous)).sub hS
  have hTan (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪Y x,x⟫_ℝ = 0 :=
    proj_tangent hn hx _
  have hSplit (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hψx : ψ x ≠ 0) :
      s • covD Y x = Z x - R x - S x := by
    change s • covD (gradS (f-U)) x = _
    rw [round_gradient_sub hf hU]
    change s • covD (fun x => gradS f x - gradS U x) x = _
    rw [covD_sub_smooth (contDiff_gradS hf) (contDiff_gradS hU)]
    change s • (hessS f x-hessS U x) =
      (s • hessS f x+(ρ x*b x) • complement A x) -
        (s • hessS U x+(ρ x*g x) • complement A x-S x)-S x
    rw [hLocal x hx hψx, smul_sub]
    abel
  have hTrZ (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) (_hψx : ψ x ≠ 0) :
      LinearMap.trace ℝ (Amb n) (Z x).toLinearMap = 0 :=
    correctedTensor_trace hn h hx (hCharge x hx)
  have hTrPiG (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      LinearMap.trace ℝ (Amb n) (PiG x).toLinearMap = F x := by
    unfold PiG F normalChargeTensor
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul,
      trace_complement hn hx (h.2.2.2 x hx).2.1, smul_eq_mul, mul_one]
  have hTrR (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) (_hψx : ψ x ≠ 0) :
      LinearMap.trace ℝ (Amb n) (R x).toLinearMap = 0 := by
    change LinearMap.trace ℝ (Amb n) ((s • hessS U x + PiG x) - S x).toLinearMap = 0
    rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, hTrPiG x hx]
    have hTrS : LinearMap.trace ℝ (Amb n) (S x).toLinearMap =
        scalarRotationHeat hn (Real.toNNReal l) F x := by
      unfold S Q
      rw [tensorRotationHeat_trace hn _ (continuous_normalChargeTensor h hg.continuous)]
      exact scalarRotationHeat_congr_round hn _ hTrPiG hx
    change s*lapS U x+F x-LinearMap.trace ℝ (Amb n) (S x).toLinearMap = 0
    rw [hTrS,hUP x hx]
    ring
  exact round_saturated_trace_detection hn ha hs.le hψ hψ₀ (contDiff_gradS (hf.sub hU))
    hZ hR hS hTan hSplit hTrZ hTrR

end YauGap.Recovery
