module

public import Gap.Moving.SobolevGraph
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

section FiberMap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fiber_memLp (T : α → F →L[ℝ] G) (hT : AEStronglyMeasurable T μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖T x‖ ≤ C) (u : Lp F 2 μ) :
    MemLp (fun x => T x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul
    ((ContinuousLinearMap.apply ℝ G).flip.aestronglyMeasurable_comp₂ hT (Lp.aestronglyMeasurable u))
  filter_upwards [hC] with x hx
  exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Bounded measurable coefficients act fiberwise on the actual (L^2) classes. -/
def lpFiber (T : α → F →L[ℝ] G) (hT : AEStronglyMeasurable T μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖T x‖ ≤ C) : Lp F 2 μ →L[ℝ] Lp G 2 μ := by
  let φ : Lp F 2 μ → Lp G 2 μ := fun u => (fiber_memLp T hT hC u).toLp (fun x => T x (u x))
  have hφ (u : Lp F 2 μ) : φ u =ᵐ[μ] fun x => T x (u x) := MemLp.coeFn_toLp _
  let ψ : Lp F 2 μ →ₗ[ℝ] Lp G 2 μ :=
    { toFun := φ
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hφ (u + v), hφ u, hφ v, Lp.coeFn_add u v, Lp.coeFn_add (φ u) (φ v)]
          with x huv hu hv hass hrhs
        simp only [Pi.add_apply] at hass hrhs
        rw [huv, hass, hrhs, hu, hv, map_add]
      map_smul' := by
        intro a u
        apply Lp.ext
        filter_upwards [hφ (a • u), hφ u, Lp.coeFn_smul a u, Lp.coeFn_smul a (φ u)]
          with x hau hu harg hrhs
        simp only [Pi.smul_apply, RingHom.id_apply] at harg hrhs ⊢
        rw [hau, harg, map_smul, hrhs, hu] }
  exact ψ.mkContinuous C (fun u => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [hφ u, hC] with x hx hCx
    rw [show ψ u = φ u by rfl, hx]
    exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hCx (norm_nonneg _))))

theorem lpFiber_ae (T : α → F →L[ℝ] G) (hT : AEStronglyMeasurable T μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖T x‖ ≤ C) (u : Lp F 2 μ) :
    lpFiber T hT C hC u =ᵐ[μ] fun x => T x (u x) :=
  (fiber_memLp T hT hC u).coeFn_toLp

end FiberMap

section RoundOperators

variable {n : ℕ} {τ : Measure (Amb n)} [IsFiniteMeasure τ]
variable {hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n}

/-- Trace as a continuous linear map in the finite-dimensional Hessian fiber. -/
def traceFiber (n : ℕ) : End n →L[ℝ] ℝ :=
  ({ toFun := fun T : End n => LinearMap.trace ℝ (Amb n) T.toLinearMap
     map_add' := fun T U => by simp
     map_smul' := fun c T => by simp } : End n →ₗ[ℝ] ℝ).toContinuousLinearMap

omit [IsFiniteMeasure τ] in
theorem norm_ae_bounded_round {F : Type*} [NormedAddCommGroup F]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n)
    {f : Amb n → F} (hf : ContinuousOn f (sphere (0 : Amb n) (Real.sqrt n))) :
    ∃ C : ℝ, ∀ᵐ x ∂τ, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hf
  exact ⟨C, hτ.mono (fun x hx => hC x (by simpa using hx))⟩

/-- First-coordinate projection of the physical second-order graph. -/
def roundH2Value : roundH2 τ hτ →L[ℝ] Lp ℝ 2 τ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (roundH2 τ hτ).subtypeL

/-- Hessian projection of the physical second-order graph. -/
def roundH2Hess : roundH2 τ hτ →L[ℝ] Lp (End n) 2 τ :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (roundH2 τ hτ).subtypeL

def stressTraceFiber (A : Amb n → End n) (x : Amb n) : End n →L[ℝ] ℝ :=
  -((traceFiber n).comp ((ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)) (A x)))

theorem continuous_stressTraceFiber {A : Amb n → End n} (hA : Continuous A) :
    Continuous (stressTraceFiber A) := by
  unfold stressTraceFiber
  have htrace : Continuous (fun _ : Amb n => traceFiber n) := continuous_const
  exact (htrace.clm_comp
    ((ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)).continuous.comp hA)).neg

/-- The actual stress operator on the round second-order graph. -/
def roundH2L (A : Amb n → End n) (hA : Continuous A) :
    roundH2 τ hτ →L[ℝ] Lp ℝ 2 τ := by
  let T := stressTraceFiber A
  have hT : Continuous T := continuous_stressTraceFiber hA
  let hbound := norm_ae_bounded_round (τ := τ) (F := End n →L[ℝ] ℝ) hτ hT.continuousOn
  exact (lpFiber T hT.aestronglyMeasurable hbound.choose hbound.choose_spec).comp roundH2Hess

/-- The coefficient of the scaled volume Laplacian. Its behavior away from
the supporting sphere is irrelevant to the resulting `L²` map. -/
def volumeTraceFiber (s : ℝ) (ρ : Amb n → ℝ) (x : Amb n) : End n →L[ℝ] ℝ :=
  (-(s / ρ x)) • traceFiber n

omit [IsFiniteMeasure τ] in
theorem measurable_volumeTraceFiber (s : ℝ) {ρ : Amb n → ℝ} (hρ : Continuous ρ) :
    AEStronglyMeasurable (volumeTraceFiber s ρ) τ := by
  have hscalar : Measurable (fun x => -(s / ρ x)) :=
    (measurable_const.div hρ.measurable).neg
  exact hscalar.aestronglyMeasurable.smul aestronglyMeasurable_const

omit [IsFiniteMeasure τ] in
theorem continuousOn_volumeTraceFiber (s : ℝ) {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (hpositive : ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x) :
    ContinuousOn (volumeTraceFiber s ρ) (sphere (0 : Amb n) (Real.sqrt n)) := by
  have hscalar : ContinuousOn (fun x => -(s / ρ x)) (sphere (0 : Amb n) (Real.sqrt n)) :=
    (continuousOn_const.div hρ.continuousOn
      (fun x hx => ne_of_gt (hpositive x (by simpa using hx)))).neg
  exact hscalar.smul continuousOn_const

/-- The actual scaled Laplacian on the same second-order domain as the
stress operator. -/
def roundH2X (s : ℝ) (ρ : Amb n → ℝ) (hρ : Continuous ρ)
    (hpositive : ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x) :
    roundH2 τ hτ →L[ℝ] Lp ℝ 2 τ := by
  let T := volumeTraceFiber s ρ
  let hbound := norm_ae_bounded_round (τ := τ) (F := End n →L[ℝ] ℝ) hτ
    (continuousOn_volumeTraceFiber s hρ hpositive)
  exact (lpFiber T (measurable_volumeTraceFiber s hρ) hbound.choose hbound.choose_spec).comp roundH2Hess

theorem roundH2Hess_smooth_ae {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundH2Hess (smoothRoundH2 τ hτ f hf) =ᵐ[τ] hessS f :=
  (memLp_roundSupport hτ (contDiff_roundHess hf).continuous).coeFn_toLp

theorem roundH2L_smooth_ae {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {A : Amb n → End n} (hA : Continuous A) :
    roundH2L A hA (smoothRoundH2 τ hτ f hf) =ᵐ[τ] Lop A f := by
  let T := stressTraceFiber A
  have hT : Continuous T := continuous_stressTraceFiber hA
  let hbound := norm_ae_bounded_round (τ := τ) (F := End n →L[ℝ] ℝ) hτ hT.continuousOn
  let hess := roundH2Hess (smoothRoundH2 τ hτ f hf)
  change lpFiber T hT.aestronglyMeasurable hbound.choose hbound.choose_spec hess =ᵐ[τ] _
  filter_upwards [lpFiber_ae T hT.aestronglyMeasurable hbound.choose hbound.choose_spec hess,
    roundH2Hess_smooth_ae (τ := τ) (hτ := hτ) hf]
    with x hx hhx
  rw [hx, hhx]
  rfl

theorem roundH2X_smooth_ae {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (hpositive : ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x) :
    roundH2X s ρ hρ hpositive (smoothRoundH2 τ hτ f hf) =ᵐ[τ] Xop s ρ f := by
  let T := volumeTraceFiber s ρ
  let hbound := norm_ae_bounded_round (τ := τ) (F := End n →L[ℝ] ℝ) hτ
    (continuousOn_volumeTraceFiber s hρ hpositive)
  let hess := roundH2Hess (smoothRoundH2 τ hτ f hf)
  change lpFiber T (measurable_volumeTraceFiber s hρ) hbound.choose hbound.choose_spec hess =ᵐ[τ] _
  filter_upwards [lpFiber_ae T (measurable_volumeTraceFiber s hρ) hbound.choose hbound.choose_spec hess,
    roundH2Hess_smooth_ae (τ := τ) (hτ := hτ) hf]
    with x hx hhx
  rw [hx, hhx]
  change -(s / ρ x) * lapS f x = -(s * lapS f x) / ρ x
  ring

end RoundOperators

end YauGap.Moving
