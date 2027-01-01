module

public import Gap.Geometry.CommonTensorSourceCosts
public import Gap.Selection.RotationTensorSupportedDistribution
public import Gap.Selection.DenseHilbertDual

/-! # Supported rank-two curvature load with a merely measurable charge -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {A : Amb n → End n} {s c C T t h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_charge_memLp {S : CommonPhysicalSources hn p pair s ι} (hs : 0 ≤ s)
    (hg : AEStronglyMeasurable g (weighted ρ)) (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g x = 0)
    (hI : Integrable (fun x => g x^2/S.weight x) (weighted ρ)) :
    MemLp g 2 (weighted ρ) := by
  let H := ∑ i ∈ S.indices, S.c i*(S.component i).M^4
  apply (memLp_two_iff_integrable_sq hg).mpr
  refine (hI.const_mul H).mono' (hg.pow 2) ?_
  filter_upwards [hZero,(S.weight_bounded hs).2.2] with x hz hH
  have hPos := (S.weight_bounded hs).1 x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases eq_or_lt_of_le hPos with h₀ | h₀
  · simp [hz h₀.symm]
  · calc
      _ = S.weight x*(g x^2/S.weight x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (div_nonneg (sq_nonneg _) hPos)

def curvatureLine (A : Amb n → End n) (V : Amb n → End n) (x : Amb n) : ℝ :=
  ⟪tensorCoordinates (localCurvatureCoefficient A x),tensorCoordinates (V x)⟫_ℝ

theorem curvatureLine_cont (pair : SmoothPair ρ A) {V : Amb n → End n} (hV : Continuous V) :
    Continuous (curvatureLine A V) :=
  (tensorCoordinates.toContinuousLinearMap.continuous.comp
    (localCurvatureCoefficient_smooth pair).continuous).inner
      (tensorCoordinates.toContinuousLinearMap.continuous.comp hV)

def weakCurvatureFunctional (pair : SmoothPair ρ A) (hg : MemLp g 2 (weighted ρ)) :
    SmoothTensorFields n →ₗ[ℝ] ℝ where
  toFun Y := ∫ x, g x * curvatureLine A Y.val x ∂weighted ρ
  map_add' U V := by
    let μ := weighted ρ
    have hI (Y : SmoothTensorFields n) : Integrable (fun x => g x*curvatureLine A Y.val x) μ := by
      let : IsProbabilityMeasure μ := pair.2.2.1.1
      have hy := memLp_roundSupport pair.2.2.1.2.1 (curvatureLine_cont pair (smoothTensor Y).continuous)
      exact memLp_one_iff_integrable.mp (hg.mul hy)
    change (∫ x, g x * curvatureLine A (U.val+V.val) x ∂μ) = _
    simp only [curvatureLine,Pi.add_apply,map_add,inner_add_right,mul_add]
    have hu : Integrable (fun x => g x*curvatureLine A U.val x) μ := hI U
    have hv : Integrable (fun x => g x*curvatureLine A V.val x) μ := hI V
    have hEq := integral_add hu hv
    exact hEq
  map_smul' a U := by
    change (∫ x, g x * curvatureLine A (a • U.val) x ∂weighted ρ) = a * _
    have hh (x : Amb n) : g x*curvatureLine A (a • U.val) x = a*(g x*curvatureLine A U.val x) := by
      simp only [curvatureLine,Pi.smul_apply,map_smul,real_inner_smul_right]
      ring
    simp_rw [hh,integral_const_mul]

theorem curvatureLine_roundPair (hn : 0 < n) (pair : SmoothPair ρ A)
    (f : Amb n → ℝ) (Y : Amb n → End n) :
    roundTensorPair n (tensorCurvatureSource (normalChargeTensor ρ A f)) Y =
      ∫ x, f x*curvatureLine A Y x ∂weighted ρ := by
  rw [weighted_integral_eq_mul pair]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change ⟪tensorCoordinates (tensorCurvatureSource (normalChargeTensor ρ A f) x),tensorCoordinates (Y x)⟫_ℝ =
      ρ x*(f x*curvatureLine A Y x)
  rw [curvatureCharge_source_eq hn pair f hx,map_smul,real_inner_smul_left,curvatureLine]
  ring

set_option maxHeartbeats 1600000 in
theorem common_weak_curvature_load {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (hn₂ : 2 ≤ n) (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1)
    (hg : AEStronglyMeasurable g (weighted ρ))
    (hSupp : ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g x = 0)
    (hI : Integrable (fun x => g x^2/S.weight x) (weighted ρ)) :
    let D := Components.traceConstant C*s*h^(49/100 : ℝ)*Components.cost S g
    let I := {x | ‖x‖ = Real.sqrt n ∧
      |(commonMovingHeatLevel S B.hs).level t x| ≤ Components.radius c C}
    ∃ Y : tensorSobolevSpace n (h*t), ‖Y‖ ≤ 3*Real.sqrt D ∧ TensorDistributionSupported Y I ∧
      TensorDistributionLoad Y (tensorCurvatureSource (normalChargeTensor ρ A g)) := by
  intro D I
  let τ := weighted ρ
  let S₀ := centralBand c C s S.scale t
  let F := weakCurvatureFunctional pair (common_charge_memLp B.hs.le hg hZero hI)
  let g₀ := S₀.indicator (hg.mk g)
  have hmS : MeasurableSet S₀ := Transport.band_measurable S B.hs.le c C t
  have hg₀ : Measurable g₀ := hg.stronglyMeasurable_mk.measurable.indicator hmS
  have hgEq : g =ᵐ[τ] g₀ := by
    filter_upwards [hg.ae_eq_mk,pair.2.2.1.2.1] with x hx hnx
    by_cases hxS : x ∈ S₀
    · rwa [show g₀ x = _ from indicator_of_mem hxS _]
    · rw [show g₀ x = _ from indicator_of_notMem hxS _,hSupp x hnx hxS]
  have hSrc : Components.Source S c C t g₀ := by
    refine ⟨hg₀,fun x _ hx => indicator_of_notMem hx _,?_,?_⟩
    · exact (hZero.and hgEq).mono fun x hx hw => hx.2.symm.trans (hx.1 hw)
    · exact hI.congr (hgEq.mono fun x hx => congrArg (fun z => z^2/S.weight x) hx)
  have hEq (Y : SmoothTensorFields n) (f : Amb n → ℝ) :=
    curvatureLine_roundPair hn pair f Y.val
  have hCeq : Components.cost S g = Components.cost S g₀ :=
    integral_congr_ae (hgEq.mono fun x hx => congrArg (fun z => z^2/S.weight x) hx)
  have hDual := common_curvature_source_cost B hn₂ ht hh hSrc
  have hBound (V : SmoothTensorFields n) :
      |F V| ≤ 3*Real.sqrt D*‖tensorSobolevJet n (h*t) V‖ := by
    have hp : F V = roundTensorPair n (tensorCurvatureSource (normalChargeTensor ρ A g₀)) V.val := by
      rw [hEq]
      exact integral_congr_ae (hgEq.mono fun x hx => congrArg (fun z => z*curvatureLine A V.val x) hx)
    have hDeq : D = Components.traceConstant C*s*h^(49/100 : ℝ)*Components.cost S g₀ :=
      congrArg (fun z => Components.traceConstant C*s*h^(49/100 : ℝ)*z) hCeq
    rw [hp,tensorSobolevJet_norm (mul_nonneg hh.1.le ht.1.le),hDeq]
    exact hDual V.val (smoothTensor V)
  obtain ⟨Y,hY,hR⟩ := exists_denseHilbert_dual (D := SmoothTensorFields n)
    (H := tensorSobolevSpace n (h*t)) (tensorSobolevJet n (h*t))
    (tensorSobolevJet_dense n (h*t)) F (by positivity : 0 ≤ 3*Real.sqrt D) hBound
  refine ⟨Y,hY,?_,fun W => (hR W).trans (hEq W g).symm⟩
  intro V hV
  rw [hR]
  change (∫ x, g x*curvatureLine A V.val x ∂τ) = 0
  rw [← integral_zero (μ := τ) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  by_cases hIn : x ∈ S₀
  · have hI : x ∈ I := ⟨hx,Components.support_radius B hIn⟩
    have hx' : x ∈ Metric.sphere (0 : Amb n) (Real.sqrt n) := by rwa [Metric.mem_sphere,dist_zero_right]
    have h0 : V.val x = 0 := (hV x hI).eq_of_nhdsWithin hx'
    simp [curvatureLine,h0]
  · exact mul_eq_zero.mpr (Or.inl (hSupp x hx hIn))


theorem weakCurvature_pair_measurable {X : Type*} [MeasurableSpace X] {f : X → Amb n → ℝ}
    (hf : Measurable (Function.uncurry f)) (pair : SmoothPair ρ A)
    {Y : Amb n → End n} (hY : Continuous Y) :
    Measurable (fun r => ∫ x, f r x*curvatureLine A Y x ∂weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  exact (hf.mul ((curvatureLine_cont pair hY).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

end YauGap.Geometry
