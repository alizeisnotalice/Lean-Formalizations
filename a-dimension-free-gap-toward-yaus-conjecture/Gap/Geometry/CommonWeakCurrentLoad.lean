module

public import Gap.Geometry.CommonWeakCurrent

/-! # Supported weak rank-one load of the common intrinsic current -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_current_field_memLp {S : CommonPhysicalSources hn p pair s ι} (hs : 0 ≤ s)
    {d : Amb n → Amb n} (hd : AEStronglyMeasurable d (weighted ρ))
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d x = 0)
    (hBudget : Integrable (currentFisher A d S.weight) (weighted ρ)) :
    MemLp (fun x => A x (d x)) 2 (weighted ρ) := by
  let τ := weighted ρ
  let M := ∑ i ∈ S.indices, S.c i*(S.component i).M^4
  let R (x : Amb n) := A x (d x)
  let E (x : Amb n) := ‖R x‖^2
  let ev : End n × Amb n → Amb n := fun p => p.1 p.2
  have hev : Continuous ev := continuous_fst.clm_apply continuous_snd
  have hmR : AEStronglyMeasurable R τ :=
    hev.comp_aestronglyMeasurable (pair.2.1.continuous.aestronglyMeasurable.prodMk hd)
  apply (memLp_two_iff_integrable_sq_norm hmR).mpr
  apply (hBudget.const_mul M).mono' (hmR.norm.pow 2)
  filter_upwards [pair.2.2.1.2.1,hZero,(S.weight_bounded hs).2.2] with x hx hz hM
  have hPos := (S.weight_bounded hs).1 x
  have hF : 0 ≤ ⟪A x (d x),d x⟫_ℝ := (pair.2.2.2 x hx).2.1.2.2.1 _
  change ‖E x‖ ≤ M*currentFisher A d S.weight x
  rw [Real.norm_of_nonneg (sq_nonneg _),currentFisher]
  rcases eq_or_lt_of_le hPos with h₀ | h₀
  · simp [R,hz h₀.symm,h₀.symm]
  · apply (potential_stress_apply_sq_le (pair.2.2.2 x hx).2.1 (d x)).trans
    calc
      _ = S.weight x*(⟪A x (d x),d x⟫_ℝ/S.weight x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (div_nonneg hF hPos)

def weakCurrentFunctional (pair : SmoothPair ρ A) {R : Amb n → Amb n}
    (hR : MemLp R 2 (weighted ρ)) : RankOne.SmoothTangent n →ₗ[ℝ] ℝ where
  toFun Y := ∫ x, ⟪R x,Y.val x⟫_ℝ ∂weighted ρ
  map_add' U V := by
    let μ := weighted ρ
    have hI (Y : RankOne.SmoothTangent n) : Integrable (fun x => ⟪R x,Y.val x⟫_ℝ) μ := by
      let : IsProbabilityMeasure μ := pair.2.2.1.1
      have hy := memLp_roundSupport pair.2.2.1.2.1 (RankOne.smoothTangent Y).1.continuous
      apply (L2.integrable_inner (hR.toLp R) (hy.toLp Y.val)).congr
      filter_upwards [hR.coeFn_toLp,hy.coeFn_toLp] with x hx hy
      rw [hx,hy]
    change (∫ x, ⟪R x,U.val x+V.val x⟫_ℝ ∂μ) = _
    simp_rw [inner_add_right,integral_add (hI U) (hI V)]
    rfl
  map_smul' a U := by
    change (∫ x, ⟪R x,a • U.val x⟫_ℝ ∂weighted ρ) = a * _
    simp_rw [real_inner_smul_right,integral_const_mul]

set_option maxHeartbeats 800000 in
theorem common_weak_current_load {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1) {d : Amb n → Amb n}
    (hd : AEStronglyMeasurable d (weighted ρ))
    (hSupp : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d x = 0)
    (hBudget : Integrable (currentFisher A d S.weight) (weighted ρ)) :
    let D := Components.traceConstant C*s*h^(49/100 : ℝ)*
        (∫ x, currentFisher A d S.weight x ∂weighted ρ)
    let I := {x | ‖x‖ = Real.sqrt n ∧
      |(commonMovingHeatLevel S B.hs).level t x| ≤ Components.radius c C}
    ∃ Y : rankThreeSobolevSpace n (h*t),
      ‖Y‖ ≤ Real.sqrt D*Real.sqrt 2 ∧ RankOne.IsWeakVector hn Y ∧
      RankOne.WeakVectorSupported Y I ∧ ∀ W : RankOne.SmoothTangent n,
        ⟪Y,rankThreeSobolevJet n (h*t) (RankOne.smoothEmbed n W)⟫_ℝ =
          ∫ x, ⟪A x (d x),W.val x⟫_ℝ ∂weighted ρ := by
  intro D I
  let R (x : Amb n) := A x (d x)
  have hR : MemLp R 2 (weighted ρ) := common_current_field_memLp B.hs.le hd hZero hBudget
  let F := weakCurrentFunctional pair hR
  have hD := common_weak_current_dual B ht hh hd hSupp hZero hBudget
  have hBound (W : RankOne.SmoothTangent n) :
      |F W| ≤ Real.sqrt D * RankOne.hOne (h*t) W.val := by
    have heq : F W = roundVectorPair n (fun x => ρ x • R x) W.val := by
      change (∫ x, ⟪R x,W.val x⟫_ℝ ∂weighted ρ) = _
      rw [weighted_integral_eq_mul pair]
      simp only [roundVectorPair,real_inner_smul_left]
    rw [heq]
    exact hD W.val (RankOne.smoothTangent W).1 (RankOne.smoothTangent W).2
  have hSupport (W : RankOne.SmoothTangent n)
      (hW : ∀ x ∈ I, W.val =ᶠ[𝓝[Metric.sphere (0 : Amb n) (Real.sqrt n)] x] 0) :
      F W = 0 := by
    change (∫ x, ⟪R x,W.val x⟫_ℝ ∂weighted ρ) = 0
    rw [← integral_zero (μ := weighted ρ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1,hSupp] with x hx hs
    by_cases hIn : x ∈ centralBand c C s S.scale t
    · have hI : x ∈ I := ⟨hx,Components.support_radius B hIn⟩
      have hx' : x ∈ Metric.sphere (0 : Amb n) (Real.sqrt n) := by
        rwa [Metric.mem_sphere,dist_zero_right]
      have hW₀ : W.val x = 0 := (hW x hI).eq_of_nhdsWithin hx'
      rw [hW₀,inner_zero_right]
    · simp [R,hs hIn]
  exact RankOne.exists_weakVector_supported hn (mul_pos hh.1 ht.1) F
    (Real.sqrt_nonneg D) hBound hSupport

theorem weakCurrent_pair_measurable {X : Type*} [MeasurableSpace X] {d : X → Amb n → Amb n}
    (hd : Measurable (Function.uncurry d)) (pair : SmoothPair ρ A) {Y : Amb n → Amb n}
    (hY : Continuous Y) :
    Measurable (fun r => ∫ x, ⟪A x (d r x),Y x⟫_ℝ ∂weighted ρ) := by
  let ev : End n × Amb n → Amb n := fun p => p.1 p.2
  have hev : Continuous ev := continuous_fst.clm_apply continuous_snd
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hm : Measurable (fun z : X × Amb n => A z.2 (d z.1 z.2)) :=
    hev.measurable.comp ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk hd)
  exact (hm.inner (hY.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

end YauGap.Geometry
