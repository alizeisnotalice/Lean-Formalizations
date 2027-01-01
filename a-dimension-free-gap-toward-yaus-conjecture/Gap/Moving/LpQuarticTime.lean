module

public import Gap.Moving.LpFiberConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace YauGap.Moving

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def quarticSlopeCoeff (a b : ℝ) : ℝ := a^3+a^2*b+a*b^2+b^3

theorem quarticSlopeCoeff_abs_le {a b M : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    |quarticSlopeCoeff a b| ≤ 4*M^3 := by
  have hA := ha.1
  have hB := hb.1
  have hA' := ha.2
  have hB' := hb.2
  have hM := hA.trans ha.2
  unfold quarticSlopeCoeff
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ M^3+M^2*M+M*M^2+M^3 := by gcongr
    _ = _ := by ring

theorem boundedLpQuartic_mem (f : Lp ℝ 2 μ) {M : ℝ}
    (hf : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) : MemLp (fun x => (f x)^4) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => (f x)^4) μ :=
    (continuous_id.pow 4).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  apply MemLp.of_bound hm (M^4)
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_pow_left₀ hx.1 hx.2 4

def boundedLpQuartic (f : Lp ℝ 2 μ) {M : ℝ}
    (hf : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) : Lp ℝ 2 μ :=
  (boundedLpQuartic_mem f hf).toLp (fun x => (f x)^4)

theorem boundedLpQuartic_ae (f : Lp ℝ 2 μ) {M : ℝ}
    (hf : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) : boundedLpQuartic f hf =ᵐ[μ] (fun x => (f x)^4) :=
  (boundedLpQuartic_mem f hf).coeFn_toLp

def quarticFiber (u v : Lp ℝ 2 μ) (x : X) : ℝ →L[ℝ] ℝ :=
  (quarticSlopeCoeff (u x) (v x)) • ContinuousLinearMap.id ℝ ℝ

omit [IsFiniteMeasure μ] in
theorem quarticFiber_aesm (u v : Lp ℝ 2 μ) : AEStronglyMeasurable (quarticFiber u v) μ := by
  have ha := Lp.aestronglyMeasurable u
  have hb := Lp.aestronglyMeasurable v
  have hPow {v : X → ℝ} (hv : AEStronglyMeasurable v μ) (k : ℕ) :
      AEStronglyMeasurable (fun x => v x ^ k) μ := (continuous_id.pow k).comp_aestronglyMeasurable hv
  exact ((((hPow ha 3).add ((hPow ha 2).mul hb)).add
    (ha.mul (hPow hb 2))).add (hPow hb 3)).smul aestronglyMeasurable_const

omit [IsFiniteMeasure μ] in
theorem quarticFiber_bound (u v : Lp ℝ 2 μ) {M : ℝ} (_hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc 0 M) (hv : ∀ᵐ x ∂μ, v x ∈ Icc 0 M) :
    ∀ᵐ x ∂μ, ‖quarticFiber u v x‖ ≤ 4*M^3 := by
  filter_upwards [hu,hv] with x hx hy
  rw [quarticFiber, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (quarticSlopeCoeff_abs_le hx hy)

theorem quarticFiber_eq (u v : Lp ℝ 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc 0 M) (hv : ∀ᵐ x ∂μ, v x ∈ Icc 0 M) :
    boundedLpQuartic u hu - boundedLpQuartic v hv =
      lpFiber (quarticFiber u v) (quarticFiber_aesm u v) (4*M^3)
        (quarticFiber_bound u v hM hu hv) (u-v) := by
  apply Lp.ext
  filter_upwards [boundedLpQuartic_ae u hu, boundedLpQuartic_ae v hv,
    Lp.coeFn_sub (boundedLpQuartic u hu) (boundedLpQuartic v hv), Lp.coeFn_sub u v,
    lpFiber_ae (quarticFiber u v) (quarticFiber_aesm u v) (4*M^3)
      (quarticFiber_bound u v hM hu hv) (u-v)] with x hx hy hxy hUV hF
  rw [hxy,hF]
  change boundedLpQuartic u hu x - boundedLpQuartic v hv x = quarticFiber u v x ((u-v) x)
  rw [hx,hy,hUV]
  change (u x)^4 - (v x)^4 = quarticSlopeCoeff (u x) (v x) * (u x - v x)
  unfold quarticSlopeCoeff
  ring

/-- Along a differentiable L² curve with bounded nonnegative values, the
quartic chain rule holds in the actual L² space. -/
theorem hasDerivAt_boundedLpQuartic {u : ℝ → Lp ℝ 2 μ} {d : Lp ℝ 2 μ} {t M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ r, ∀ᵐ x ∂μ, u r x ∈ Icc 0 M) (hu : HasDerivAt u d t) :
    HasDerivAt (fun r => boundedLpQuartic (u r) (hU r))
      (lpFiber (quarticFiber (u t) (u t)) (quarticFiber_aesm (u t) (u t)) (4*M^3)
        (quarticFiber_bound (u t) (u t) hM (hU t) (hU t)) d) t := by
  let V := fun r => boundedLpQuartic (u r) (hU r)
  let B := fun r => quarticFiber (u r) (u t)
  let L := fun r => lpFiber (B r) (quarticFiber_aesm (u r) (u t)) (4*M^3)
    (quarticFiber_bound (u r) (u t) hM (hU r) (hU t))
  change HasDerivAt V (L t d) t
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_subseq_tendsto
  intro seq hseq
  have htend := hu.continuousAt.tendsto.comp (hseq.mono_right nhdsWithin_le_nhds)
  obtain ⟨k,hk,hkAE⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  let r := seq ∘ k
  have hr := hseq.comp hk.tendsto_atTop
  have hSlope := hu.tendsto_slope.comp hr
  have hB : ∀ᵐ x ∂μ, Tendsto (fun j => B (r j) x) atTop (𝓝 (B t x)) := by
    filter_upwards [hkAE] with x hx
    change Tendsto (fun j => quarticSlopeCoeff (u (r j) x) (u t x) • ContinuousLinearMap.id ℝ ℝ)
      atTop (𝓝 (quarticSlopeCoeff (u t x) (u t x) • ContinuousLinearMap.id ℝ ℝ))
    have hc : Continuous (fun a : ℝ => quarticSlopeCoeff a (u t x) • ContinuousLinearMap.id ℝ ℝ) := by
      unfold quarticSlopeCoeff
      fun_prop
    exact hc.continuousAt.tendsto.comp hx
  have he := tendsto_lpFiber (fun j => B (r j)) (B t)
    (fun j => quarticFiber_aesm (u (r j)) (u t)) (quarticFiber_aesm (u t) (u t))
    (show 0 ≤ 4*M^3 by positivity)
    (fun j => quarticFiber_bound (u (r j)) (u t) hM (hU (r j)) (hU t))
    (quarticFiber_bound (u t) (u t) hM (hU t) (hU t)) hB
    (fun j => slope u t (r j)) d hSlope
  refine ⟨k, he.congr ?_⟩
  intro j
  change L (r j) (slope u t (r j)) = slope V t (r j)
  rw [slope_def_module, slope_def_module, map_smul]
  exact congrArg ((r j-t)⁻¹ • ·) (quarticFiber_eq (u (r j)) (u t) hM (hU (r j)) (hU t)).symm

end YauGap.Moving
