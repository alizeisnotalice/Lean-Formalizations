module

public import Gap.Moving.AuxiliaryQuartic
public import Gap.Moving.LpQuarticTime
public import Gap.Moving.KernelLpTime
public import Gap.Moving.HeatNormalScore
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsicAuxiliaryGraph_bounded (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ M : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ f) (hfM : ∀ᵐ x ∂weighted ρ, f x ≤ M) (l : ℝ) :
    ∀ᵐ x ∂weighted ρ, weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) x ∈ Icc 0 M := by
  have hp := (Lp.coeFn_nonneg _).mpr (intrinsicAuxiliaryGraph_nonneg hn p h hθ hf l)
  filter_upwards [hp,intrinsicAuxiliaryGraph_le_const hn p h hθ l M hfM] with x hpx hMx
  exact ⟨hpx,hMx⟩

/-- The actual evolving positive correction, with its quartic in L². -/
def auxiliaryQuarticLp (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {θ M : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ f) (hfM : ∀ᵐ x ∂weighted ρ, f x ≤ M) (C l : ℝ) : Lp ℝ 2 (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  exact (C*l^4) • boundedLpQuartic (weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l))
    (intrinsicAuxiliaryGraph_bounded hn p h hθ hf hfM l)

theorem auxiliaryQuarticLp_ae (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {θ M : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ f) (hfM : ∀ᵐ x ∂weighted ρ, f x ≤ M) (C l : ℝ) :
    auxiliaryQuarticLp hn p h hθ hf hfM C l =ᵐ[weighted ρ]
      auxiliaryQuartic C l p (intrinsicAuxiliaryGraph hn p h hθ f l) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let u := intrinsicAuxiliaryGraph hn p h hθ f l
  let V := weightedH2Value p u
  let hV := intrinsicAuxiliaryGraph_bounded hn p h hθ hf hfM l
  let Q := boundedLpQuartic V hV
  filter_upwards [boundedLpQuartic_ae V hV, Lp.coeFn_smul (C*l^4) Q,hV] with x hx hs hVx
  change ((C*l^4) • Q) x = _
  rw [hs]
  change C*l^4 * Q x = _
  rw [hx]
  simp only [auxiliaryQuartic, obstacleWeight, sub_zero]
  change C*l^4*(V x)^4 = C*l^4*(max (V x) 0)^4
  rw [max_eq_left hVx.1]

theorem auxiliaryQuarticLp_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ f) (hfM : ∀ᵐ x ∂weighted ρ, f x ≤ M) (C : ℝ) {t : ℝ}
    (ht : 0 < t) (hθt : 0 < θ - 2*t) :
    ∃ d : Lp ℝ 2 (weighted ρ),
      HasDerivAt (auxiliaryQuarticLp hn p h hθ hf hfM C) d t ∧
      d =ᵐ[weighted ρ] auxiliaryQuartic_dot C t p h (intrinsicAuxiliaryGraph hn p h hθ f t) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let u := fun r => intrinsicAuxiliaryGraph hn p h hθ f r
  let V := fun r => weightedH2Value p (u r)
  let hV := intrinsicAuxiliaryGraph_bounded hn p h hθ hf hfM
  let Q := fun r => boundedLpQuartic (V r) (hV r)
  let L := weightedH2L p A h.2.1.continuous (u t)
  let B := quarticFiber (V t) (V t)
  let hB := quarticFiber_aesm (V t) (V t)
  let hBC := quarticFiber_bound (V t) (V t) hM (hV t) (hV t)
  let dQ := lpFiber B hB (4*M^3) hBC ((2 : ℝ) • L)
  have hG : HasDerivAt V ((2 : ℝ) • L) t := intrinsicAuxiliaryGraph_hasDerivAt hn p h hθ f hθt
  have hQ : HasDerivAt Q dQ t := hasDerivAt_boundedLpQuartic hM hV hG
  have hs : HasDerivAt (fun r => C * r^4) (C * (4*t^3)) t := by simpa using (hasDerivAt_pow 4 t).const_mul C
  refine ⟨(C*t^4) • dQ + (C*(4*t^3)) • Q t, hs.smul hQ, ?_⟩
  filter_upwards [Lp.coeFn_add ((C*t^4) • dQ) ((C*(4*t^3)) • Q t),
    Lp.coeFn_smul (C*t^4) dQ, Lp.coeFn_smul (C*(4*t^3)) (Q t),
    lpFiber_ae B hB (4*M^3) hBC ((2 : ℝ) • L), Lp.coeFn_smul (2 : ℝ) L,
    boundedLpQuartic_ae (V t) (hV t), hV t] with x ha hsm hsm' hd hd' hQx hx
  rw [ha]
  change ((C*t^4) • dQ) x + ((C*(4*t^3)) • Q t) x = _
  rw [hsm,hsm']
  change C*t^4 * dQ x + C*(4*t^3) * Q t x = _
  rw [show dQ x = B x (((2 : ℝ) • L) x) from hd, hd', show Q t x = (V t x)^4 from hQx]
  change C*t^4*(quarticSlopeCoeff (V t x) (V t x) * (2*L x)) + C*(4*t^3)*(V t x)^4 = _
  simp only [auxiliaryQuartic_dot, auxiliaryQuartic, obstacleWeight, sub_zero]
  change _ = 4/t*(C*t^4*posPow 4 (V t x)) + 8*(C*t^4)*posPow 3 (V t x)*L x
  have hx' : 0 ≤ V t x := hx.1
  simp only [posPow,max_eq_left hx',quarticSlopeCoeff]
  field_simp
  ring

/-- Differentiation of the actual moving heat density against the stress
measure. Both the kernel derivative and the correction derivative are kept. -/
theorem moving_heat_density_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (hfM : ∀ᵐ x ∂weighted ρ, f x ≤ M)
    (W : Lp ℝ 2 (weighted ρ)) (C : ℝ) {t : ℝ} (ht : 0 < t) (hθt : 0 < θ-2*t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let R := fun r => auxiliaryQuartic C r p (intrinsicAuxiliaryGraph hn p h hθ f r)
    let Rt := auxiliaryQuartic_dot C t p h (intrinsicAuxiliaryGraph hn p h hθ f t)
    HasDerivAt (fun r => stressHeatApply (weighted ρ) (W+R r) r x)
      (stressHeatApply (weighted ρ) Rt t x +
        ∫ y, lapS (kernel n t x) y * (W+R t) y ∂weighted ρ) t := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let R := fun r => auxiliaryQuartic C r p (intrinsicAuxiliaryGraph hn p h hθ f r)
  let Rt := auxiliaryQuartic_dot C t p h (intrinsicAuxiliaryGraph hn p h hθ f t)
  let τ := weighted ρ
  let F := auxiliaryQuarticLp hn p h hθ hf hfM C
  obtain ⟨d,hd,hdae⟩ := auxiliaryQuarticLp_hasDerivAt hn p h hθ hM hf hfM C ht hθt
  have ht₂ : t/2 < t := half_lt_self ht
  let K := heatKernelLp hn (half_pos ht) h.2.2.1.2.1 x
  let D := (heatKernelLap_memLp hn ht h.2.2.1.2.1 x).toLp (lapS (kernel n t x))
  have hD : HasDerivAt K D t := heatKernelLp_hasDerivAt hn (half_pos ht) ht₂ h.2.2.1.2.1 hx
  have hF : HasDerivAt (fun r => W + F r) d t := by
    exact hd.const_add W
  have hmix := hD.inner ℝ hF
  have hK (r : ℝ) (hr : t/2 ≤ r) : K r =ᵐ[τ] kernel n r x := by
    simpa only [K,max_eq_right hr] using heatKernelLp_ae hn (half_pos ht) h.2.2.1.2.1 x r
  have hFR (r : ℝ) : W + F r =ᵐ[τ] (W+R r) := by
    filter_upwards [Lp.coeFn_add W (F r), auxiliaryQuarticLp_ae hn p h hθ hf hfM C r]
      with y hsum hFry
    rw [hsum]
    change W y + F r y = W y + R r y
    rw [show F r y = R r y from hFry]
  have hmix₁ : ⟪K t,d⟫_ℝ = stressHeatApply τ Rt t x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK t ht₂.le,hdae] with y hy hdy
    rw [hy, hdy, Real.inner_apply]
  have hmix₂ : ⟪D,W + F t⟫_ℝ = ∫ y, lapS (kernel n t x) y * (W+R t) y ∂τ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(heatKernelLap_memLp hn ht h.2.2.1.2.1 x).coeFn_toLp, hFR t] with y hy hFy
    rw [show D y = lapS (kernel n t x) y from hy, hFy, Real.inner_apply]
  have hmixEq : (fun r => stressHeatApply τ (W+R r) r x) =ᶠ[𝓝 t]
      fun r => ⟪K r,W+F r⟫_ℝ := by
    filter_upwards [eventually_gt_nhds ht₂] with r hr
    rw [L2.inner_def]
    symm
    apply integral_congr_ae
    filter_upwards [hK r hr.le, hFR r] with y hy hFy
    rw [hy,hFy,Real.inner_apply]
  rw [hmix₁,hmix₂] at hmix
  exact hmix.congr_of_eventuallyEq hmixEq

end YauGap.Moving
