module

public import Gap.Angular.ActualClippingMajorant
public import Gap.Angular.QuadraticSeminorm
public import Gap.Selection.PhysicalDefectForm

open Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def graphClipForm (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) :
    RoundDomain n →L[ℝ] RoundDomain n →L[ℝ] ℝ :=
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  pullInner (weightedH2Value p) (weightedH2Value p) +
  pullInner (weightedH2L p A h.2.1.continuous) (weightedH2Value p) +
  s • pullInner G G

theorem graphClipForm_apply (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ)
    (u v : RoundDomain n) :
    graphClipForm p h s u v =
      ⟪weightedH2Value p u,weightedH2Value p v⟫ +
      ⟪weightedH2L p A h.2.1.continuous u,weightedH2Value p v⟫ +
      s * ⟪roundH2Gradient u,roundH2Gradient v⟫ := rfl

noncomputable def graphClipNorm (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ)
    (u : RoundDomain n) : ℝ :=
  Real.sqrt (graphClipForm p h s u u)

theorem graphClipForm_symm (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) (u v : RoundDomain n) : graphClipForm p h s u v = graphClipForm p h s v u := by
  simp only [graphClipForm_apply]
  rw [weighted_graph_L_symm hn h p u v, real_inner_comm (weightedH2Value p v) (weightedH2Value p u),
    real_inner_comm (roundH2Gradient v) (roundH2Gradient u)]

theorem graphClipForm_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (u : RoundDomain n) : 0 ≤ graphClipForm p h s u u := by
  have := h.2.2.1.1
  have hh := weighted_graph_half hn h p u
  rw [graphClipForm_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact add_nonneg (add_nonneg (sq_nonneg _) ((div_nonneg (sq_nonneg _) (by norm_num)).trans hh))
    (mul_nonneg hs (sq_nonneg _))

theorem graphClipNorm_add (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (u v : RoundDomain n) :
    graphClipNorm p h s (u+v) ≤ graphClipNorm p h s u + graphClipNorm p h s v := by
  let B : RoundDomain n →ₗ[ℝ] RoundDomain n →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (graphClipForm p h s).toLinearMap
  exact quadraticSeminorm_add B (graphClipForm_symm hn p h s) (graphClipForm_nonneg hn p h hs) u v

noncomputable def graphClipSeminorm (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) : Seminorm ℝ (RoundDomain n) :=
  quadraticSeminorm ((ContinuousLinearMap.coeLM ℝ).comp (graphClipForm p h s).toLinearMap)
    (graphClipForm_symm hn p h s) (graphClipForm_nonneg hn p h hs)

theorem graphClipSeminorm_apply (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (z : RoundDomain n) :
    graphClipSeminorm hn p h hs z = graphClipNorm p h s z := rfl

theorem graphClipNorm_smul (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s c : ℝ) (u : RoundDomain n) :
    graphClipNorm p h s (c • u) = |c| * graphClipNorm p h s u := by
  unfold graphClipNorm
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem graphClipNorm_continuous (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) :
    Continuous (graphClipNorm p h s) :=
  ((graphClipForm p h s).continuous.clm_apply continuous_id).sqrt

theorem graphClipNorm_smooth (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    graphClipNorm p h s (smoothRoundH2 (round n) (round_support n) f hf) =
      smoothFormNorm n ρ A s f := by
  have := h.2.2.1.1
  let u := smoothRoundH2 (round n) (round_support n) f hf
  have hm := lp_norm_sq_eq_of_ae _ f (weightedH2Value_smooth_ae p hf)
  have he := (weighted_graph_pairs_smooth hn p h hf hf).1
  have hg : roundH2Gradient u =ᵐ[round n] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  have hg' := lp_norm_sq_eq_of_ae _ _ hg
  change Real.sqrt (graphClipForm p h s u u) = _
  rw [graphClipForm_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hm,he,hg']
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem graphClipNorm_resolvent_of_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (u : RoundDomain n) :
    graphClipNorm p h c ((weightedGraphShift hn p h.1.continuous hs).symm (weightedH2Value p u)) ≤
      graphClipNorm p h c u := by
  have := h.2.2.1.1
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let R := weightedGraphShift hn p h.1.continuous hs
  let v := R.symm (V u)
  let w := u-v
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have hv : V v + X v = V u := (weightedGraphShift_apply hn p h.1.continuous hs v).symm.trans
    (R.apply_symm_apply (V u))
  have hw : V w = X v := by
    change V (u-v) = _
    rw [map_sub,← hv,add_sub_cancel_left]
  have hp : 0 ≤ ⟪G v,G w⟫ := by
    have he : ⟪V w,X v⟫ = s * ⟪G w,G v⟫ := weighted_graph_green hn h p s w v
    rw [hw,real_inner_self_eq_norm_sq,real_inner_comm (G v) (G w)] at he
    exact nonneg_of_mul_nonneg_right (he ▸ sq_nonneg ‖X v‖) hs
  have hNorm : ‖G v‖^2 ≤ ‖G u‖^2 := by
    have he : u = v+w := by dsimp only [w]; abel
    rw [he,map_add,norm_add_sq_real]
    nlinarith only [hp,sq_nonneg ‖G w‖]
  have hC := weighted_graph_three_contractions hn h p hs u
  change graphClipNorm p h c v ≤ graphClipNorm p h c u
  apply Real.sqrt_le_sqrt
  simp only [graphClipForm_apply,real_inner_self_eq_norm_sq]
  exact add_le_add (add_le_add hC.1.1 hC.2.1.1) (mul_le_mul_of_nonneg_left hNorm hc)

theorem graphClipNorm_resolvent (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    graphClipNorm p h s ((weightedGraphShift hn p h.1.continuous hs).symm (weightedH2Value p u)) ≤
      graphClipNorm p h s u :=
  graphClipNorm_resolvent_of_nonneg hn p h hs hs.le u

/-- The gradient component of the true resolvent gains a bound from mass
alone, even when its right hand side lies outside the Sobolev graph. -/
theorem weightedGraphShift_grad_le_mass (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (f : Lp ℝ 2 (weighted ρ)) :
    let u := (weightedGraphShift hn p h.1.continuous hs).symm f
    let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
    s * ‖G u‖^2 ≤ ‖f‖^2 := by
  dsimp only
  let R := weightedGraphShift hn p h.1.continuous hs
  let u := R.symm f
  let V := weightedH2Value p u
  let X := weightedH2X p h.1.continuous s u
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have hEq : f = V+X := (R.apply_symm_apply f).symm.trans (weightedGraphShift_apply hn p h.1.continuous hs u)
  have hGreen : ⟪V,X⟫_ℝ = s*‖G u‖^2 := by
    rw [weighted_graph_green hn h p s u u,real_inner_self_eq_norm_sq]
  change s*‖G u‖^2 ≤ ‖f‖^2
  rw [← hGreen,hEq,norm_add_sq_real]
  have hNon : 0 ≤ ⟪V,X⟫_ℝ := hGreen.symm ▸ mul_nonneg hs.le (sq_nonneg _)
  linarith only [hNon,sq_nonneg ‖V‖,sq_nonneg ‖X‖]

end YauGap.Selection
