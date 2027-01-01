module

public import Gap.Endpoint.ObstacleApproximation
public import Gap.Moving.ObstacleComparison
public import Gap.Selection.WeightedResolvent

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry Moving
open scoped ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem bijective_obstacleZ (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    Function.Bijective (obstacleZ p h s δ) := by
  rw [obstacleZ, weightedH2X_smul, ← one_smul ℝ (weightedH2Value p)]
  exact bijective_weighted_shift hn p h.1.continuous zero_lt_one (mul_pos hδ hs)

/-- The value of the actual weighted scalar resolvent on the round graph.
It is defined on the full density-weighted L² for each smooth pair. -/
def obstacleValueResolvent (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    Lp ℝ 2 (weighted ρ) →ₗ[ℝ] Lp ℝ 2 (weighted ρ) :=
  (weightedH2Value p).toLinearMap.comp
    (LinearEquiv.ofBijective (obstacleZ p h s δ).toLinearMap
      (bijective_obstacleZ hn p h hs hδ)).symm.toLinearMap

theorem obstacleValueResolvent_equation (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (u : RoundDomain n) :
    obstacleValueResolvent hn p h hs hδ (obstacleZ p h s δ u) = weightedH2Value p u := by
  let e := LinearEquiv.ofBijective (obstacleZ p h s δ).toLinearMap (bijective_obstacleZ hn p h hs hδ)
  change weightedH2Value p (e.symm (e u)) = _
  rw [e.symm_apply_apply]

theorem obstacleValueResolvent_mono (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {f g : Lp ℝ 2 (weighted ρ)}
    (hfg : ∀ᵐ x ∂weighted ρ, f x ≤ g x) :
    ∀ᵐ x ∂weighted ρ, obstacleValueResolvent hn p h hs hδ f x ≤
      obstacleValueResolvent hn p h hs hδ g x := by
  let Z := obstacleZ p h s δ
  let P := obstacleValueResolvent hn p h hs hδ
  obtain ⟨u, hu⟩ := (bijective_obstacleZ hn p h hs hδ).2 f
  obtain ⟨v, hv⟩ := (bijective_obstacleZ hn p h hs hδ).2 g
  change Z u = f at hu
  change Z v = g at hv
  have hz : ∀ᵐ x ∂weighted ρ, Z (u-v) x ≤ 0 := by
    rw [map_sub, hu, hv]
    filter_upwards [hfg, Lp.coeFn_sub f g] with x hx hsub
    rw [hsub]
    exact sub_nonpos.mpr hx
  have hle := obstacleZ_nonpos_implies_value_nonpos hn p h hs.le hδ.le hz
  have hPu : P f = weightedH2Value p u := hu ▸ obstacleValueResolvent_equation hn p h hs hδ u
  have hPv : P g = weightedH2Value p v := hv ▸ obstacleValueResolvent_equation hn p h hs hδ v
  rw [map_sub, ← hPu, ← hPv] at hle
  filter_upwards [hle, Lp.coeFn_sub (P f) (P g)] with x hx hsub
  rw [hsub] at hx
  exact sub_nonpos.mp hx

theorem obstacleValueResolvent_const (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (c : ℝ) :
    obstacleValueResolvent hn p h hs hδ (Lp.const 2 (weighted ρ) c) = Lp.const 2 (weighted ρ) c := by
  let F : Amb n → ℝ := fun _ => c
  let hF : ContDiff ℝ ∞ F := contDiff_const
  let u := smoothRoundH2 (round n) (round_support n) F hF
  have hV : weightedH2Value p u = Lp.const 2 (weighted ρ) c := by
    apply Lp.ext
    exact (weightedH2Value_smooth_ae p hF).trans (Lp.coeFn_const _ _ _).symm
  have hX : weightedH2X p h.1.continuous s u = 0 := by
    apply Lp.ext
    filter_upwards [weightedH2X_smooth_ae p h.1.continuous s hF,
      Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx hz
    change weightedH2X p h.1.continuous s u x = _ at hx
    rw [hx, hz]
    have hg : gradS F = fun _ => 0 := by
      funext y
      simp [gradS, F, gradient]
    simp [Xop, lapS, divS, covD, hg]
  have hz : obstacleZ p h s δ u = Lp.const 2 (weighted ρ) c := by
    change weightedH2Value p u + δ • weightedH2X p h.1.continuous s u = _
    rw [hV, hX, smul_zero, add_zero]
  calc
    _ = obstacleValueResolvent hn p h hs hδ (obstacleZ p h s δ u) :=
      congrArg (obstacleValueResolvent hn p h hs hδ) hz.symm
    _ = _ := (obstacleValueResolvent_equation hn p h hs hδ u).trans hV

/-- The factor two in (P:8) follows from the actual obstacle sign condition
and positivity of the resolvent at half the obstacle parameter. -/
theorem obstacleValueResolvent_residual_le_twice (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (e : RoundDomain n)
    (hZ : ∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε e x) :
    ∀ᵐ x ∂weighted ρ,
      obstacleValueResolvent hn p h hs (half_pos hε) (weightedH2Value p e) x ≤
        2 * weightedH2Value p e x := by
  let V := weightedH2Value p
  let Z := obstacleZ p h s (ε/2)
  let P := obstacleValueResolvent hn p h hs (half_pos hε)
  have heq : (2 : ℝ) • Z e - V e = obstacleZ p h s ε e := by
    let z := weightedH2X p h.1.continuous s e
    change (2 : ℝ) • (V e + (ε/2) • z) - V e = V e + ε • z
    rw [smul_add, smul_smul]
    rw [show (2 : ℝ) * (ε/2) = ε by ring]
    module
  have hle : ∀ᵐ x ∂weighted ρ, V e x ≤ ((2 : ℝ) • Z e) x := by
    filter_upwards [hZ, Lp.coeFn_sub ((2 : ℝ) • Z e) (V e)] with x hx hsub
    rw [← heq, hsub] at hx
    exact sub_nonneg.mp hx
  have hP := obstacleValueResolvent_mono hn p h hs (half_pos hε) hle
  change ∀ᵐ x ∂weighted ρ, P (V e) x ≤ P ((2 : ℝ) • Z e) x at hP
  rw [map_smul, obstacleValueResolvent_equation hn p h hs (half_pos hε) e] at hP
  filter_upwards [hP, Lp.coeFn_smul (2 : ℝ) (V e)] with x hx hco
  rw [hco] at hx
  exact hx

theorem obstacleValueResolvent_abs_le_const (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)]
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {v : Lp ℝ 2 (weighted ρ)} {B : ℝ}
    (hB : ∀ᵐ x ∂weighted ρ, |v x| ≤ B) :
    ∀ᵐ x ∂weighted ρ, |obstacleValueResolvent hn p h hs hδ v x| ≤ B := by
  let c := Lp.const 2 (weighted ρ) B
  let P := obstacleValueResolvent hn p h hs hδ
  have hc : c =ᵐ[weighted ρ] fun _ => B := Lp.coeFn_const 2 (weighted ρ) B
  have h₁ : ∀ᵐ x ∂weighted ρ, v x ≤ c x := by
    filter_upwards [hB, hc] with x hx hy
    exact (le_abs_self _).trans (hx.trans_eq hy.symm)
  have h₂ : ∀ᵐ x ∂weighted ρ, (-v) x ≤ c x := by
    filter_upwards [hB, hc, Lp.coeFn_neg v] with x hx hy hz
    rw [hz]
    exact (neg_le_abs _).trans (hx.trans_eq hy.symm)
  have hp := obstacleValueResolvent_mono hn p h hs hδ h₁
  have hneg := obstacleValueResolvent_mono hn p h hs hδ h₂
  change ∀ᵐ x ∂weighted ρ, P v x ≤ P c x at hp
  change ∀ᵐ x ∂weighted ρ, P (-v) x ≤ P c x at hneg
  rw [show P c = c from obstacleValueResolvent_const hn p h hs hδ B] at hp hneg
  rw [map_neg] at hneg
  filter_upwards [hp,hneg,hc,Lp.coeFn_neg (P v)] with x hpx hnx hcx hxx
  rw [hxx, Pi.neg_apply, hcx] at hnx
  exact abs_le.mpr ⟨by linarith only [hnx], hpx.trans_eq hcx⟩

theorem obstacleValueResolvent_perturbation (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)]
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (q : RoundDomain n) {B : ℝ}
    (hB : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s q x| ≤ B) :
    ∀ᵐ x ∂weighted ρ,
      |obstacleValueResolvent hn p h hs hδ (weightedH2Value p q) x - weightedH2Value p q x| ≤
        δ * B := by
  let P := obstacleValueResolvent hn p h hs hδ
  let Q := weightedH2Value p q
  let Xq := weightedH2X p h.1.continuous s q
  have hAct : P (Q + δ • Xq) = Q := obstacleValueResolvent_equation hn p h hs hδ q
  rw [map_add, map_smul] at hAct
  have hEq : P Q - Q = -(δ • P Xq) := by
    calc
      _ = P Q - (P Q + δ • P Xq) := congrArg (P Q - ·) hAct.symm
      _ = _ := by abel
  have hX := obstacleValueResolvent_abs_le_const hn p h hs hδ hB
  change ∀ᵐ x ∂weighted ρ, |P Xq x| ≤ B at hX
  filter_upwards [hX, Lp.coeFn_sub (P Q) Q, Lp.coeFn_neg (δ • P Xq),
    Lp.coeFn_smul δ (P Xq)] with x hx he hn hxδ
  rw [hEq, hn, Pi.neg_apply, hxδ] at he
  change -(δ * P Xq x) = P Q x - Q x at he
  change |P Q x - Q x| ≤ δ * B
  rw [← he, abs_neg, abs_mul, abs_of_nonneg hδ.le]
  exact mul_le_mul_of_nonneg_left hx hδ.le

/-- The exact resolvent and the obstacle-value resolvent act by the same
continuous linear map on the physical Hilbert space. -/
theorem obstacleValueResolvent_eq_physical {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (f : Lp ℝ 2 (weighted ρ)) :
    obstacleValueResolvent hn p h hs hδ f =
      Selection.weightedPhysicalResolvent hn p h.1.continuous (mul_pos hδ hs) f := by
  obtain ⟨u,hu⟩ := (bijective_obstacleZ hn p h hs hδ).2 f
  rw [← hu,obstacleValueResolvent_equation]
  have hShift : Moving.obstacleZ p h s δ u =
      Selection.weightedGraphShift hn p h.1.continuous (mul_pos hδ hs) u := by
    rw [Selection.weightedGraphShift_apply]
    change weightedH2Value p u+(δ • Moving.weightedH2X p h.1.continuous s) u = _
    rw [Moving.weightedH2X_smul]
  rw [hShift]
  unfold Selection.weightedPhysicalResolvent
  change weightedH2Value p u = weightedH2Value p
    ((Selection.weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm
      (Selection.weightedGraphShift hn p h.1.continuous (mul_pos hδ hs) u))
  rw [ContinuousLinearEquiv.symm_apply_apply]

end YauGap.Endpoint
