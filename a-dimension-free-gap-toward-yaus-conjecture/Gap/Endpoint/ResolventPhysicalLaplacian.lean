module

public import Gap.Endpoint.BoundedWeakHeatSquare
public import Gap.Endpoint.WeakMarkerLaplacian
public import Gap.Endpoint.ActualCoefficientPointwise

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual positive resolvent graph has its bounded value and its
pointwise physical volume Laplacian controlled by the same input.
Its Laplacian discards no parts of the true shifted equation. -/
theorem actual_resolvent_bounded_laplacian (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s δ M : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (G : Lp ℝ 2 (weighted ρ))
    (hG : ∀ᵐ x ∂weighted ρ, G x ∈ Icc 0 M) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm G
    let a := roundH2Value F
    let L x := -roundH2D n F x
    BoundedWeakRound a (roundH2Gradient F) L M ∧
      ∀ᵐ x ∂round n, a x ∈ Icc 0 M ∧ |L x| ≤ (M/δ)*ρ x/s := by
  let τ := weighted ρ
  let μ := round n
  let d := mul_pos hδ hs
  let F := (weightedGraphShift hn p h.1.continuous d).symm G
  let V := weightedH2Value p F
  let U := roundH2Value F
  let X := weightedH2X p h.1.continuous (δ*s) F
  let L y := -roundH2D n F y
  let T := obstacleValueResolvent hn p h hs hδ
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hRep : V =ᵐ[μ] U := hAC.ae_le (p.volumeToWeighted_ae U)
  have h₀ : ∀ᵐ y ∂τ, Lp.const 2 τ 0 y ≤ G y := by
    filter_upwards [Lp.coeFn_const 2 τ (0:ℝ),hG] with y hy hGy
    rw [hy]
    exact hGy.1
  have h₁ : ∀ᵐ y ∂τ, G y ≤ Lp.const 2 τ M y := by
    filter_upwards [Lp.coeFn_const 2 τ M,hG] with y hy hGy
    rw [hy]
    exact hGy.2
  have hPV : T G = V := obstacleValueResolvent_eq_physical hn p h hs hδ G
  have hPm := obstacleValueResolvent_mono hn p h hs hδ h₀
  have hPM := obstacleValueResolvent_mono hn p h hs hδ h₁
  rw [obstacleValueResolvent_const hn p h hs hδ,hPV] at hPm hPM
  have hB : ∀ᵐ y ∂τ, V y ∈ Icc 0 M := by
    filter_upwards [hPm,hPM,Lp.coeFn_const 2 τ (0:ℝ),Lp.coeFn_const 2 τ M] with y hl hh hz hm
    change Lp.const 2 τ 0 y ≤ V y at hl
    change V y ≤ Lp.const 2 τ M y at hh
    rw [hz] at hl
    rw [hm] at hh
    exact ⟨hl,hh⟩
  have hUB : ∀ᵐ y ∂μ, U y ∈ Icc 0 M := by
    have hBV : ∀ᵐ y ∂μ, V y ∈ Icc 0 M := hAC.ae_le hB
    filter_upwards [hBV,hRep] with y hy hRepY
    exact hRepY ▸ hy
  have hShift : V+X = G :=
    (weightedGraphShift_apply hn p h.1.continuous d F).symm.trans
      ((weightedGraphShift hn p h.1.continuous d).apply_symm_apply G)
  have hPot : ∀ᵐ y ∂μ, V y+X y = G y := hAC.ae_le
    (show ∀ᵐ y ∂τ, V y+X y = G y from (Lp.coeFn_add V X).symm.trans (hShift ▸ EventuallyEq.rfl))
  have hGμ : ∀ᵐ y ∂μ, G y ∈ Icc 0 M := hAC.ae_le hG
  refine ⟨BoundedWeakRound.graph (hn := hn) F (hUB.mono fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2),?_⟩
  filter_upwards [hUB,hGμ,hRep,hPot,weightedH2X_volume_charge p h (δ*s) F,round_support n]
    with y hy hGy hV hP hX hyR
  refine ⟨hy,?_⟩
  have hρ := (h.2.2.2 y hyR).1
  have hVal : X y = G y-U y := by rw [hV] at hP; linarith only [hP]
  rw [hVal] at hX
  have hL : L y = (ρ y*(U y-G y))/(δ*s) := by
    rw [eq_div_iff (mul_pos hδ hs).ne']
    unfold L
    nlinarith only [hX]
  change |L y| ≤ _
  rw [hL,abs_div,abs_mul,abs_of_pos hρ,abs_of_pos (mul_pos hδ hs)]
  have hMass := abs_le.mpr (show -M ≤ U y-G y ∧ U y-G y ≤ M from
    ⟨by linarith only [hy.1,hGy.2],by linarith only [hy.2,hGy.1]⟩)
  calc
    _ ≤ ρ y*M/(δ*s) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hρ.le)
      (mul_pos hδ hs).le
    _ = (M/δ)*ρ y/s := by ring

end YauGap.Endpoint
