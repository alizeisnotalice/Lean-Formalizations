module

public import Gap.Endpoint.AntisymmetricSkewHilbert
public import Gap.Endpoint.WeakStressProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ e : Amb n → ℝ} {A : Amb n → End n} {de : Amb n → Amb n}

set_option maxHeartbeats 700000 in
/-- Stationarity for the original weak scalar charge and a tangent
vector field in the strong round covariant graph. The approximation
requires only the vector value and first covariant derivative. -/
theorem weak_round_stress_vector_graph (hn : 0 < n) (pair : SmoothPair ρ A)
    (he : VolumeHOne e de) {q : Lp ℝ 2 (round n)}
    (hq : q =ᵐ[round n] fun x => ρ x*e x)
    {V : Lp (Amb n) 2 (round n)} {D : Lp (TensorCoordinates n) 2 (round n)}
    (Y : ℕ → Amb n → Amb n) (hY : ∀ j, ContDiff ℝ ∞ (Y j))
    (hYT : ∀ j x, ‖x‖ = Real.sqrt n → ⟪Y j x,x⟫_ℝ=0)
    (Vj : ℕ → Lp (Amb n) 2 (round n)) (Dj : ℕ → Lp (TensorCoordinates n) 2 (round n))
    (hV : ∀ j, Vj j =ᵐ[round n] Y j)
    (hD : ∀ j, Dj j =ᵐ[round n] fun x => Geometry.tensorCoordinates (covD (Y j) x))
    (hVL : Tendsto Vj atTop (𝓝 V)) (hDL : Tendsto Dj atTop (𝓝 D)) :
    let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous pair.2.1.continuous) q
    ⟪T,D⟫_ℝ = -(∫ x,⟪ρ x • A x (de x),V x⟫_ℝ ∂round n) := by
  let μ := round n
  let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous pair.2.1.continuous) q
  let hC := pair.1.continuous.smul pair.2.1.continuous
  let R := roundContinuousFiber (fun x => ρ x • A x) hC (he.2.1.toLp de)
  have hT : T =ᵐ[μ] fun x => (ρ x*e x) • Geometry.tensorCoordinates (A x) := by
    filter_upwards [roundContinuousFiber_ae _ (skewStressColumn_continuous pair.2.1.continuous) q,hq]
      with x hx hy
    rw [hx,hy]
    rfl
  have hR : R =ᵐ[μ] fun x => ρ x • A x (de x) := by
    filter_upwards [roundContinuousFiber_ae _ hC (he.2.1.toLp de),he.2.1.coeFn_toLp] with x hx hy
    change R x=_
    rw [show R x=(ρ x • A x) ((he.2.1.toLp de) x) from hx,
      show (he.2.1.toLp de) x=de x from hy]
    rfl
  have hPair (j : ℕ) : ⟪T,Dj j⟫_ℝ+⟪R,Vj j⟫_ℝ=0 := by
    rw [L2.inner_def (f := T), L2.inner_def (f := R)]
    have h₁ : (∫ x,⟪T x,Dj j x⟫_ℝ ∂μ) =
        ∫ x,e x*(ρ x*stressDivTest A (Y j) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hT,hD j,round_support n] with x hx hy hs
      rw [hx,hy,real_inner_smul_left,tensorPair_round_stressDiv (pair.2.2.2 x hs).2.1]
      ring
    have h₂ : (∫ x,⟪R x,Vj j x⟫_ℝ ∂μ) = ∫ x,⟪de x,ρ x • A x (Y j x)⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hR,hV j,round_support n] with x hx hy hz
      rw [hx,hy,real_inner_smul_left,real_inner_smul_right,(pair.2.2.2 x hz).2.1.2.1]
    rw [h₁,h₂]
    exact weak_round_stress_test hn pair he (hY j) (hYT j)
  have hLim := ((tendsto_const_nhds (x := T)).inner (𝕜 := ℝ) hDL).add
    ((tendsto_const_nhds (x := R)).inner (𝕜 := ℝ) hVL)
  have hEq := tendsto_nhds_unique hLim (tendsto_const_nhds.congr fun j => (hPair j).symm)
  have hPairV : ⟪R,V⟫_ℝ = ∫ x,⟪ρ x • A x (de x),V x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact hR.mono fun x hx => congrArg (fun z => ⟪z,V x⟫_ℝ) hx
  change ⟪T,D⟫_ℝ = _
  rw [← hPairV]
  exact eq_neg_of_add_eq_zero_left hEq

end YauGap.Endpoint
