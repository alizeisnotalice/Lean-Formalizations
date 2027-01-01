module
public import Gap.Endpoint.ActualWeakAntisymmetricSkew
public import Gap.Endpoint.WeakGraphCurrent

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ e : Amb n→ℝ} {A : Amb n→End n} {de : Amb n→Amb n}

/-- The true corrected charge current also tests against every
strongly approximable tangent vector and covariant derivative. -/
theorem weak_round_graph_current_graph (hn : 0<n) (h : SmoothPair ρ A)
    (s : ℝ) (y : RoundDomain n) (he : VolumeHOne e de)
    (heq : ∀ᵐ x ∂round n,s*roundH2D n y x=ρ x*e x)
    {V : Lp (Amb n) 2 (round n)} {D : Lp (TensorCoordinates n) 2 (round n)}
    (Y : ℕ→Amb n→Amb n) (hY : ∀ j,ContDiff ℝ ∞ (Y j))
    (hYT : ∀ j x,‖x‖=Real.sqrt n→⟪Y j x,x⟫_ℝ=0)
    (Vj : ℕ→Lp (Amb n) 2 (round n)) (Dj : ℕ→Lp (TensorCoordinates n) 2 (round n))
    (hV : ∀ j,Vj j =ᵐ[round n] Y j)
    (hD : ∀ j,Dj j =ᵐ[round n] fun x=>Geometry.tensorCoordinates (covD (Y j) x))
    (hVL : Tendsto Vj atTop (𝓝 V)) (hDL : Tendsto Dj atTop (𝓝 D)) :
    let R := roundContinuousFiber (fun x=>ρ x • A x) (h.1.continuous.smul h.2.1.continuous)
      (he.2.1.toLp de)
    ⟪R,V⟫_ℝ=⟪roundGraphCorrectedTensor A h.2.1.continuous s y,D⟫_ℝ+
      s*⟪roundH2Gradient y,V⟫_ℝ := by
  let μ:=round n
  let hC:=h.1.continuous.smul h.2.1.continuous
  let R:=roundContinuousFiber (fun x=>ρ x • A x) hC (he.2.1.toLp de)
  let Z:=roundGraphCorrectedTensor A h.2.1.continuous s y
  let G:=roundH2Gradient y
  have hR : R=ᵐ[μ] fun x=>ρ x • A x (de x) := by
    filter_upwards [roundContinuousFiber_ae _ hC (he.2.1.toLp de),he.2.1.coeFn_toLp] with x hx hy
    rw [show R x=(ρ x • A x) ((he.2.1.toLp de) x) from hx,show (he.2.1.toLp de) x=de x from hy]
    rfl
  have hEq (j : ℕ) : ⟪R,Vj j⟫_ℝ=⟪Z,Dj j⟫_ℝ+s*⟪G,Vj j⟫_ℝ := by
    have hL : ⟪R,Vj j⟫_ℝ=∫ x,⟪ρ x • A x (de x),Y j x⟫_ℝ∂μ := by
      rw [L2.inner_def];apply integral_congr_ae
      filter_upwards [hR,hV j] with x hx hy
      rw [hx,hy]
    have hQ : ⟪Z,Dj j⟫_ℝ=∫ x,⟪Z x,Geometry.tensorCoordinates (covD (Y j) x)⟫_ℝ∂μ := by
      rw [L2.inner_def];apply integral_congr_ae
      filter_upwards [hD j] with x hx
      rw [hx]
    have hP : ⟪G,Vj j⟫_ℝ=∫ x,⟪G x,Y j x⟫_ℝ∂μ := by
      rw [L2.inner_def];apply integral_congr_ae
      filter_upwards [hV j] with x hx
      rw [hx]
    rw [hL,hQ,hP]
    exact weak_round_graph_current hn h s y he heq (hY j) (hYT j)
  exact tendsto_nhds_unique ((tendsto_const_nhds (x:=R)).inner (𝕜:=ℝ) hVL)
    ((((tendsto_const_nhds (x:=Z)).inner (𝕜:=ℝ) hDL).add
      (((tendsto_const_nhds (x:=G)).inner (𝕜:=ℝ) hVL).const_mul s)).congr fun j=>(hEq j).symm)

end YauGap.Recovery
