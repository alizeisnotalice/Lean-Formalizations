module

public import Gap.Recovery.HilbertDisplacementEnergy
public import Gap.Recovery.WeakPositiveTraceFields

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Genuine spherical H¹ graph of a field with values in a fixed Hilbert
space. All derivative columns are measured in the same ambient basis
and applied after tangent projection. -/
def VolumeFixedHilbertHOne (F : Amb n → H) (D : Amb n → Fin (n+2) → H) : Prop :=
  MemLp F 2 (round n) ∧ (∀ i, MemLp (fun x => D x i) 2 (round n)) ∧
  ∃ U : ℕ → Amb n → H, (∀ j,ContDiff ℝ ∞ (U j)) ∧
    Tendsto (fun j => ∫ x,‖U j x-F x‖^2 ∂round n) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => ∫ x,‖fderiv ℝ (U j) x
      (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))-D x i‖^2 ∂round n) atTop (𝓝 0)

theorem volumeFixedHilbertHOne_approximation {F : Amb n → H} {D : Amb n → Fin (n+2) → H}
    (h : VolumeFixedHilbertHOne F D) :
    ∃ U : ℕ → Amb n → H, (∀ j,ContDiff ℝ ∞ (U j)) ∧
      Tendsto (fun j => ∫ x,‖U j x‖^2 ∂round n) atTop (𝓝 (∫ x,‖F x‖^2 ∂round n)) ∧
      Tendsto (fun j => ∫ x,fixedSpaceGradientEnergy (U j) x ∂round n) atTop
        (𝓝 (∫ x,∑ i,‖D x i‖^2 ∂round n)) ∧
      ∀ᵐ x ∂round n, Tendsto (fun j => U j x) atTop (𝓝 (F x)) := by
  obtain ⟨hF,hD,U,hU,hMass,hGrad⟩ := h
  let μ := round n
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let V := fun (i : Fin (n+2)) (j : ℕ) (x : Amb n) =>
    fderiv ℝ (U j) x (proj x (e i))
  have hUL (j : ℕ) : MemLp (U j) 2 μ :=
    memLp_roundSupport (round_support n) (hU j).continuous
  have hVL (i : Fin (n+2)) (j : ℕ) : MemLp (V i j) 2 μ :=
    memLp_roundSupport (round_support n) (((hU j).continuous_fderiv (by simp)).clm_apply
      (contDiff_proj.continuous.clm_apply continuous_const))
  have hML := tendsto_toLp_of_norm_sq_difference hUL hF hMass
  have hDL (i : Fin (n+2)) := tendsto_toLp_of_norm_sq_difference (hVL i) (hD i) (hGrad i)
  have hMeasure : TendstoInMeasure μ U atTop F :=
    (tendstoInMeasure_of_tendsto_Lp hML).congr (fun j => (hUL j).coeFn_toLp) hF.coeFn_toLp
  obtain ⟨q,hq,hPoint⟩ := hMeasure.exists_seq_tendsto_ae
  have hm : Tendsto (fun j => ∫ x,‖U j x‖^2 ∂μ) atTop (𝓝 (∫ x,‖F x‖^2 ∂μ)) := by
    simpa only [norm_sq_toLp] using hML.norm.pow 2
  have hg (i : Fin (n+2)) : Tendsto (fun j => ∫ x,‖V i j x‖^2 ∂μ) atTop
      (𝓝 (∫ x,‖D x i‖^2 ∂μ)) := by
    simpa only [norm_sq_toLp] using (hDL i).norm.pow 2
  have he := tendsto_finsetSum Finset.univ (fun i _ => hg i)
  have he' : Tendsto (fun j => ∫ x,fixedSpaceGradientEnergy (U j) x ∂μ) atTop
      (𝓝 (∫ x,∑ i,‖D x i‖^2 ∂μ)) := by
    have hEq (j : ℕ) : (∫ x,fixedSpaceGradientEnergy (U j) x ∂μ) =
        ∑ i,∫ x,‖V i j x‖^2 ∂μ := by
      unfold fixedSpaceGradientEnergy
      exact integral_finsetSum _ fun i _ => (hVL i j).integrable_norm_pow (p := 2) (by norm_num)
    rw [integral_finsetSum _ (fun i _ => (hD i).integrable_norm_pow (p := 2) (by norm_num))]
    exact he.congr fun j => (hEq j).symm
  exact ⟨U ∘ q,fun j => hU _,hm.comp hq.tendsto_atTop,he'.comp hq.tendsto_atTop,hPoint⟩

end YauGap.Recovery
