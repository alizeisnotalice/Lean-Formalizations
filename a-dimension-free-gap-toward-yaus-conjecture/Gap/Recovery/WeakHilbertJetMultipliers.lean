module

public import Gap.Recovery.WeakHilbertJet
public import Gap.Angular.SobolevMultiplierLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Bounded coefficient maps carry strong convergence in the physical
L² space to strong convergence of the actual products. -/
theorem round_bounded_fiber_L2_limit
    (A : ℕ → Amb n → H →L[ℝ] G) (B : Amb n → H →L[ℝ] G)
    (hA : ∀ j,AEStronglyMeasurable (A j) (round n)) (hB : AEStronglyMeasurable B (round n))
    {M : ℝ} (hM : 0 ≤ M) (hAb : ∀ j,∀ᵐ x ∂round n,‖A j x‖ ≤ M)
    (hBb : ∀ᵐ x ∂round n,‖B x‖ ≤ M)
    (hPoint : ∀ᵐ x ∂round n,Tendsto (fun j => A j x) atTop (𝓝 (B x)))
    {U : ℕ → Amb n → H} {V : Amb n → H}
    (hU : ∀ j,MemLp (U j) 2 (round n)) (hV : MemLp V 2 (round n))
    (hLim : Tendsto (fun j => ∫ x,‖U j x-V x‖^2 ∂round n) atTop (𝓝 0)) :
    ∃ P : ℕ → Lp G 2 (round n), ∃ p : Lp G 2 (round n), Tendsto P atTop (𝓝 p) ∧
      (∀ j,P j =ᵐ[round n] fun x => A j x (U j x)) ∧
      p =ᵐ[round n] fun x => B x (V x) := by
  let UL := fun j => (hU j).toLp (U j)
  let VL := hV.toLp V
  let P := fun j => lpFiber (A j) (hA j) M (hAb j) (UL j)
  let p := lpFiber B hB M hBb VL
  refine ⟨P,p,?_,?_,?_⟩
  · exact tendsto_lpFiber A B hA hB hM hAb hBb hPoint UL VL
      (tendsto_toLp_of_norm_sq_difference hU hV hLim)
  · intro j
    exact (lpFiber_ae (A j) (hA j) M (hAb j) (UL j)).trans
      ((hU j).coeFn_toLp.mono fun x hx => congrArg (A j x) hx)
  · exact (lpFiber_ae B hB M hBb VL).trans
      (hV.coeFn_toLp.mono fun x hx => congrArg (B x) hx)

/-- A common smooth sequence with pointwise convergence of its value
and simultaneous strong convergence of all derivative columns. -/
theorem volumeFixedHilbertHOne_ae_smooth_jet
    {F : Amb n → H} {D : Amb n → Fin (n+2) → H} (h : VolumeFixedHilbertHOne F D) :
    ∃ U : ℕ → Amb n → H, (∀ j,ContDiff ℝ ∞ (U j)) ∧
      (∀ᵐ x ∂round n,Tendsto (fun j => U j x) atTop (𝓝 (F x))) ∧
      Tendsto (fun j => ∫ x,‖U j x-F x‖^2 ∂round n) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun j => ∫ x,‖fderiv ℝ (U j) x
        (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))-D x i‖^2 ∂round n) atTop (𝓝 0) := by
  obtain ⟨hF,_,U,hU,hMass,hGrad⟩ := h
  have hUL (j : ℕ) : MemLp (U j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hU j).continuous
  have hML := tendsto_toLp_of_norm_sq_difference hUL hF hMass
  have hMeasure : TendstoInMeasure (round n) U atTop F :=
    (tendstoInMeasure_of_tendsto_Lp hML).congr (fun j => (hUL j).coeFn_toLp) hF.coeFn_toLp
  obtain ⟨q,hq,hPoint⟩ := hMeasure.exists_seq_tendsto_ae
  exact ⟨U ∘ q,fun j => hU _,hPoint,hMass.comp hq.tendsto_atTop,
    fun i => (hGrad i).comp hq.tendsto_atTop⟩

end YauGap.Recovery
