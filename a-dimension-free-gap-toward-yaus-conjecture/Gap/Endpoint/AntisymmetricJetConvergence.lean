module

public import Gap.Endpoint.AntisymmetricWeakJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 700000 in
/-- Strong closure for all the L² coordinates entering the actual skew
identity. Bounded values need convergence almost everywhere, while
the weak Hessians converge strongly on the original round H² graph. -/
theorem antisymmetricRoundJet_tendsto {u v : RoundDomain n} {U V : ℕ → RoundDomain n}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hU : ∀ j, ∀ᵐ x ∂round n, |roundH2Value (U j) x| ≤ B)
    (hV : ∀ j, ∀ᵐ x ∂round n, |roundH2Value (V j) x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n))
    (hdU : ∀ j, MemLp (roundH2Gradient (U j)) 4 (round n))
    (hdV : ∀ j, MemLp (roundH2Gradient (V j)) 4 (round n))
    (hP : ∀ᵐ x ∂round n, Tendsto (fun j => roundH2Value (U j) x) atTop (𝓝 (roundH2Value u x)))
    (hQ : ∀ᵐ x ∂round n, Tendsto (fun j => roundH2Value (V j) x) atTop (𝓝 (roundH2Value v x)))
    (hULim : Tendsto U atTop (𝓝 u)) (hVLim : Tendsto V atTop (𝓝 v))
    (hdULim : Tendsto (fun j => (hdU j).toLp (roundH2Gradient (U j))) atTop (𝓝 (hdu.toLp
      (roundH2Gradient u))))
    (hdVLim : Tendsto (fun j => (hdV j).toLp (roundH2Gradient (V j))) atTop (𝓝 (hdv.toLp
      (roundH2Gradient v)))) :
    let J j := antisymmetricRoundJet (U j) (V j) (hU j) (hV j) (hdU j) (hdV j)
    let L := antisymmetricRoundJet u v hu hv hdu hdv
    Tendsto (fun j => (J j).value) atTop (𝓝 L.value) ∧
      Tendsto (fun j => (J j).hessian) atTop (𝓝 L.hessian) ∧
      Tendsto (fun j => (J j).divergence) atTop (𝓝 L.divergence) ∧
      Tendsto (fun j => (J j).wedge) atTop (𝓝 L.wedge) := by
  have hU' {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (D : RoundDomain n →L[ℝ] Lp E 2 (round n)) :
      Tendsto (fun j => boundedRoundProduct (roundH2Value (U j)) (Lp.aestronglyMeasurable _)
        (hU j) (D (V j))) atTop
        (𝓝 (boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (D v))) :=
    bounded_round_product_tendsto hB (fun _ => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) hU hu hP ((D.continuous.tendsto v).comp hVLim)
  have hV' {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (D : RoundDomain n →L[ℝ] Lp E 2 (round n)) :
      Tendsto (fun j => boundedRoundProduct (roundH2Value (V j)) (Lp.aestronglyMeasurable _)
        (hV j) (D (U j))) atTop
        (𝓝 (boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (D u))) :=
    bounded_round_product_tendsto hC (fun _ => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) hV hv hQ ((D.continuous.tendsto u).comp hULim)
  exact ⟨(hU' roundH2Gradient).sub (hV' roundH2Gradient),
    (hU' (roundHessCoordinateLp n)).sub (hV' (roundHessCoordinateLp n)),
    (hU' (roundH2D n)).sub (hV' (roundH2D n)),
    fourthProduct_tendsto wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
      (fun x y z => eq_sub_of_add_eq (by rw [← wedgeComponents_add_left,sub_add_cancel]))
      (fun x y z => eq_sub_of_add_eq (by rw [← wedgeComponents_add_right,sub_add_cancel])) hdULim hdVLim⟩

end YauGap.Endpoint
