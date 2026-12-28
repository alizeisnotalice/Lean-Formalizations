module
public import R552.ActualToothInverseBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualToothInverse_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    Tendsto (actualToothInverse n hn p) (𝓝[actualToothDomain n p] (toothBoundaryMap n p t)) (𝓝 (t:ℂ)) := by
  rw [tendsto_iff_seq_tendsto]
  intro y hy
  let w := toothBoundaryMap n p t
  obtain ⟨hyL,hyD⟩ := tendsto_nhdsWithin_iff.mp hy
  let x (i : ℕ) := if y i∈actualToothDomain n p then actualToothInverse n hn p (y i) else Complex.I
  have hx (i : ℕ) : x i∈upperHalfPlane := by
    unfold x
    split
    · rename_i H; exact (actualToothInverse_right hn p H).1
    · simp [upperHalfPlane]
  have hxe : x=ᶠ[atTop] (actualToothInverse n hn p) ∘ y := by
    filter_upwards [hyD] with i hi
    simp [x,hi]
  have hW : Tendsto (fun i => actualToothMap n p (x i)) atTop (𝓝 w) := by
    apply hyL.congr'
    filter_upwards [hyD] with i hi
    simp only [x,if_pos hi]
    exact (actualToothInverse_right hn p hi).2.symm
  by_contra! hbad
  have hbad' : ¬Tendsto x atTop (𝓝 (t:ℂ)) := fun h => hbad (h.congr' hxe)
  obtain ⟨V,hV,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hbad'
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  have hfar : ∃ᶠ i in atTop,x i∉Metric.ball (t:ℂ) ε := hfreq.mono (fun _ hi h => hi (hsub h))
  have hW' : ∀ᶠ i in atTop, ‖actualToothMap n p (x i)‖≤‖w‖+1 :=
    (hW.norm.eventually_lt_const (show ‖w‖<‖w‖+1 by linarith)).mono (fun i hi => hi.le)
  obtain ⟨K,hK⟩ := actualToothMap_bounded_preimages (n:=n) p (‖w‖+1)
  have hbound : ∀ᶠ i in atTop,x i∈Metric.closedBall 0 K :=
    hW'.mono fun i hi => mem_closedBall_zero_iff.mpr (hK (x i) (hx i) hi)
  have hC : IsCompact (Metric.closedBall (0:ℂ) K∩(Metric.ball (t:ℂ) ε)ᶜ) :=
    (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hC.tendsto_subseq' (hfar.and_eventually hbound |>.mono (fun i hi => ⟨hi.2,hi.1⟩))
  have hWφ : Tendsto (fun i => actualToothMap n p (x (φ i))) atTop (𝓝 w) :=
    hW.comp hφ.tendsto_atTop
  have hpos : 0≤z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim)
    (Eventually.of_forall (fun i => (show 0<(x (φ i)).im from hx _).le))
  rcases hpos.eq_or_lt with h|h
  · have H := actualToothMap_unique_boundary_limit hn p (x:=fun i=>x (φ i))
      (fun i => hx _) h.symm hlim hWφ ht rfl
    exact hz.2 (H ▸ Metric.mem_ball_self hε)
  · have he := tendsto_nhds_unique ((actualToothMap_derivative hn p h).continuousAt.tendsto.comp hlim) hWφ
    exact actualToothMap_boundary_not_image hn p ht ⟨z,h,he⟩
end R552
