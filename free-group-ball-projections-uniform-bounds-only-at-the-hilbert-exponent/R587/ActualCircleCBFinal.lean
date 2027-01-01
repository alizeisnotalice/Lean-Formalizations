module
public import R587.ActualAmpBallFinite
public import R587.ActualCircleCBScale
@[expose] public section
noncomputable section
namespace R587

/-- Literal rank-two amplified lower estimate of Proposition 6.1,
on the full actual bounded group von Neumann algebra and every finite
matrix amplification. The set defining the norm is nonempty by the
genuine uniform Fourier-coefficient projections, not a premise. -/
theorem actual_circle_CB_proposition6_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∀N:ℕ,1600000≤N→
      c*(N:ℝ)^((1/2-1/p)/3)≤ballAmplifiedNorm 2 N p:=by
  obtain ⟨c,hc,H⟩:=actual_circle_CB_all_N_lower hp hp4
  refine ⟨c,hc,?_⟩
  intro N hN
  unfold ballAmplifiedNorm
  exact le_csInf ⟨_,actual_ballAmplifiedBounds_nonempty 2 N (by linarith:1<p)⟩ (H N hN)

end R587
