module
public import R532.ActualBSGEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {G:Type*}[AddCommGroup G]

/-- Balanced energy Balog-Szemerédi-Gowers, exact arbitrary
abelian group version with explicit polynomial constants.
The N upper bound is shared but |A| and |B| need not equal N. -/
theorem bsgEnergy_actual (A B:Finset G)(hA':A.Nonempty)(hB':B.Nonempty)
    {N d:ℝ}(hN:0<N)(hd:0<d)(hd1:d ≤ 1)(hA:(A.card:ℝ) ≤ N)(hB:(B.card:ℝ) ≤ N)
    (hEnergy:d*N^3 ≤ bsgAddEnergy A B):
    ∃A' B':Finset G,A' ⊆ A∧B' ⊆ B∧d^2*(A.card:ℝ)/16 ≤ (A'.card:ℝ)∧
      d^4*(B.card:ℝ)/4096 ≤ (B'.card:ℝ)∧
      ((A'+B').card:ℝ)*(d^10*(A.card:ℝ)*(B.card:ℝ)/67108864) ≤ (2*N/d)^3:=by
  obtain ⟨E,hE,hC⟩:=bsgEnergy_heavy_graph A B hN hd hA hB hEnergy
  obtain ⟨A',B',hAs,hBs,hAl,hBl,hSum⟩:=bsgRestrictedSum_actual A B E hA' hB'
    (show 0<d/2 by positivity) (show d/2 ≤ 1 by linarith) hE
  refine ⟨A',B',hAs,hBs,?_,?_,?_⟩
  · nlinarith only [hAl]
  · nlinarith only [hBl]
  · have hEq:d^10*(A.card:ℝ)*(B.card:ℝ)/67108864=(d/2)^10*(A.card:ℝ)*(B.card:ℝ)/65536:=by ring
    rw [hEq]
    exact hSum.trans (pow_le_pow_left₀ (by positivity) hC 3)

end
end R532
