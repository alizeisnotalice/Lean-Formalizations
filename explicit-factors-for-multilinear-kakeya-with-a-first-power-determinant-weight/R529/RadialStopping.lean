module

public import R529.RadialIteration

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000

def radialBudget (n d:ℕ)(s R:ℝ):ℝ:=
  2*Real.log (monoCount n d:ℝ)+2*n*d*logScale s R+2*d*Real.log (1+R+s)

/-- A computed finite exact-integral stopping bound, with an explicit universal
gap c=1/2-log(3/2)>0. This is precisely the manuscript's O(D(log D+nd log(CL/s)
+d log L)) bound with the displayed constant and an additive integer 1. -/
def iterationBound (n d:ℕ)(s R:ℝ):ℕ:=Nat.ceil (radialBudget n d s R/radialGap n d)+1

theorem iterationBudget_bound (n d:ℕ)(s R:ℝ):
    radialBudget n d s R<(iterationBound n d s R:ℝ)*radialGap n d:=by
  apply (div_lt_iff₀ (radialGap_pos n d)).mp
  have H:=Nat.le_ceil (radialBudget n d s R/radialGap n d)
  unfold iterationBound
  push_cast
  linarith

theorem actual_radial_isotropy_stops {n d:ℕ}{ι:Type*}[Fintype ι]
    (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)(hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    letI:=cubeMixture_probability a w hs hw hw1
    ∃k ≤ iterationBound n d s R,radialTarget (radialSequence (n:=n) (d:=d) (cubeMixture a w s) k).1 (cubeMixture a w s):=by
  exact radial_iteration_actual a w hs hR hw hw1 ha hb _
    (iterationBudget_bound n d s R)

theorem actual_radial_isotropy_matrix {n d:ℕ}{ι:Type*}[Fintype ι]
    (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)(hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    ∃A:RadialMatrix n d,IsUnit A ∧ radialTarget A (cubeMixture a w s):=by
  letI:=cubeMixture_probability a w hs hw hw1
  obtain ⟨k,hk,hA⟩:=actual_radial_isotropy_stops (d:=d) a w hs hR hw hw1 ha hb
  exact ⟨_,(radialSequence (d:=d) (cubeMixture a w s) k).property,hA⟩

end
end R529
