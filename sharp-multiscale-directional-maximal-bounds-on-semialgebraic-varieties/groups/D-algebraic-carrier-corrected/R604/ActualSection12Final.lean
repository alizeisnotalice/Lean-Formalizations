module
public import R604.HelperPlanePluckerBasisChange
public import R604.HelperPlaneSharpZariskiCarrier
public import R604.ActualRadialDiskAllRadii
public import R604.ActualPlaneTheorem12
@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped ENNReal
noncomputable section

/-- Every original admissible Grassmannian dimension has the genuine
projective Plücker Zariski closure of the actual fixed affine slope
family as a bounded-complexity carrier of precisely that dimension.
It contains the original sharp family and inherits all N≥1 lower
bounds, with constants fixed before N. -/
theorem actual_section12_algebraic_sharp_carrier (a c k:ℕ)(h:k≤(a+1)*c):
    ∃D:ℕ,∃C:ℝ≥0∞,0<C∧C≠⊤∧
      PlaneCarrier (a+1) k D (actualPlaneSharpZariskiCarrier a c k h)∧
      actualPlaneSharpCarrier a c k h⊆actualPlaneSharpZariskiCarrier a c k h∧
      ∀N:ℕ,1≤N→C*ENNReal.ofReal (directionalPhi (min k c) N)≤
        worstSubsetNorm (actualPlaneSharpZariskiCarrier a c k h) N (planeMaximal (a+1)) 2:=by
  obtain ⟨D,hD⟩:=actualPlaneSharpZariskiCarrier_spec a c k h
  obtain ⟨C,hC,hCf,hL⟩:=actualPlaneSharpZariskiCarrier_lower a c k h
  exact ⟨D,C,hC,hCf,hD,actualPlaneSlopeZariskiCarrier_contains _ _,hL⟩

end
end R604
