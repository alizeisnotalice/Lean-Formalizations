module
public import R587.ActualRankTwoKestenMeasure
public import R587.ActualStrongColumnLimit
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace Topology
open Filter Set MeasureTheory

theorem gppwAdjacency_mem : gppwAdjacency∈groupVN FreeRankTwo:=by
  unfold gppwAdjacency
  apply sum_mem
  intro a ha
  exact leftRegular_mem_groupVN (letter a)

theorem groupVN_norm_closed : IsClosed (groupVN FreeRankTwo:Set GPPWOp):=by
  rw [groupVN_carrier]
  exact Set.isClosed_centralizer _

theorem rankTwo_CFC_mem (f:C(gppwSpectrumInterval,ℝ)):
    gppwCFC f∈groupVN FreeRankTwo:=by
  have hpoly:(polynomialFunctions gppwSpectrumInterval:Set C(gppwSpectrumInterval,ℝ))⊆
      gppwCFC ⁻¹' (groupVN FreeRankTwo:Set GPPWOp):=by
    rintro f ⟨q,hq,rfl⟩
    change gppwCFC (Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval q)∈groupVN FreeRankTwo
    rw [gppwCFC_polynomial]
    clear hq
    induction q using Polynomial.induction_on' with
    | add q r hq hr=>rw [map_add];exact add_mem hq hr
    | monomial m c=>
      rw [Polynomial.aeval_monomial,←Algebra.smul_def]
      change (c:ℂ)•gppwAdjacency^m∈(groupVN FreeRankTwo).toStarSubalgebra
      exact (groupVN FreeRankTwo).toStarSubalgebra.smul_mem (pow_mem gppwAdjacency_mem m) _
  have hcl: IsClosed (gppwCFC ⁻¹' (groupVN FreeRankTwo:Set GPPWOp)):=
    groupVN_norm_closed.preimage gppwCFC_cont
  apply closure_minimal hpoly hcl
  change f∈(polynomialFunctions gppwSpectrumInterval).topologicalClosure
  rw [polynomialFunctions.topologicalClosure]
  trivial

theorem rankTwo_CFC_selfadjoint (f:C(gppwSpectrumInterval,ℝ)):
    IsSelfAdjoint (gppwCFC f):=by
  unfold IsSelfAdjoint
  rw [←map_star]
  congr

/-- Continuous spectral transforms of the rank-two adjacency act
isometrically on the cyclic trace column in the actual spectral L²
metric. -/
theorem rankTwo_CFC_column_sq (f:C(gppwSpectrumInterval,ℝ)):
    ‖gppwCFC f deltaIdentity‖^2=∫ x,f x^2 ∂gppwKestenMeasure:=by
  have H:=congrArg Complex.re (groupVectorTrace_star_mul (gppwCFC f))
  rw [(rankTwo_CFC_selfadjoint f).star_eq,←map_mul] at H
  change (groupVectorTrace (gppwCFC (f*f))).re=‖gppwCFC f deltaIdentity‖^2 at H
  rw [gppw_trace_from_moments gppwKestenMeasure gppwKesten_moments] at H
  simpa [pow_two] using H.symm

theorem rankTwo_CFC_difference_sq (f g:C(gppwSpectrumInterval,ℝ)):
    ‖gppwCFC f deltaIdentity-gppwCFC g deltaIdentity‖^2=
      ∫ x,(f x-g x)^2 ∂gppwKestenMeasure:=by
  rw [←_root_.sub_apply,←map_sub,rankTwo_CFC_column_sq]
  rfl

end R587
