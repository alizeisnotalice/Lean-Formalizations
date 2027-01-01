module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Joint measurability of a derivative with a Borel parameter -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace YauGap

theorem measurable_parameter_derivative
    {X Z E F : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {f : X → E → F} {p : Z → X} {x u : Z → E} (hf : Measurable (Function.uncurry f))
    (hp : Measurable p) (hx : Measurable x) (hu : Measurable u)
    (hd : ∀ z, DifferentiableAt ℝ (f (p z)) (x z)) :
    Measurable (fun z => fderiv ℝ (f (p z)) (x z) (u z)) := by
  let d (k : ℕ) : ℝ := 1/(k+1:ℝ)
  let Q (k : ℕ) (z : Z) := (d k)⁻¹ • (f (p z) (x z+d k • u z) - f (p z) (x z))
  have hm (k : ℕ) : Measurable (Q k) :=
    measurable_const.smul ((hf.comp (hp.prodMk (hx.add (measurable_const.smul hu)))).sub
      (hf.comp (hp.prodMk hx)))
  have ht : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by show (0:ℝ) < 1/(k+1:ℝ); positivity⟩
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro z
  have h := (hd z).hasFDerivAt.hasLineDerivAt (u z)
  unfold HasLineDerivAt at h
  simpa only [Q,Function.comp_def,zero_add,zero_smul,add_zero] using
    h.tendsto_slope_zero_right.comp ht

end YauGap
