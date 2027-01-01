module
public import R587.OriginalScopeVNBasics
public import R587.ActualToeplitzMeasurableInfinity
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
universe u v
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {X:Type v}[MeasurableSpace X]
-- Shared actual operator type.

/-- Strong measurability of each Hilbert column, not norm-measurability
of the operator-valued function. -/
def VectorMeasurable (F:X→VNOp H)(μ:Measure X):Prop:=
  ∀x:H,AEStronglyMeasurable (fun z=>F z x) μ

theorem vectorMeasurable_integrable (μ:Measure X)[IsFiniteMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C)(x:H):Integrable (fun z=>F z x) μ:=by
  apply Integrable.of_bound (hF x) (C*‖x‖)
  filter_upwards [hB] with z hz
  exact ((F z).le_opNorm x).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

def vectorIntegralLM (μ:Measure X)[IsFiniteMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C):H→ₗ[ℂ]H where
  toFun x:=∫z,F z x ∂μ
  map_add' x y:=by
    simp only [map_add]
    exact integral_add (vectorMeasurable_integrable μ F hF hB x)
      (vectorMeasurable_integrable μ F hF hB y)
  map_smul' c x:=by
    simp only [map_smul,RingHom.id_apply]
    exact integral_smul c (fun z=>F z x)

theorem vectorIntegral_bound (μ:Measure X)[IsProbabilityMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C)(x:H):
    ‖vectorIntegralLM μ F hF hB x‖≤C*‖x‖:=by
  change ‖∫ z,F z x ∂μ‖≤_
  have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z=>F z x)
    (C:=C*‖x‖) (by
      filter_upwards [hB] with z hz
      exact ((F z).le_opNorm x).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  simpa using H

/-- The integral is an actual bounded linear Hilbert-space operator,
formed vectorwise by Bochner integrals. No operator-norm Bochner
measurability is imposed. -/
def vectorIntegral (μ:Measure X)[IsProbabilityMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C):VNOp H:=
  (vectorIntegralLM μ F hF hB).mkContinuous C (vectorIntegral_bound μ F hF hB)

theorem vectorIntegral_apply (μ:Measure X)[IsProbabilityMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C)(x:H):
    vectorIntegral μ F hF hB x=∫z,F z x ∂μ:=rfl

theorem vectorIntegral_opnorm (μ:Measure X)[IsProbabilityMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}(hC:0≤C)
    (hB:∀ᵐ z ∂μ,‖F z‖≤C):
    ‖vectorIntegral μ F hF hB‖≤C:=
  LinearMap.mkContinuous_norm_le _ hC (vectorIntegral_bound μ F hF hB)

/-- The integrated operator lies in the same actual bicommutant.
This is the weak/SOT closedness bridge for operator-valued integration. -/
theorem vectorIntegral_mem (M:VonNeumannAlgebra H)(μ:Measure X)[IsProbabilityMeasure μ]
    (F:X→VNOp H)(hF:VectorMeasurable F μ){C:ℝ}
    (hB:∀ᵐ z ∂μ,‖F z‖≤C)(hM:∀ᵐ z ∂μ,F z∈M):
    vectorIntegral μ F hF hB∈M:=by
  change vectorIntegral μ F hF hB∈M.carrier
  rw [←M.centralizer_centralizer']
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  apply ContinuousLinearMap.ext
  intro x
  change T (vectorIntegral μ F hF hB x)=vectorIntegral μ F hF hB (T x)
  rw [vectorIntegral_apply,vectorIntegral_apply,←T.integral_comp_comm (vectorMeasurable_integrable μ F hF hB x)]
  apply integral_congr_ae
  filter_upwards [hM] with z hz
  have hcomm:=Set.mem_centralizer_iff.mp hT (F z) hz
  exact congrArg (fun B:VNOp H=>B x) hcomm.symm

/-- For the canonical tracial L² realization, the vector 1 is cyclic
for the commutant (right multiplication by actual algebra elements).
Column measurability there is precisely measurability in physical tracial L².
The lemma proves vectorwise measurability using actual commuting operators
and the dense orbit; no norm-measurability or separability of M. -/
theorem vectorMeasurable_of_cyclic_column (M:VonNeumannAlgebra H)(μ:Measure X)
    (ξ:H)(hcyc:DenseRange (fun T:{T:VNOp H//T∈Set.centralizer (M:Set (VNOp H))}=>T.val ξ))
    (F:X→VNOp H)(hM:∀ᵐ z ∂μ,F z∈M)
    (hF:AEStronglyMeasurable (fun z=>F z ξ) μ):VectorMeasurable F μ:=by
  intro x
  have hx:=hcyc x
  rw [mem_closure_iff_seq_limit] at hx
  obtain ⟨a,ha,hat⟩:=hx
  choose T hT using ha
  have hm:∀n:ℕ,AEStronglyMeasurable (fun z=>F z (a n)) μ:=by
    intro n
    have he:∀ᵐ z ∂μ,F z (a n)=(T n).val (F z ξ):=by
      filter_upwards [hM] with z hz
      rw [←hT n]
      have hcomm:=Set.mem_centralizer_iff.mp (T n).property (F z) hz
      exact congrArg (fun B:VNOp H=>B ξ) hcomm
    apply ((T n).val.continuous.comp_aestronglyMeasurable hF).congr
    filter_upwards [he] with z hz using hz.symm
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  exact Eventually.of_forall (fun z=>(F z).continuous.tendsto x |>.comp hat)

end R587
