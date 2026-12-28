module
public import R529.StepDirection

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {n d:ℕ}

def coordinateUnit (i:Fin n):Space n:=WithLp.toLp 2 (Pi.single i 1:Coord n)

lemma coordinateUnit_norm (i:Fin n):‖coordinateUnit i‖=1:=by
  simp [coordinateUnit]

lemma coordinateUnit_expansion (v:Space n):v=∑i:Fin n,v i•coordinateUnit i:=by
  apply WithLp.ofLp_injective 2
  funext j
  simp [coordinateUnit,WithLp.ofLp_sum,WithLp.ofLp_smul,Pi.single_apply,mul_ite]

lemma directionalSpeed_coord_dom (A:RadialMatrix n d)(x:Space n)(v:Space n)(hv:‖v‖=1):
    directionalSpeed A x v≤∑i:Fin n,directionalSpeed A x (coordinateUnit i):=by
  unfold directionalSpeed
  conv_lhs => rhs;rw [coordinateUnit_expansion v]
  rw [map_sum]
  simp_rw [map_smul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_eq_abs]
  have h:=PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs,hv] at h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _)

lemma shiftAverage_coord_dom (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n)(hv:‖v‖=1):
    shiftAverage A s x v≤∑i:Fin n,shiftAverage A s x (coordinateUnit i):=by
  unfold shiftAverage
  rw [←integral_finsetSum _ (fun i _=>shiftAverage_integrable A hA hs x (coordinateUnit i))]
  exact integral_mono (shiftAverage_integrable A hA hs x v)
    (integrable_finsetSum _ (fun i _=>shiftAverage_integrable A hA hs x (coordinateUnit i)))
    (fun z=>directionalSpeed_coord_dom A _ v hv)

def StepDensity.supportSet (P:StepDensity n):Set (Coord n):={x | 0<P.value x}

def StepDensity.rawFactor (P:StepDensity n)(A:RadialMatrix n d)(x:Coord n)(v:Space n):ℝ:=
  (P.supportSet.indicator (fun x=>((n:ℝ)^2/P.side*‖v‖+shiftAverage A P.side x v)/((Real.pi+1)*d)) x)

def StepDensity.factor (P:StepDensity n)(A:RadialMatrix n d)(p:Coord n×Space n):ℝ≥0∞:=
  ENNReal.ofReal (P.rawFactor A p.1 p.2)

end
end R529
