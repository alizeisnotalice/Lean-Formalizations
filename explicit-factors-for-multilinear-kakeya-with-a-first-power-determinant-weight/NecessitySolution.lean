module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import R529.NecessityGeometry

@[expose] public section
namespace PalomarR529Necessity
open MeasureTheory Set Matrix Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace Classical
noncomputable section

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitDirection (n : ℕ) := {v:Space n // ‖v‖=1}
abbrev DirectionBundle (n : ℕ) := {p : UnitDirection n × Space n // inner ℝ p.1.val p.2=0}

def fiberSpace {m : ℕ} (v : UnitDirection (m+1)) : Submodule ℝ (Space (m+1)) := (ℝ ∙ v.val)ᗮ
def projection {n : ℕ} (v : UnitDirection n) (x : Space n) : Space n := x-inner ℝ v.val x • v.val
def bundleProjection {n : ℕ} (v : UnitDirection n) (x : Space n) : DirectionBundle n :=
  ⟨(v,projection v x),by rw [projection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,v.property];ring⟩
def matrix {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun j i => (v i).val.ofLp j
def δ {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : ℝ := |(matrix v).det|
def cube (n : ℕ) : Set (Coord n) := Set.Icc (fun _=>0) (fun _=>1)
def parallelotope {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : Set (Coord (m+1)) :=
  (matrix v).mulVec '' cube (m+1)
def projectedParallelotope {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    Set (Space (m+1)) :=
  (fun z : Coord m => projection (v j) (WithLp.toLp 2 ((matrix v).mulVec (j.insertNth 0 z)))) '' cube m
def cylinders {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : Set (Coord (m+1)) :=
  {x | ∀ j, projection (v j) (WithLp.toLp 2 x) ∈ projectedParallelotope v j}
def indicator {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) (x : DirectionBundle (m+1)) : ℝ≥0∞ :=
  if x.val.2 ∈ projectedParallelotope v j then 1 else 0
def mass {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) : ℝ≥0∞ :=
  ∫⁻ d, (∫⁻ y : fiberSpace d, indicator v j ⟨(d,y.val),Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩)
    ∂Measure.dirac (v j)
def weighted {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (α : ℝ) (x : Coord (m+1)) : ℝ≥0∞ :=
  ∫⁻ u, (ENNReal.ofReal (δ u))^α * ∏ j, indicator v j (bundleProjection (u j) (WithLp.toLp 2 x))
    ∂Measure.pi (fun j=>Measure.dirac (v j))
def ratio {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (α : ℝ) : ℝ :=
  (∫⁻ x, (weighted v α x)^((1:ℝ)/(m:ℝ))).toReal /
    (∏ j,mass v j^((1:ℝ)/(m:ℝ))).toReal

private theorem projected_bridge {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    projectedParallelotope v j = R529.necessityProjectedSet v j := by
  unfold projectedParallelotope R529.necessityProjectedSet
  congr 1
  funext z
  simp [projection,R529.necessityProjected,R529.necessityLinear,R529.tileDerivative, R529.coordInsert]
  rfl

private theorem mass_bridge {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    mass v j = R529.directionMass (Measure.dirac (v j)) (R529.necessityBundleIndicator v j) := by
  unfold mass R529.directionMass
  apply lintegral_congr
  intro d
  rw [R529.fiberLIntegral_intrinsic _ (R529.necessityBundleIndicator_measurable v j)]
  apply lintegral_congr
  intro y
  unfold indicator R529.necessityBundleIndicator
  rw [projected_bridge]

private theorem weighted_bridge {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (α : ℝ) (x : Coord (m+1)) :
    weighted v α x = (∫⁻ u,(R529.determinantDirection u)^α *
          ∏ j,R529.directionPullback (R529.necessityBundleIndicator v j) x (u j)
            ∂Measure.pi (fun i=>Measure.dirac (v i))) := by
  unfold weighted
  apply lintegral_congr
  intro u
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  unfold indicator R529.necessityBundleIndicator R529.directionPullback
  rw [projected_bridge]
  rfl

/-- All dimensions, actual projected intrinsic volumes, and exact cylinder intersection. -/
theorem projected_cylinders {m : ℕ} (hm : 1≤m) (v : Fin (m+1) → UnitDirection (m+1)) (h : 0<δ v) :
    (∀ j, volume {y : fiberSpace (v j) | y.val ∈ projectedParallelotope v j} = ENNReal.ofReal (δ v)) ∧
    cylinders v = parallelotope v ∧ volume (cylinders v) = ENNReal.ofReal (δ v) := by
  have h' : 0<R529.necessityDelta v := h
  have hc := R529.necessity_cylinder_intersection hm v h'
  have hp : parallelotope v = R529.necessityLinear v '' R529.closedUnitCube (m+1) := by
    change (matrix v).mulVec '' cube (m+1) = ⇑((1:ℝ) • matrix v).mulVecLin '' cube (m+1)
    rw [one_smul]
    rfl
  have hcy : cylinders v = R529.necessityCylinder v := by
    unfold cylinders R529.necessityCylinder
    simp_rw [projected_bridge]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro j; simp_rw [projected_bridge]; exact R529.necessity_projected_volume v j
  · rw [hcy,hp]; exact hc
  · rw [hcy]; exact R529.necessityCylinder_volume hm v h'

/-- The exact alpha-weighted ratio, using the actual direction and fiber measures. -/
theorem exact_atomic_ratio {m : ℕ} (hm : 1≤m) (v : Fin (m+1) → UnitDirection (m+1)) (h : 0<δ v) (α : ℝ) :
    (∀ j, Measurable (indicator v j)) ∧
    (∀ j, mass v j = ENNReal.ofReal (δ v)) ∧
    ratio v α = (δ v)^((α-1)/(m:ℝ)) := by
  have h' : 0<R529.necessityDelta v := h
  refine ⟨?_,?_,?_⟩
  · intro j
    have he : indicator v j = R529.necessityBundleIndicator v j := by
      funext x; unfold indicator R529.necessityBundleIndicator; rw [projected_bridge]
    rw [he]; exact R529.necessityBundleIndicator_measurable v j
  · intro j; rw [mass_bridge]; exact R529.necessity_direction_mass v j
  · unfold ratio
    simp_rw [weighted_bridge,R529.necessity_atomic_direction_integral v h',mass_bridge,R529.necessity_direction_mass]
    have H:=R529.necessity_exact_ratio hm v h' α
    rw [show δ v = R529.necessityDelta v from rfl]
    simp only [R529.necessity_projected_volume] at H
    exact H

/-- No finite constant is possible for any determinant exponent below one. -/
theorem first_power_necessary {m : ℕ} (hm : 1≤m) (α : ℝ) (ha : α<1) (K : ℝ) :
    ∃ v : Fin (m+1) → UnitDirection (m+1), 0<δ v ∧
      (∀ j, Measurable (indicator v j)) ∧ K < ratio v α := by
  obtain ⟨v,h,hmeas,hK⟩ := R529.actual_determinant_first_power_necessary hm α ha K
  refine ⟨v,h,?_,?_⟩
  · intro j
    have he : indicator v j = R529.necessityBundleIndicator v j := by
      funext x; unfold indicator R529.necessityBundleIndicator;rw [projected_bridge]
    rw [he];exact hmeas j
  · unfold ratio
    simp_rw [weighted_bridge,mass_bridge]
    exact hK

end
end PalomarR529Necessity
