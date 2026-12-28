module
public import R564R566.ParameterOrbit
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {G I : Type*} [AddCommGroup G] [Fintype I]

/-- Exact lower-order product at integer h, in the fixed orbit-coordinate system.
The two coordinates record f_i and b_{i,s} respectively. -/
def orderCylinder (a : I→G) (last : G) (d h : ℤ) (y : OrbitConfig G (Bool×I)) : ℂ :=
  ∏ i, ((y ((d+h) • a i) (false,i) : ComplexDisk):ℂ) *
    ((y (h • a i + d • last) (true,i) : ComplexDisk):ℂ)

theorem orderCylinder_continuous (a : I→G) (last : G) (d h : ℤ) :
    Continuous (orderCylinder a last d h) := by
  unfold orderCylinder
  fun_prop

theorem disk_norm_le (z:ComplexDisk) : ‖(z:ℂ)‖≤1 :=
  by
    have h : (z:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := z.property
    exact (dist_zero_right (z:ℂ)) ▸ Metric.mem_closedBall.mp h

theorem orderCylinder_norm_le (a : I→G) (last : G) (d h : ℤ) (y:OrbitConfig G (Bool×I)) :
    ‖orderCylinder a last d h y‖≤1 := by
  unfold orderCylinder
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by rw [norm_mul]; exact mul_le_one₀ (disk_norm_le _) (norm_nonneg _) (disk_norm_le _))

def orderCylinderAverage (a:I→G) (last:G) (d:ℤ) (w:IntWeights) (y:OrbitConfig G (Bool×I)) : ℂ :=
  intAverage w (fun h=>orderCylinder a last d h y)

theorem orderCylinderAverage_continuous (a:I→G) (last:G) (d:ℤ) (w:IntWeights) :
    Continuous (orderCylinderAverage a last d w) := by
  unfold orderCylinderAverage intAverage Finsupp.sum
  exact continuous_finsetSum _ (fun h _=>continuous_const.smul (orderCylinder_continuous a last d h))

/-- Squared norm of the difference of two lower order averages: an actual bounded
continuous cylinder function suitable for weak convergence of probability laws. -/
def orderCylinderProbe (a:I→G) (last:G) (d:ℤ) (w v:IntWeights) :
    OrbitConfig G (Bool×I) →ᵇ ℝ :=
  ⟨⟨fun y=>‖orderCylinderAverage a last d w y - orderCylinderAverage a last d v y‖^2,
    ((orderCylinderAverage_continuous a last d w).sub (orderCylinderAverage_continuous a last d v)).norm.pow 2⟩,
    by
      refine ⟨(lawL1 w+lawL1 v)^2,?_⟩
      intro x y
      rw [Real.dist_eq,abs_sub_comm]
      have hx := intAverage_norm_le w (fun h=>orderCylinder a last d h x) 1 (fun h=>orderCylinder_norm_le a last d h x)
      have hvx := intAverage_norm_le v (fun h=>orderCylinder a last d h x) 1 (fun h=>orderCylinder_norm_le a last d h x)
      have hy := intAverage_norm_le w (fun h=>orderCylinder a last d h y) 1 (fun h=>orderCylinder_norm_le a last d h y)
      have hvy := intAverage_norm_le v (fun h=>orderCylinder a last d h y) 1 (fun h=>orderCylinder_norm_le a last d h y)
      simp only [mul_one] at hx hvx hy hvy
      have hx' : ‖orderCylinderAverage a last d w x - orderCylinderAverage a last d v x‖≤lawL1 w+lawL1 v :=
        (norm_sub_le _ _).trans (add_le_add hx hvx)
      have hy' : ‖orderCylinderAverage a last d w y - orderCylinderAverage a last d v y‖≤lawL1 w+lawL1 v :=
        (norm_sub_le _ _).trans (add_le_add hy hvy)
      have hb : 0≤lawL1 w+lawL1 v := add_nonneg (lawL1_nonneg _) (lawL1_nonneg _)
      change |‖orderCylinderAverage a last d w y-orderCylinderAverage a last d v y‖^2-
              ‖orderCylinderAverage a last d w x-orderCylinderAverage a last d v x‖^2| ≤ _
      have hxx := pow_le_pow_left₀ (norm_nonneg _) hx' 2
      have hyy := pow_le_pow_left₀ (norm_nonneg _) hy' 2
      exact abs_le.mpr ⟨by linarith [sq_nonneg ‖orderCylinderAverage a last d w y-orderCylinderAverage a last d v y‖],
        by linarith [sq_nonneg ‖orderCylinderAverage a last d w x-orderCylinderAverage a last d v x‖]⟩⟩

section Actual
variable {Ω:Type*} [MeasurableSpace Ω]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)

def diskConj (z:ComplexDisk) : ComplexDisk :=
  ⟨star (z:ℂ),by simpa [Metric.mem_closedBall,dist_zero_right] using disk_norm_le z⟩

theorem diskConj_measurable : Measurable diskConj := by
  apply Measurable.subtype_mk
  exact Complex.continuous_conj.measurable.comp measurable_subtype_coe

def orbitPair (a:I→G) (last:G) (s:ℤ) (j:Bool×I) (x:Ω) : ComplexDisk :=
  if j.1 then diskConj (f j.2 (T (s • (a j.2-last)) x)) else f j.2 x

theorem orbitPair_measurable (hT:∀ g,Measurable (T g)) (hf:∀ i,Measurable (f i))
    (a:I→G) (last:G) (s:ℤ) (j:Bool×I) :
    Measurable (orbitPair T f a last s j) := by
  unfold orbitPair
  split
  · exact diskConj_measurable.comp ((hf _).comp (hT _))
  · exact hf _

theorem orderCylinder_actual (hadd:∀ (h k:G) (x:Ω),T (h+k) x=T h (T k x))
    (a:I→G) (last:G) (d h s:ℤ) (x:Ω) :
    orderCylinder a last d h (orbitEncode T (orbitPair T f a last s) x) =
      ∏ i, (f i (T ((d+h) • a i) x):ℂ) *
          star (f i (T ((s+h) • a i + (d-s) • last) x):ℂ) := by
  unfold orderCylinder
  apply Finset.prod_congr rfl
  intro i hi
  simp only [orbitEncode,orbitPair,Bool.false_eq_true,if_false,if_true,diskConj]
  congr 3
  rw [←hadd]
  congr 1
  simp only [smul_sub,add_zsmul,sub_zsmul]
  abel

end Actual
end PTZ.R564R566

namespace PTZ.R564R566
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset

variable {G I Ω : Type*} [AddCommGroup G] [Countable G] [Fintype I] [MeasurableSpace Ω]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))

def sampledOrbitLaw (a:I→G) (last:G) (s:ℤ) : ProbabilityMeasure (OrbitConfig G (Bool×I)) :=
  ⟨μ.map (orbitEncode T (orbitPair T f a last s)),by
    constructor
    rw [Measure.map_apply (orbitEncode_measurable T _ (fun g=>(hT g).measurable)
      (orbitPair_measurable T f (fun g=>(hT g).measurable) hf a last s)) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩

include hT hf

/-- All lower order square tests converge against ONE fixed limit orbit probability,
chosen from the sampled upper laws before selecting lower parameters. -/
theorem actual_sampledOrbit_fixed_limit (hadd:∀ (h k:G) (x:Ω),T (h+k) x=T h (T k x))
    (a:I→G) (last:G) (w:ℕ→IntWeights) (hw:∀ n,IsFiniteProb (w n)) :
    ∃ ν:ProbabilityMeasure (OrbitConfig G (Bool×I)),∃ φ:ℕ→ℕ,StrictMono φ ∧
      (∀ g:G,MeasurePreserving (orbitShift (I:=Bool×I) g) (ν:Measure _) (ν:Measure _)) ∧
      (∀ (d:ℤ) (lower upper:IntWeights),
       Tendsto (fun n=>intAverage (w (φ n)) (fun s=>
          ∫ x,‖orderCylinderAverage a last d lower (orbitEncode T (orbitPair T f a last s) x) -
              orderCylinderAverage a last d upper (orbitEncode T (orbitPair T f a last s) x)‖^2 ∂μ))
        atTop (𝓝 (∫ y,‖orderCylinderAverage a last d lower y-orderCylinderAverage a last d upper y‖^2 ∂(ν:Measure _)))) := by
  let P := fun _ : ℕ => sampledOrbitLaw μ T f hT hf a last
  have hinv : ∀ (n:ℕ) (s:ℤ) (g:G),MeasurePreserving (orbitShift (I:=Bool×I) g) (P n s:Measure _) (P n s:Measure _) := by
    intro n s g
    exact orbitEncode_invariant T _ μ hT hadd
      (orbitPair_measurable T f (fun g=>(hT g).measurable) hf a last s) g
  obtain ⟨ν,φ,hφ,hlim,hν,htest⟩ :=
    finiteOrbitLaw_fixed_subseq (orbitShift (I:=Bool×I)) orbitShift_continuous w hw P hinv
  refine ⟨ν,φ,hφ,hν,?_⟩
  intro d lower upper
  have he := htest (orderCylinderProbe a last d lower upper)
  have hrewrite : ∀ s, (∫ y,orderCylinderProbe a last d lower upper y ∂(P 0 s:Measure _)) =
      ∫ x,‖orderCylinderAverage a last d lower (orbitEncode T (orbitPair T f a last s) x) -
              orderCylinderAverage a last d upper (orbitEncode T (orbitPair T f a last s) x)‖^2 ∂μ := by
    intro s
    let E := orbitEncode T (orbitPair T f a last s)
    change (∫ y,orderCylinderProbe a last d lower upper y ∂μ.map E) = _
    rw [integral_map (orbitEncode_measurable T _ (fun g=>(hT g).measurable)
      (orbitPair_measurable T f (fun g=>(hT g).measurable) hf a last s)).aemeasurable
      (orderCylinderProbe a last d lower upper).continuous.aestronglyMeasurable]
    rfl
  change Tendsto (fun n=>intAverage (w (φ n)) (fun s=>∫ y,orderCylinderProbe a last d lower upper y ∂(P 0 s:Measure _))) atTop _ at he
  simp_rw [hrewrite] at he
  exact he

end PTZ.R564R566
