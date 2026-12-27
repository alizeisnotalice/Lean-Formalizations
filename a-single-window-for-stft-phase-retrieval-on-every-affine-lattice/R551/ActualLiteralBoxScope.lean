module
public import R551.ActualTripleCounterexample
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

theorem RationalBox.double_norm_center {d : ℕ} (J : RationalBox d) {A : BoxOp d}
    (hA : A∈J.carrier) : 2*‖A-J.centerOp‖≤J.delta := by
  classical
  rw [RationalBox.centerOp]
  have hA' : A=(boxCoord d).symm (boxCoord d A) := ((boxCoord d).symm_apply_apply A).symm
  conv_lhs => rw [hA']
  rw [←map_sub]
  have hsum : 0≤∑ i,(J.width i:ℝ) := Finset.sum_nonneg fun i _=>by exact_mod_cast (J.positive i).le
  have hnorm : ‖boxCoord d A-(fun i=>(J.center i:ℝ))‖≤∑ i,(J.width i:ℝ) := by
    apply (pi_norm_le_iff_of_nonneg hsum).mpr
    intro i
    exact (hA i).trans (Finset.single_le_sum (f:=fun j=>(J.width j:ℝ))
      (fun j _=>by exact_mod_cast (J.positive j).le) (Finset.mem_univ i))
  have hb := (boxCoord d).symm.toContinuousLinearMap.le_opNorm
    (boxCoord d A-fun i=>(J.center i:ℝ))
  have hc := mul_le_mul_of_nonneg_left hnorm
    (ContinuousLinearMap.opNorm_nonneg (boxCoord d).symm.toContinuousLinearMap)
  have hh : ‖(boxCoord d).symm (boxCoord d A-fun i=>(J.center i:ℝ))‖ ≤
      ‖(boxCoord d).symm.toContinuousLinearMap‖ * ∑ i,(J.width i:ℝ) := hb.trans hc
  unfold RationalBox.delta
  linarith

/-- The chosen conservative box radius bounds the ordinary Euclidean operator
distance, not just the product/max norm used for convenient topology. -/
theorem RationalBox.euclidean_delta {d : ℕ} (J : RationalBox d) {A : BoxOp d}
    (hA : A∈J.carrier) (v : AffineCoords d) :
    Real.sqrt (‖((A-J.centerOp) v).1‖^2+‖((A-J.centerOp) v).2‖^2) ≤
      J.delta*‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (2*d)))‖ := by
  let z := (A-J.centerOp) v
  have h1 : ‖z.1‖≤‖z‖ := le_max_left _ _
  have h2 : ‖z.2‖≤‖z‖ := le_max_right _ _
  have hr : Real.sqrt (‖z.1‖^2+‖z.2‖^2)≤2*‖z‖ := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have h1s := pow_le_pow_left₀ (norm_nonneg z.1) h1 2
      have h2s := pow_le_pow_left₀ (norm_nonneg z.2) h2 2
      nlinarith [sq_nonneg ‖z‖]
  have hv : ‖v‖≤‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (2*d)))‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i=>PiLp.norm_apply_le (WithLp.toLp 2 v) i
  have hz := (A-J.centerOp).le_opNorm v
  calc
    _ ≤ 2*‖z‖ := hr
    _ ≤ 2*(‖A-J.centerOp‖*‖v‖) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ ≤ _ := by
      have h := mul_le_mul (J.double_norm_center hA) hv (norm_nonneg _) J.delta_nonneg
      linarith

theorem nested_box_parameter_unique {d : ℕ} (J : ℕ→RationalBox d)
    (hdiam : ∀ n,∀ A∈(J n).carrier,∀ B∈(J n).carrier, dist A B≤(2:ℝ)⁻¹^(n+1))
    {A B : BoxOp d} (hA : ∀ n,A∈(J n).carrier) (hB : ∀ n,B∈(J n).carrier) :
    A=B := by
  apply dist_eq_zero.mp
  have ht : Tendsto (fun n:ℕ=>(2:ℝ)⁻¹^(n+1)) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n=>hdiam n A (hA n) B (hB n))) dist_nonneg

theorem literal_box_fixed_countable_family {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R) :
    ∃ u : ℕ→SchwartzMap (Space d) ℂ,
      DenseRange (fun j=>(u j).toLp 2 volume) ∧
      ((∃ A : BoxOp d, A.IsInvertible ∧ supportedRetrieval K w (fun j=>A (integerCoordinates (2*d) (k j)))) ↔
       ∃ J : ℕ→RationalBox d, (∀ n, retainedBox K w e k u R (n+1) (J n)) ∧
        ∀ n,(J (n+1)).carrier⊆(J n).carrier) := by
  obtain ⟨u,hu⟩ := box_schwartz_dense_sequence d
  exact ⟨u,hu,literal_nested_boxes K w e k u hu hR hK⟩

end R551
