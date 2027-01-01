module
public import R529.FiberVolume
public import R529.AffineTile
public import R529.KakeyaDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix Filter
open scoped Topology BigOperators ENNReal InnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The closed coordinate cube appearing in the unnumbered endpoint necessity test. -/
lemma closedCube_measure_one (n : ℕ) : volume (closedUnitCube n) = 1 := by
  rw [show closedUnitCube n = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1) by
    ext x; simp [closedUnitCube, Pi.le_def]]
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The actual full parallelotope coordinate map, not a sampled or discrete substitute. -/
def necessityLinear {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) :
    Coord (m+1) →L[ℝ] Coord (m+1) :=
  tileDerivative (fun i => (v i).val.ofLp) 1

def necessityDelta {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : ℝ :=
  |(columns (fun i => (v i).val.ofLp)).det|

lemma necessityLinear_det {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) :
    |(necessityLinear v).det| = necessityDelta v := by
  simp [necessityLinear, necessityDelta, tileDerivative_det]

lemma necessityLinear_single {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) : necessityLinear v (Pi.single j 1) = (v j).val.ofLp := by
  simp [necessityLinear, tileDerivative_single]

lemma necessityLinear_injective {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (h : 0 < necessityDelta v) : Function.Injective (necessityLinear v) := by
  apply Matrix.mulVec_injective_of_det_ne_zero
    (M:=1 • columns (fun i => (v i).val.ofLp))
  have hn : (columns (fun i => (v i).val.ofLp)).det ≠ 0 := abs_pos.mp h
  simpa using hn

lemma necessityLinear_surjective {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (h : 0 < necessityDelta v) : Function.Surjective (necessityLinear v) := by
  change Function.Surjective (Matrix.mulVec (1 • columns (fun i => (v i).val.ofLp)))
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hn : (columns (fun i => (v i).val.ofLp)).det ≠ 0 := abs_pos.mp h
  simpa using hn

lemma necessity_parallelotope_volume {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) :
    volume (necessityLinear v '' closedUnitCube (m+1)) = ENNReal.ofReal (necessityDelta v) := by
  change volume (((necessityLinear v).toLinearMap) '' closedUnitCube (m+1)) = _
  rw [Measure.addHaar_image_linearMap, closedCube_measure_one, mul_one]
  congr 1
  exact necessityLinear_det v

/-- The projected image of the other columns, in the actual perpendicular plane. -/
def necessityProjected {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) (z : Coord m) : Space (m+1) :=
  perpendicularProjection (v j) (WithLp.toLp 2 (necessityLinear v (coordInsert j 0 z)))

def necessityProjectedSet {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) : Set (Space (m+1)) :=
  necessityProjected v j '' closedUnitCube m

lemma necessityLinear_insert {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) (t : ℝ) (z : Coord m) :
    necessityLinear v (coordInsert j t z) =
      necessityLinear v (coordInsert j 0 z) + t • (v j).val.ofLp := by
  rw [coordInsert_line, map_add, map_smul]
  rw [show WithLp.ofLp (coordinateUnit j) = (Pi.single j 1 : Coord (m+1)) from rfl, necessityLinear_single]

lemma necessity_project_insert {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) (t : ℝ) (z : Coord m) :
    perpendicularProjection (v j) (WithLp.toLp 2 (necessityLinear v (coordInsert j t z))) =
      necessityProjected v j z := by
  rw [necessityLinear_insert, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp]
  unfold necessityProjected perpendicularProjection
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, (v j).property]
  simp only [one_pow, mul_one, add_smul]
  abel

lemma necessity_insert_tail {m : ℕ} (j : Fin (m+1)) (t : Coord (m+1)) :
    coordInsert j (t j) (fun k => t (j.succAbove k)) = t := by
  funext i
  rcases j.eq_self_or_eq_succAbove i with hi | ⟨k,hk⟩
  · subst i; simp [coordInsert_same]
  · subst i; simp [coordInsert_other]

/-- Projection equality is exactly equality of deleted coordinates. -/
lemma necessity_project_equal_iff {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (hd : 0 < necessityDelta v) (j : Fin (m+1)) (t : Coord (m+1)) (z : Coord m) :
    perpendicularProjection (v j) (WithLp.toLp 2 (necessityLinear v t)) =
      necessityProjected v j z ↔ (fun k => t (j.succAbove k)) = z := by
  constructor
  · intro he
    let x : Space (m+1) := WithLp.toLp 2 (necessityLinear v t)
    let y : Space (m+1) := WithLp.toLp 2 (necessityLinear v (coordInsert j 0 z))
    let c : ℝ := inner ℝ (v j).val x - inner ℝ (v j).val y
    have hv : x = y + c • (v j).val := by
      change x - inner ℝ (v j).val x • (v j).val =
        y - inner ℝ (v j).val y • (v j).val at he
      calc
        x = (x - inner ℝ (v j).val x • (v j).val) + inner ℝ (v j).val x • (v j).val := by abel
        _ = (y - inner ℝ (v j).val y • (v j).val) + inner ℝ (v j).val x • (v j).val := by rw [he]
        _ = y + c • (v j).val := by dsimp [c]; rw [sub_smul]; abel
    have hv' : necessityLinear v t = necessityLinear v (coordInsert j c z) := by
      rw [necessityLinear_insert]
      exact congrArg WithLp.ofLp hv
    have ht := necessityLinear_injective v hd hv'
    funext k
    rw [ht, coordInsert_other]
  · intro h
    rw [← necessity_insert_tail j t, necessity_project_insert, h]

/-- The intersection of all associated infinite cylinders is the full parallelotope. -/
theorem necessity_cylinder_intersection {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m+1) → UnitDirection (m+1)) (hd : 0 < necessityDelta v) :
    {x : Coord (m+1) | ∀ j, perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j} =
      necessityLinear v '' closedUnitCube (m+1) := by
  ext x
  obtain ⟨t,rfl⟩ := necessityLinear_surjective v hd x
  constructor
  · intro h
    have hi : ∀ i : Fin (m+1), 0 ≤ t i ∧ t i ≤ 1 := by
      intro i
      letI : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨j,hj⟩ := exists_ne i
      rcases j.eq_self_or_eq_succAbove i with hji | ⟨k,hk⟩
      · exact (hj hji.symm).elim
      obtain ⟨z,hz,he⟩ := h j
      have ht := (necessity_project_equal_iff v hd j t z).mp he.symm
      have ht' := congrFun ht k
      change t (j.succAbove k) = z k at ht'
      rw [hk,ht']
      exact ⟨hz.1 k,hz.2 k⟩
    exact ⟨t,⟨fun i => (hi i).1,fun i => (hi i).2⟩,rfl⟩
  · rintro ⟨u,hu,he⟩
    have ht := necessityLinear_injective v hd he
    subst u
    intro j
    let z : Coord m := fun k => t (j.succAbove k)
    have hz : z ∈ closedUnitCube m := ⟨fun k => hu.1 _,fun k => hu.2 _⟩
    exact ⟨z,hz,((necessity_project_equal_iff v hd j t z).2 rfl).symm⟩

/-- Orthogonal chart on physical coordinate space, sending the selected unit vector to e₀. -/
def necessityChart {m : ℕ} (v : UnitDirection (m+1)) : Coord (m+1) →ₗ[ℝ] Coord (m+1) where
  toFun x := ((orthogonalChart v).symm (WithLp.toLp 2 x)).ofLp
  map_add' x y := by rw [WithLp.toLp_add,map_add,WithLp.ofLp_add]
  map_smul' c x := by rw [WithLp.toLp_smul,map_smul,WithLp.ofLp_smul]; rfl

lemma necessityChart_preserving {m : ℕ} (v : UnitDirection (m+1)) :
    MeasurePreserving (necessityChart v) :=
  (PiLp.volume_preserving_ofLp (Fin (m+1))).comp
    ((orthogonalChart v).symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (m+1))))

lemma necessityChart_injective {m : ℕ} (v : UnitDirection (m+1)) :
    Function.Injective (necessityChart v) :=
  fun x y h => WithLp.toLp_injective 2 ((orthogonalChart v).symm.injective (WithLp.ofLp_injective 2 h))

lemma necessityChart_abs_det {m : ℕ} (v : UnitDirection (m+1)) :
    |LinearMap.det (necessityChart v)| = 1 := by
  let L := necessityChart v
  have hC : IsCompact (closedUnitCube (m+1)) := isCompact_Icc
  have hS : MeasurableSet (L '' closedUnitCube (m+1)) :=
    (hC.image L.continuous_of_finiteDimensional).isClosed.measurableSet
  have hpre : L ⁻¹' (L '' closedUnitCube (m+1)) = closedUnitCube (m+1) :=
    Set.preimage_image_eq _ (necessityChart_injective v)
  have hVol := (necessityChart_preserving v).measure_preimage hS.nullMeasurableSet
  rw [hpre, closedCube_measure_one, Measure.addHaar_image_linearMap, closedCube_measure_one,mul_one] at hVol
  exact (ENNReal.ofReal_eq_one.mp hVol.symm)

def necessityChartMatrix {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  LinearMap.toMatrix' ((necessityChart (v j)).comp (necessityLinear v).toLinearMap)

lemma necessityChartMatrix_col {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) (i : Fin (m+1)) :
    necessityChartMatrix v j i j = if i=0 then 1 else 0 := by
  rw [necessityChartMatrix, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
  rw [show (necessityLinear v).toLinearMap (Pi.single j 1) = (v j).val.ofLp from necessityLinear_single v j]
  change ((orthogonalChart (v j)).symm (WithLp.toLp 2 (v j).val.ofLp)).ofLp i = _
  rw [WithLp.toLp_ofLp, ←orthogonalChart_axis (v j),LinearIsometryEquiv.symm_apply_apply]
  simp [coordinateUnit,Pi.single_apply]

def necessityMinor {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    Matrix (Fin m) (Fin m) ℝ := (necessityChartMatrix v j).submatrix Fin.succ j.succAbove

lemma necessityMinor_abs_det {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) : |(necessityMinor v j).det| = necessityDelta v := by
  have hfull : |(necessityChartMatrix v j).det| = necessityDelta v := by
    rw [necessityChartMatrix, LinearMap.det_toMatrix', LinearMap.det_comp, abs_mul,
      necessityChart_abs_det, one_mul]
    exact necessityLinear_det v
  have hminor : (necessityChartMatrix v j).det =
      (-1 : ℝ) ^ (j:ℕ) * (necessityMinor v j).det := by
    rw [Matrix.det_succ_column _ j, Fin.sum_univ_succ]
    simp only [necessityChartMatrix_col, Fin.succ_ne_zero, if_false, mul_zero,zero_mul,
      Finset.sum_const_zero,add_zero,Fin.val_zero,zero_add,if_pos rfl,mul_one,necessityMinor]
    simp [Fin.zero_succAbove]
  rw [hminor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hfull
  exact hfull

/-- In chart coordinates, the projected columns are exactly the deleted-row/deleted-column matrix. -/
lemma necessityMinor_coordinates {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) (z : Coord m) (i : Fin m) :
    ((necessityMinor v j).mulVec z) i =
      (necessityChart (v j) (necessityLinear v (coordInsert j 0 z))) i.succ := by
  let L := (necessityChart (v j)).comp (necessityLinear v).toLinearMap
  change (∑ k : Fin m,(LinearMap.toMatrix' L) i.succ (j.succAbove k) * z k) =
    L (coordInsert j 0 z) i.succ
  have he : (LinearMap.toMatrix' L).mulVec (coordInsert j 0 z) = L (coordInsert j 0 z) := by
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [←he]
  change _ = ∑ k : Fin (m+1),(LinearMap.toMatrix' L) i.succ k * coordInsert j 0 z k
  rw [Fin.sum_univ_succAbove _ j, coordInsert_same, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coordInsert_other]

/-- Actual orthogonal projection equals chart embedding of the minor's output. -/
lemma necessityProjected_eq_fiberPoint {m : ℕ}
    (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) (z : Coord m) :
    necessityProjected v j z = fiberPoint (v j) ((necessityMinor v j).mulVec z) := by
  apply (orthogonalChart (v j)).symm.injective
  unfold necessityProjected perpendicularProjection fiberPoint
  rw [map_sub,map_smul,←orthogonalChart_axis (v j),
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  let x := WithLp.toLp 2 (necessityLinear v (coordInsert j 0 z))
  let w := (orthogonalChart (v j)).symm x
  have hw0 : w.ofLp 0 = inner ℝ (v j).val x := by
    calc
      w.ofLp 0 = inner ℝ (coordinateUnit 0) w := by simp [coordinateUnit, EuclideanSpace.inner_single_left]
      _ = inner ℝ ((orthogonalChart (v j)) (coordinateUnit 0)) ((orthogonalChart (v j)) w) := ((orthogonalChart (v j)).inner_map_map _ _).symm
      _ = inner ℝ (v j).val x := by rw [orthogonalChart_axis]; simp [w]
  rw [orthogonalChart_axis]
  apply WithLp.ofLp_injective
  funext i
  simp only [WithLp.ofLp_sub,WithLp.ofLp_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_toLp]
  rcases (0:Fin (m+1)).eq_self_or_eq_succAbove i with hi | ⟨k,hk⟩
  · subst i
    change w.ofLp 0 - inner ℝ (v j).val x * (coordinateUnit 0).ofLp 0 = _
    rw [hw0,coordInsert_same]
    simp [coordinateUnit]
  · subst i
    change w.ofLp ((0:Fin (m+1)).succAbove k) -
      inner ℝ (v j).val x * (coordinateUnit 0).ofLp ((0:Fin (m+1)).succAbove k) = _
    rw [coordInsert_other]
    rw [show (coordinateUnit (0:Fin (m+1))).ofLp ((0:Fin (m+1)).succAbove k) = 0 by
      simp [coordinateUnit,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]]
    simp only [mul_zero,sub_zero]
    exact (necessityMinor_coordinates v j z k).symm

/-- Intrinsic Lebesgue measure of each projected parallelotope. -/
theorem necessity_projected_volume {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) :
    volume { y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j } =
      ENNReal.ofReal (necessityDelta v) := by
  let e : Coord m → fiberSpace (v j) := fun z => fiberIso (v j) (WithLp.toLp 2 z)
  have he : MeasurePreserving e :=
    (fiberIso (v j)).measurePreserving.comp (PiLp.volume_preserving_toLp (Fin m))
  let A := ((necessityMinor v j).toLin')
  let K := A '' closedUnitCube m
  have hK : MeasurableSet K := ((isCompact_Icc).image A.continuous_of_finiteDimensional).isClosed.measurableSet
  have hpre : e ⁻¹' {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j} = K := by
    ext z
    change (e z).val ∈ necessityProjectedSet v j ↔ z ∈ K
    change fiberPoint (v j) z ∈ necessityProjectedSet v j ↔ _
    constructor
    · rintro ⟨u,hu,heq⟩
      rw [necessityProjected_eq_fiberPoint] at heq
      have heq' : e (A u) = e z := Subtype.ext heq
      have hu' := (fiberIso (v j)).injective heq'
      exact ⟨u,hu,WithLp.toLp_injective 2 hu'⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,necessityProjected_eq_fiberPoint v j u⟩
  have hS : MeasurableSet {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j} := by
    have hc : IsCompact (necessityProjectedSet v j) := by
      unfold necessityProjectedSet
      simp_rw [necessityProjected_eq_fiberPoint]
      let A := (necessityMinor v j).toLin'
      have hcont : Continuous (fun z : Coord m => (fiberIso (v j) (WithLp.toLp 2 (A z))).val) :=
        continuous_subtype_val.comp ((fiberIso (v j)).continuous.comp ((PiLp.continuous_toLp 2 (fun _:Fin m=>ℝ)).comp A.continuous_of_finiteDimensional))
      exact isCompact_Icc.image hcont
    exact hc.isClosed.measurableSet.preimage measurable_subtype_coe
  rw [←he.measure_preimage hS.nullMeasurableSet,hpre]
  dsimp [K,A]
  rw [Measure.addHaar_image_linearMap,Matrix.det_mulVecLin,closedCube_measure_one,mul_one,
    necessityMinor_abs_det]

/-- A concrete family of unit directions: only the second standard column is changed. -/
def necessityNearParallel {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    Fin (m+1) → UnitDirection (m+1) :=
  fun j => if h : j = (⟨1, by omega⟩ : Fin (m+1)) then
    ⟨Real.sqrt (1-s^2) • coordinateUnit (0:Fin (m+1)) +
      s • coordinateUnit (⟨1,by omega⟩:Fin (m+1)), by
      have hnonneg : 0≤1-s^2 := by nlinarith
      have h0 : (0:Fin (m+1)) ≠ ⟨1, by omega⟩ := by
        intro he; have := congrArg Fin.val he; simp at this
      have hin : inner ℝ (coordinateUnit (0:Fin (m+1)))
          (coordinateUnit (⟨1,by omega⟩:Fin (m+1))) = 0 := by
        simp [coordinateUnit, EuclideanSpace.inner_single_left, h0, Pi.single_eq_of_ne]
      have H : ‖Real.sqrt (1-s^2) • coordinateUnit (0:Fin (m+1)) +
          s • coordinateUnit (⟨1,by omega⟩:Fin (m+1))‖^2 = 1 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,hin,
          norm_smul,norm_smul,coordinateUnit_norm,coordinateUnit_norm,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs,abs_of_pos hs0]
        simp [Real.sq_sqrt hnonneg]
      nlinarith [norm_nonneg (Real.sqrt (1-s^2) • coordinateUnit (0:Fin (m+1)) +
          s • coordinateUnit (⟨1,by omega⟩:Fin (m+1)))]⟩
  else ⟨coordinateUnit j,coordinateUnit_norm j⟩

lemma necessityNearParallel_delta {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (hs0 : 0<s) (hs1:s<1) :
    necessityDelta (necessityNearParallel hm s hs0 hs1) = s := by
  let k : Fin (m+1) := ⟨1,by omega⟩
  have hk : k ≠ 0 := by intro he;have := congrArg Fin.val he;simp [k] at this
  have hmat : columns (fun i => (necessityNearParallel hm s hs0 hs1 i).val.ofLp) =
    (1:Matrix (Fin (m+1)) (Fin (m+1)) ℝ).updateCol k
      (Real.sqrt (1-s^2) • Pi.single 0 1 + s • Pi.single k 1) := by
    ext i j
    by_cases hj:j=k
    · subst j; simp [columns,necessityNearParallel,k,coordinateUnit, Matrix.updateCol_apply, Pi.single_apply, mul_ite]
    · simp [columns,necessityNearParallel,k,coordinateUnit, Matrix.updateCol_apply, hj, Matrix.one_apply, Pi.single_apply,eq_comm]
  rw [necessityDelta,hmat,Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul]
  have hzero : ((1:Matrix (Fin (m+1)) (Fin (m+1)) ℝ).updateCol k (Pi.single 0 1)).det = 0 := by
    apply Matrix.det_zero_of_column_eq hk
    intro i
    simp [Matrix.updateCol_apply,Matrix.one_apply,hk,Pi.single_apply,eq_comm]
  have hone : (1:Matrix (Fin (m+1)) (Fin (m+1)) ℝ).updateCol k (Pi.single k 1) = 1 := by
    ext i j; by_cases hj:j=k <;> simp [Matrix.updateCol_apply,hj, Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [hzero,mul_zero,zero_add,hone,Matrix.det_one,mul_one,abs_of_pos hs0]

/-- The exponent found by the exact volume ratio is genuinely unbounded as δ tends to zero. -/
theorem necessity_ratio_math {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (ha : α<1) :
    Tendsto (fun δ : ℝ => δ ^ ((α-1)/(m:ℝ))) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_rpow_neg_nhdsGT_zero
  exact div_neg_of_neg_of_pos (sub_neg.mpr ha) (by exact_mod_cast (show 0<m by omega))

/-- Common cylinder intersection from the actual projected parallelepipeds. -/
def necessityCylinder {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) : Set (Coord (m+1)) :=
  {x | ∀ j, perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j}

lemma necessityCylinder_volume {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m+1) → UnitDirection (m+1)) (hd : 0 < necessityDelta v) :
    volume (necessityCylinder v) = ENNReal.ofReal (necessityDelta v) := by
  rw [necessityCylinder,necessity_cylinder_intersection hm v hd,necessity_parallelotope_volume]

lemma necessityCylinder_measurable {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m+1) → UnitDirection (m+1)) (hd : 0 < necessityDelta v) :
    MeasurableSet (necessityCylinder v) := by
  rw [necessityCylinder,necessity_cylinder_intersection hm v hd]
  exact (isCompact_Icc.image (necessityLinear v).continuous).isClosed.measurableSet

/-- For the atomic direction measures, the weighted direction product reduces to
the indicated constant times the characteristic function of the intersection. -/
def necessityAtomicIntegrand {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1)) (α : ℝ)
    (x : Coord (m+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (necessityDelta v ^ α) *
    ∏ j, (if perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j then 1 else 0)

lemma necessityAtomicIntegrand_eq_indicator {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (α : ℝ) :
    necessityAtomicIntegrand v α = (necessityCylinder v).indicator (fun _ => ENNReal.ofReal (necessityDelta v^α)) := by
  funext x
  by_cases h: x∈necessityCylinder v
  · have h' : ∀ j : Fin (m+1), perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j := h
    simp [necessityAtomicIntegrand,h',h,Set.indicator_of_mem]
  · have h' : ∃ j : Fin (m+1), perpendicularProjection (v j) (WithLp.toLp 2 x) ∉ necessityProjectedSet v j := by
      simpa [necessityCylinder] using h
    obtain ⟨j,hj⟩ := h'
    have hp : (∏ k : Fin (m+1), (if perpendicularProjection (v k) (WithLp.toLp 2 x) ∈ necessityProjectedSet v k then (1:ℝ≥0∞) else 0)) = 0 :=
      Finset.prod_eq_zero (mem_univ j) (if_neg hj)
    simp [necessityAtomicIntegrand,hp,h,Set.indicator_of_notMem]

/-- Exact numerical ratio with the actual intrinsic projected volumes and Lebesgue integral. -/
theorem necessity_exact_ratio {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m+1) → UnitDirection (m+1)) (hd : 0 < necessityDelta v) (α : ℝ) :
    (∫⁻x, (necessityAtomicIntegrand v α x)^((1:ℝ)/(m:ℝ))).toReal /
      (∏ j, (volume {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j})^((1:ℝ)/(m:ℝ))).toReal =
      necessityDelta v ^ ((α-1)/(m:ℝ)) := by
  let δ := necessityDelta v
  let r : ℝ := 1/(m:ℝ)
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hr : 0<r := one_div_pos.mpr hm0
  have hδ : 0<δ := hd
  have hn : (∫⁻x, (necessityAtomicIntegrand v α x)^r) = ENNReal.ofReal (δ^(α*r+1)) := by
    rw [necessityAtomicIntegrand_eq_indicator]
    have hf : (fun x : Coord (m+1) => ((necessityCylinder v).indicator (fun _ => ENNReal.ofReal (δ^α)) x)^r) =
        (necessityCylinder v).indicator (fun _ => (ENNReal.ofReal (δ^α))^r) := by
      funext x; by_cases h:x∈necessityCylinder v
      · simp [h]
      · simp [h,ENNReal.zero_rpow_of_pos hr]
    rw [hf,lintegral_indicator_const (necessityCylinder_measurable hm v hd),necessityCylinder_volume hm v hd]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ.le α) hr.le,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hδ.le α) r),←Real.rpow_mul hδ.le]
    rw [Real.rpow_add_one hδ.ne' ]
  have hden : (∏ j : Fin (m+1), (volume {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j})^r) =
      ENNReal.ofReal (δ^(r*(m+1:ℕ))) := by
    simp_rw [necessity_projected_volume]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_rpow_of_nonneg hδ.le hr.le,←ENNReal.ofReal_pow (Real.rpow_nonneg hδ.le r),
      ←Real.rpow_natCast,←Real.rpow_mul hδ.le]
  rw [show (1:ℝ)/(m:ℝ)=r from rfl,hn,hden,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _), ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _),
    ←Real.rpow_sub hδ]
  congr 1
  dsimp [r]
  push_cast
  field_simp [hm0.ne'] <;> ring

/-- For every dimension at least two and every α<1, no finite constant survives
the atomic projected-parallelotope test. -/
theorem necessity_no_finite_constant {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (ha:α<1) :
    ∀ K : ℝ, ∃ v : Fin (m+1) → UnitDirection (m+1),
      0<necessityDelta v ∧
      K < (∫⁻x, (necessityAtomicIntegrand v α x)^((1:ℝ)/(m:ℝ))).toReal /
      (∏ j, (volume {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j})^((1:ℝ)/(m:ℝ))).toReal := by
  intro K
  have ht := necessity_ratio_math hm α ha
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, K < δ^((α-1)/(m:ℝ)) :=
    (tendsto_atTop.1 ht (K+1)).mono (fun _ h=>by linarith)
  have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ := self_mem_nhdsWithin
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ<1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨s,⟨hs,hs0⟩,hs1⟩ := ((he.and h0).and h1).exists
  let v := necessityNearParallel hm s hs0 hs1
  have hδ : necessityDelta v = s := necessityNearParallel_delta hm s hs0 hs1
  have hd : 0<necessityDelta v := hδ ▸ hs0
  refine ⟨v,hd,?_⟩
  rw [necessity_exact_ratio hm v hd α,hδ]
  exact hs

/-- The characteristic function on the actual direction bundle (zero or one). -/
def necessityBundleIndicator {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (j : Fin (m+1)) : DirectionBundle (m+1) → ℝ≥0∞ :=
  fun p => if p.val.2 ∈ necessityProjectedSet v j then 1 else 0

lemma necessityProjectedSet_measurable {m : ℕ}
    (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    MeasurableSet (necessityProjectedSet v j) := by
  unfold necessityProjectedSet
  simp_rw [necessityProjected_eq_fiberPoint]
  let A := (necessityMinor v j).toLin'
  have hcont : Continuous (fun z : Coord m => (fiberIso (v j) (WithLp.toLp 2 (A z))).val) :=
    continuous_subtype_val.comp ((fiberIso (v j)).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _:Fin m=>ℝ)).comp A.continuous_of_finiteDimensional))
  exact (isCompact_Icc.image hcont).isClosed.measurableSet

lemma necessityBundleIndicator_measurable {m : ℕ}
    (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    Measurable (necessityBundleIndicator v j) :=
  by
    change Measurable ((Prod.snd ∘ Subtype.val ⁻¹' necessityProjectedSet v j).indicator (fun _ => (1:ℝ≥0∞)))
    exact measurable_const.indicator ((necessityProjectedSet_measurable v j).preimage
      (measurable_snd.comp measurable_subtypeVal))

lemma necessity_direction_mass {m : ℕ}
    (v : Fin (m+1) → UnitDirection (m+1)) (j : Fin (m+1)) :
    directionMass (Measure.dirac (v j)) (necessityBundleIndicator v j) =
      ENNReal.ofReal (necessityDelta v) := by
  rw [directionMass,lintegral_dirac' _ (fiberLIntegral_measurable (necessityBundleIndicator_measurable v j)),
    fiberLIntegral_intrinsic _ (necessityBundleIndicator_measurable v j) (v j)]
  change (∫⁻ y : fiberSpace (v j), (if y.val ∈ necessityProjectedSet v j then (1:ℝ≥0∞) else 0)) = _
  have hm : MeasurableSet {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j} :=
    (necessityProjectedSet_measurable v j).preimage measurable_subtypeVal
  change (∫⁻ y : fiberSpace (v j), {y : fiberSpace (v j) | y.val ∈ necessityProjectedSet v j}.indicator (fun _ => (1:ℝ≥0∞)) y) = _
  rw [lintegral_indicator_const hm,one_mul,necessity_projected_volume]

/-- The product measure of the n Dirac masses really evaluates at the chosen tuple. -/
lemma necessity_pi_dirac_lintegral {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (f : (Fin (m+1) → UnitDirection (m+1)) → ℝ≥0∞) :
    (∫⁻ u,f u ∂Measure.pi (fun i => Measure.dirac (v i))) = f v := by
  let μ := Measure.pi (fun i => Measure.dirac (v i))
  have hμ : μ {v} = 1 := by
    change Measure.pi (fun i => Measure.dirac (v i)) {v} = _
    rw [Measure.pi_singleton]
    simp
  have he : ∀ᵐ u ∂μ, u=v := by
    have ht : ∀ᵐ u ∂μ, u∈({v}:Set (Fin (m+1) → UnitDirection (m+1))) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton v)).mpr hμ
    simpa using ht
  calc
    _ = ∫⁻ u, f v ∂μ := lintegral_congr_ae (he.mono (fun u hu => congrArg f hu))
    _ = f v := by simp

/-- The genuine direction-measure integral with determinant power α evaluates
to the atomic projected-cylinder integrand, using the actual definitions in the paper. -/
lemma necessity_atomic_direction_integral {m : ℕ} (v : Fin (m+1) → UnitDirection (m+1))
    (hd : 0 < necessityDelta v) (α : ℝ) (x : Coord (m+1)) :
    (∫⁻ u, (determinantDirection u)^α *
        ∏ j, directionPullback (necessityBundleIndicator v j) x (u j)
        ∂Measure.pi (fun i => Measure.dirac (v i))) =
      necessityAtomicIntegrand v α x := by
  rw [necessity_pi_dirac_lintegral]
  change (ENNReal.ofReal (necessityDelta v))^α *
      (∏ j, (if perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j then 1 else 0 : ℝ≥0∞)) =
      ENNReal.ofReal (necessityDelta v^α) *
      (∏ j, (if perpendicularProjection (v j) (WithLp.toLp 2 x) ∈ necessityProjectedSet v j then 1 else 0 : ℝ≥0∞))
  rw [ENNReal.ofReal_rpow_of_pos hd]

/-- The manuscript necessity assertion in its literal endpoint inequality:
for each n≥2 and α<1, an atomic direction choice and genuine projected
Euclidean parallelotope indicators produce arbitrarily large quotient. -/
theorem actual_determinant_first_power_necessary {m : ℕ} (hm : 1≤m)
    (α : ℝ) (ha : α < 1) (K : ℝ) :
    ∃ v : Fin (m+1) → UnitDirection (m+1),
      0<necessityDelta v ∧
      (∀ j, Measurable (necessityBundleIndicator v j)) ∧
      K <
        (∫⁻ x, (∫⁻ u,(determinantDirection u)^α *
          ∏ j,directionPullback (necessityBundleIndicator v j) x (u j)
            ∂Measure.pi (fun i=>Measure.dirac (v i)))^((1:ℝ)/(m:ℝ))).toReal /
        (∏ j,directionMass (Measure.dirac (v j)) (necessityBundleIndicator v j)^((1:ℝ)/(m:ℝ))).toReal := by
  obtain ⟨v,hd,hK⟩ := necessity_no_finite_constant hm α ha K
  refine ⟨v,hd,necessityBundleIndicator_measurable v,?_⟩
  simp_rw [necessity_atomic_direction_integral v hd,necessity_direction_mass]
  simpa only [necessity_projected_volume] using hK

end
end R529
