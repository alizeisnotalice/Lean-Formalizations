module

public import Mathlib
public import R132Signed
public import R132Receiver
public import R17.CubeGeometryLocal

@[expose] public section
noncomputable section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal NNReal Classical
namespace PTZ.R132.LocalCharge
open MeasureGrid
variable {d : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3500000

/-- Real vector measures have finite total variation by the Hahn decomposition. -/
lemma signed_finite (μ : Signed d) : μ.variation univ < ⊤ := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  exact measure_lt_top _ _

/-- Bounded measurable functions are integrable against finite signed measures. -/
lemma signed_integrable (μ : Signed d) {T : Space d → ℝ} {A : ℝ}
    (hm : Measurable T) (hb : ∀ x, |T x| ≤ A) : μ.Integrable T := by
  letI : IsFiniteMeasure μ.variation := ⟨signed_finite μ⟩
  exact Integrable.of_bound hm.aestronglyMeasurable A
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

/-- For a one-sign residual, the total variation is the absolute total mass. -/
lemma one_sign_real {μ : Signed d} (h : OneSign μ) : μ.variation.real univ = |μ univ| := by
  have pos (m : Signed d) (hm : ∀ S, MeasurableSet S → 0 ≤ m S) :
      m.variation.real univ = |m univ| := by
    have hn : 0 ≤ m := VectorMeasure.le_iff.mpr hm
    have hr := (VectorMeasure.le_restrict_univ_iff_le 0 m).mpr hn
    let ν := SignedMeasure.toMeasureOfZeroLE m univ MeasurableSet.univ hr
    have he : ν.toSignedMeasure = m := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure m hr
    rw [← he,Measure.variation_toSignedMeasure,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,abs_of_nonneg measureReal_nonneg]
  rcases h.2 with hp|hn
  · exact pos _ hp
  · have hh := pos (-μ) (fun A hA => by simpa using hn A hA)
    simpa [VectorMeasure.variation_neg] using hh

/-- An identity of signed measures on all Borel sets may be tested against any
bounded measurable scalar, with both signs allowed. -/
lemma density_test {f T : Space d → ℝ} {A : ℝ} {μ : Signed d}
    (hi : Integrable f volume) (hm : Measurable T) (hb : ∀ x, |T x| ≤ A)
    (he : ∀ S, MeasurableSet S → μ S = ∫ x in S, f x) :
    (∫ x, f x * T x) = ∫ᵛ x, T x ∂•μ := by
  let U := fun x => T x + A
  have hu : Measurable U := hm.add measurable_const
  have hn (x) : 0 ≤ U x := by unfold U; linarith [(abs_le.mp (hb x)).1]
  have hU (x) : |U x| ≤ A+A := by
    rw [abs_of_nonneg (hn x)]
    exact add_le_add_left (le_trans (le_abs_self _) (hb x)) _
  have H (m : Signed d) (g : Space d → ℝ) (hg : Integrable g volume)
      (heq : ∀ S, MeasurableSet S → m S = ∫ x in S, g x) :
      (∫ᵛ x, U x ∂•m) ≤ ∫ x, g x * U x := by
    have hw := errors_weighted (L := [(1,m)]) hg
      (fun e _ => signed_finite e.2) (fun S hS _ => by simp [heq S hS])
      hu hn hU (subset_univ _)
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hw
  have he' : (∫ᵛ x, U x ∂•μ) = ∫ x, f x * U x := by
    apply le_antisymm (H μ f hi he)
    have hh := H (-μ) (fun x => -f x) hi.neg (fun S hS => by
      simp [he S hS]
      exact (integral_neg (μ:=volume.restrict S) (f:=f)).symm)
    simpa only [VectorMeasure.integral_neg_vectorMeasure,neg_mul,integral_neg,
      neg_le_neg_iff] using hh
  letI : IsFiniteMeasure μ.variation := ⟨signed_finite μ⟩
  have hfi := hi.mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖T x‖ ≤ A by simpa only [Real.norm_eq_abs] using hb x)
  have he0 := he univ MeasurableSet.univ
  rw [Measure.restrict_univ] at he0
  unfold U at he'
  simp_rw [mul_add] at he'
  rw [VectorMeasure.integral_fun_add (signed_integrable μ hm hb) (integrable_const A),
    VectorMeasure.integral_const,ContinuousLinearMap.lsmul_apply,smul_eq_mul,he0,
    integral_add hfi (hi.mul_const A),integral_mul_const,mul_comm A] at he'
  exact (add_right_cancel he').symm

/-- The symmetric estimate for one signed error follows by testing both signs. -/
lemma piece_abs {β : Signed d} {s h A L : ℝ} (hs : 0 < s) (hp : Piece s h β)
    {T : Space d → ℝ} (hm : Measurable T) (hb : ∀ x, |T x| ≤ A)
    (hc : ∀ x y, |T x - T y| ≤ L * Real.sqrt (dist x y / s)) (hL : 0 ≤ L) :
    |∫ᵛ x, T x ∂•β| ≤ max A (L * Real.sqrt (2 * Real.sqrt d)) *
      (Real.sqrt h * β.variation.real univ) := by
  refine abs_le.mpr ⟨piece_test hs hp hm hb hc hL,?_⟩
  have h := piece_test hs hp (T := fun x => -T x) hm.neg
    (fun x => by rw [abs_neg]; exact hb x)
    (fun x y => by rw [show -T x - -T y = T y - T x by ring,abs_sub_comm]; exact hc x y) hL
  rwa [VectorMeasure.integral_fun_neg,neg_le_neg_iff] at h

/-- The support of a level-l tensor hat has diameter at most twice the
Euclidean half-diagonal of its support box. -/
lemma hat_diameter (l : ℕ) (q : Grid d) {x y : Space d}
    (hx : x ∈ tsupport (hat l q)) (hy : y ∈ tsupport (hat l q)) :
    ‖x-y‖ ≤ 2 * Real.sqrt d * scale l := by
  have hsub : tsupport (hat l q) ⊆ R17.closedCube (node l q) (scale l) := by
    apply closure_minimal _ (R17.closedCube_isClosed _ _)
    intro z hz i
    rw [hat_eq] at hz
    exact (R17.tensorHat_support_coordinate (scale_pos _) hz i).le
  have hu (i : Fin d) : ‖(x-y) i‖ ≤ 2 * scale l := by
    rw [PiLp.sub_apply,Real.norm_eq_abs]
    have he := abs_sub_le (x i) (node l q i) (y i)
    rw [abs_sub_comm (node l q i) (y i)] at he
    linarith [hsub hx i,hsub hy i]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (scale_pos l).le),
    EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

/-- A coarse hat sees only finitely many nodes at any one level. -/
lemma node_window (k l : ℕ) (q : Grid d) :
    ∃ M : ℕ, ∀ z ∉ R17.gridBox d M, hat k q (node l z) = 0 := by
  let r := ‖node k q‖ + scale k
  obtain ⟨M,hM⟩ := exists_nat_gt (r / scale l)
  refine ⟨M,?_⟩
  intro z hz
  by_contra ht
  rw [hat_eq] at ht
  apply hz
  rw [R17.gridBox_mem]
  intro i
  have h1 : |node l z i - node k q i| < scale k :=
    R17.tensorHat_support_coordinate (scale_pos k) ht i
  have h2 : |node k q i| ≤ ‖node k q‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (node k q) i
  have he : |scale l * (z i:ℝ)| ≤ r := by
    have hh := abs_add_le (node l z i - node k q i) (node k q i)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add h1.le h2).trans_eq (add_comm _ _))
  rw [abs_mul,abs_of_pos (scale_pos l),mul_comm] at he
  have hl := abs_le.mp (((le_div_iff₀ (scale_pos l)).mpr he).trans hM.le)
  exact_mod_cast hl

/-- The cancellation budget at one direction and one coarse node. -/
def nodeCharge (v : Space d) (N k : ℕ) (q : Grid d) (β : Pieces d) : ℝ :=
  ∑ l ∈ Finset.Icc k N, Real.sqrt (scale l / scale k) *
    (∑' z : Grid d, hat k q (node l z) * (β v l z).variation.real univ)

/-- Each individual charge is nonnegative. -/
lemma nodeCharge_nonneg (v : Space d) (N k : ℕ) (q : Grid d) (β : Pieces d) :
    0 ≤ nodeCharge v N k q β := by
  unfold nodeCharge
  simp_rw [hat_eq]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (Real.sqrt_nonneg _)
    (tsum_nonneg fun _ => mul_nonneg (R17.tensorHat_nonneg _ _ _) ENNReal.toReal_nonneg)

/-- Test the complete cancellation identity on one coarse node, using exactly
the interpolation weights and the square roots of the scale ratios. -/
lemma node_test {g : Space d → ℝ} {V : Finset (Space d)} {N k : ℕ} {R β : Pieces d}
    (hg : Integrable (gradient g) volume) (h : Cancellation g V N R β)
    {v : Space d} (hv : v ∈ V) (hunit : ‖v‖ = 1)
    (hk : k ∈ Finset.Icc 1 N) (q : Grid d)
    {A L : ℝ} {T : Space d → ℝ} (hm : Measurable T) (hb : ∀ x, |T x| ≤ A)
    (hc : ∀ x y, |T x - T y| ≤ L * Real.sqrt (dist x y / scale k)) (hL : 0 ≤ L) :
    |∫ x, hat k q x * inner ℝ v (gradient g x) * T x| ≤
      max A (L * Real.sqrt (2 * Real.sqrt d)) *
        (‖smoothMoment g k q‖ + nodeCharge v N k q β) := by
  let C := max A (L * Real.sqrt (2 * Real.sqrt d))
  have hC : 0 ≤ C := (mul_nonneg hL (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  obtain ⟨hr,hrm,_,_,_,hdec⟩ := h v hv k hk q
  choose M hM using fun l => node_window k l q
  let a := fun l z => hat k q (node l z)
  let P := fun l => ∑ z ∈ R17.gridBox d (M l), a l z • β v l z
  let μ := R v k q + ∑ l ∈ Finset.Icc k N, P l
  have he (S : Set (Space d)) (hs : MeasurableSet S) : μ S =
      ∫ x in S, hat k q x * inner ℝ v (gradient g x) := by
    rw [hdec S hs]
    unfold μ P
    simp only [FunLike.coe_add,FunLike.coe_sum,Finset.sum_apply,Pi.add_apply,FunLike.coe_smul,
      Pi.smul_apply,smul_eq_mul,a]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact (tsum_eq_sum (fun z hz => by rw [hM l z hz,zero_mul])).symm
  have hi : Integrable (fun x => hat k q x * inner ℝ v (gradient g x)) volume := by
    rw [hat_eq]
    exact (hg.const_inner v).bdd_mul (R17.tensorHat_lipschitz (scale_pos k) q).continuous.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (R17.tensorHat_nonneg _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ => R17.hat_nonneg _) (fun _ _ => R17.hat_le_one _))
  have hi' (m : Signed d) := signed_integrable m hm hb
  rw [density_test hi hm hb he]
  unfold μ
  rw [VectorMeasure.integral_add_vectorMeasure (hi' _) (hi' _),
    VectorMeasure.integral_finsetSum_vectorMeasure (fun l _ => hi' (P l)),mul_add]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have hp : Piece (scale k) 1 (R v k q) := ⟨hr.1,one_pos,le_rfl,by simp⟩
    have hh := piece_abs (scale_pos k) hp hm hb hc hL
    rw [Real.sqrt_one,one_mul,one_sign_real hr,hrm] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [Real.norm_eq_abs,hunit,one_mul] using norm_inner_le_norm (𝕜:=ℝ) v (smoothMoment g k q)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold nodeCharge
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hkl := (Finset.mem_Icc.mp hl).1
    have hl' : l ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1.trans hkl,(Finset.mem_Icc.mp hl).2⟩
    have hrat : scale l / scale k ≤ 1 := by
      rw [div_le_iff₀ (scale_pos k),one_mul]
      simpa only [scale,one_div] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^k)
        (pow_le_pow_right₀ (by norm_num) hkl)
    have he' : (∑' z : Grid d, a l z * (β v l z).variation.real univ) =
        ∑ z ∈ R17.gridBox d (M l), a l z * (β v l z).variation.real univ :=
      tsum_eq_sum (fun z hz => by unfold a; rw [hM l z hz,zero_mul])
    unfold P
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun z _ => hi' (a l z • β v l z))]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    change _ ≤ C * (Real.sqrt (scale l / scale k) * (∑' z : Grid d, a l z * (β v l z).variation.real univ))
    rw [he',Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    have hβ := (h v hv l hl' z).2.2
    have hp : Piece (scale k) (scale l / scale k) (β v l z) := by
      refine ⟨hβ.1,div_pos (scale_pos _) (scale_pos _),hrat,fun _ =>
        ⟨hβ.2.1,tsupport (hat l z),isClosed_closure,hβ.2.2.1,?_⟩⟩
      intro x hx y hy
      exact (hat_diameter l z hx hy).trans_eq (by field_simp [(scale_pos k).ne'])
    have ha : 0 ≤ a l z := by unfold a; rw [hat_eq]; exact R17.tensorHat_nonneg _ _ _
    rw [VectorMeasure.integral_smul_vectorMeasure,smul_eq_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (piece_abs (scale_pos k) hp hm hb hc hL) ha).trans_eq
      (by unfold C; ring)

/-- All terms of the nearby sum lie in one finite box. On the seventeen-fold
coordinate neighborhood these hats form a partition of unity. -/
lemma nearby_partition (k : ℕ) (p : Grid d) :
    ∃ Q : Finset (Grid d), (∀ q, q ∈ Q ↔ nearby k p q) ∧
      ∀ y ∈ R17.closedCube (node k p) (17 * scale k), ∑ q ∈ Q, hat k q y = 1 := by
  let s := scale k
  have hs : 0 < s := scale_pos k
  obtain ⟨M,hM⟩ := exists_nat_gt ((‖node k p‖ + 20*s) / s)
  have hM' : ‖node k p‖ + 20*s < s*(M:ℝ) :=
    ((div_lt_iff₀ hs).mp hM).trans_eq (mul_comm _ _)
  have hcoord (i : Fin d) : |node k p i| ≤ ‖node k p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (node k p) i
  have hsub (q : Grid d) (hq : nearby k p q) : q ∈ R17.gridBox d M := by
    rw [R17.gridBox_mem]
    intro i
    have hh := abs_add_le (node k p i) (node k q i - node k p i)
    rw [show node k p i + (node k q i - node k p i) = node k q i by ring,
      abs_sub_comm (node k q i)] at hh
    have he : |s * (q i:ℝ)| ≤ s*(M:ℝ) := hh.trans
      ((add_le_add (hcoord i) (hq i)).trans hM'.le)
    rw [abs_mul,abs_of_pos hs] at he
    exact_mod_cast abs_le.mp ((mul_le_mul_iff_right₀ hs).mp he)
  refine ⟨(R17.gridBox d M).filter (nearby k p),fun q =>
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hsub q h,h⟩⟩,?_⟩
  intro y hy
  have hb (i : Fin d) : |y i| < s*(M:ℝ) := by
    have hh := abs_add_le (y i - node k p i) (node k p i)
    rw [sub_add_cancel] at hh
    have hh' : |y i - node k p i| ≤ 17*s := hy i
    linarith [hcoord i]
  simp_rw [hat_eq]
  rw [← R17.gridBox_partition_interior hs hb]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq h
  by_contra hn
  apply h
  refine Finset.mem_filter.mpr ⟨hq,?_⟩
  intro i
  have H : |y i - node k q i| < s := R17.tensorHat_support_coordinate hs hn i
  have H' : |y i - node k p i| ≤ 17*s := hy i
  have hh := abs_sub_le (node k p i) (y i) (node k q i)
  rw [abs_sub_comm (node k p i) (y i)] at hh
  change _ ≤ 20*s
  linarith

/-- A finite sum over the exact neighborhood equals its infinite-lattice
expression, for an arbitrary scalar coefficient. -/
lemma near_sum (k : ℕ) (p : Grid d) {Q : Finset (Grid d)}
    (hQ : ∀ q, q ∈ Q ↔ nearby k p q) (f : Grid d → ℝ) :
    (∑' q : Grid d, if nearby k p q then f q else 0) = ∑ q ∈ Q, f q := by
  rw [tsum_eq_sum (s := Q) (fun q hq => if_neg (mt (hQ q).mpr hq))]
  exact Finset.sum_congr rfl (fun q hq => if_pos ((hQ q).mp hq))

/-- The complete nodal cost is nonnegative. -/
lemma budget_nonneg (g : Space d → ℝ) (V : Finset (Space d)) (N k : ℕ) (p : Grid d)
    (β : Pieces d) : 0 ≤ charge V N k p β + localMass g k p := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun v _ => tsum_nonneg fun q =>
      ite_nonneg (nodeCharge_nonneg v N k q β) le_rfl
  · exact tsum_nonneg fun q => ite_nonneg (norm_nonneg _) le_rfl

/-- The derivative pairing for a test on the local coordinate neighborhood is
controlled by precisely the two charges occurring in Lemma 5.2. -/
lemma local_test {g : Space d → ℝ} {V : Finset (Space d)} {N k : ℕ} {R β : Pieces d}
    (hg : Integrable (gradient g) volume) (h : Cancellation g V N R β)
    {v : Space d} (hv : v ∈ V) (hunit : ‖v‖ = 1)
    (hk : k ∈ Finset.Icc 1 N) (p : Grid d)
    {A L : ℝ} {T : Space d → ℝ} (hm : Measurable T) (hb : ∀ x, |T x| ≤ A)
    (hc : ∀ x y, |T x - T y| ≤ L * Real.sqrt (dist x y / scale k)) (hL : 0 ≤ L)
    (hS : Function.support T ⊆ R17.closedCube (node k p) (17*scale k)) :
    |∫ x, inner ℝ v (gradient g x) * T x| ≤
      max A (L * Real.sqrt (2 * Real.sqrt d)) * (charge V N k p β + localMass g k p) := by
  obtain ⟨Q,hQ,hpart⟩ := nearby_partition k p
  let F := fun x => inner ℝ v (gradient g x) * T x
  have hi : Integrable F volume := (hg.const_inner v).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖T x‖ ≤ A by simpa only [Real.norm_eq_abs] using hb x)
  have hi' (q : Grid d) (_ : q ∈ Q) :
      Integrable (fun x => hat k q x * inner ℝ v (gradient g x) * T x) volume := by
    simp_rw [mul_assoc,hat_eq]
    exact hi.bdd_mul (R17.tensorHat_lipschitz (scale_pos k) q).continuous.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (R17.tensorHat_nonneg _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ => R17.hat_nonneg _) (fun _ _ => R17.hat_le_one _))
  have he (x : Space d) : inner ℝ v (gradient g x) * T x =
      ∑ q ∈ Q, hat k q x * inner ℝ v (gradient g x) * T x := by
    rw [← Finset.sum_mul,← Finset.sum_mul]
    by_cases ht : T x = 0
    · simp [ht]
    · rw [hpart x (hS ht),one_mul]
  have hcost : (∑ q ∈ Q, nodeCharge v N k q β) ≤ charge V N k p β := by
    let c := fun w => ∑' q : Grid d, if nearby k p q then nodeCharge w N k q β else 0
    have hpos (w : Space d) (_ : w ∈ V) : 0 ≤ c w :=
      tsum_nonneg fun q => ite_nonneg (nodeCharge_nonneg _ _ _ _ _) le_rfl
    exact (near_sum k p hQ (fun q => nodeCharge v N k q β)).symm.le.trans
      (Finset.single_le_sum hpos hv)
  rw [show (fun x => inner ℝ v (gradient g x) * T x) =
    (fun x => ∑ q ∈ Q, hat k q x * inner ℝ v (gradient g x) * T x) from funext he]
  rw [integral_finsetSum Q hi']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun q _ => node_test hg h hv hunit hk q hm hb hc hL)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,add_comm (charge V N k p β),localMass,
    near_sum k p hQ]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost)
    ((mul_nonneg hL (Real.sqrt_nonneg _)).trans (le_max_right _ _))

end PTZ.R132.LocalCharge
