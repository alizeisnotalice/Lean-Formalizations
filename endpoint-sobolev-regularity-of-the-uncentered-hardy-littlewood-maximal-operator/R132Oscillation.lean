module

public import Mathlib
public import R132Dual
public import R132Local
public import R17.ActualSmoothVariation
public import R17.ActualGridMeshReverse

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter R17
open scoped Topology ContDiff ENNReal NNReal Classical

namespace PTZ.R132.LocalCharge
open MeasureGrid
variable {d : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3600000

/-- The direction set contains each unit vector used for the coordinate tests. -/
lemma unit_member {V A : Finset (Space d)} {u : Space d → Fin (d-1) → Space d}
    (h : DirectionSetWithNet V A u) (i : Fin d) :
    EuclideanSpace.single i (1:ℝ) ∈ V ∧ ‖EuclideanSpace.single i (1:ℝ)‖ = 1 := by
  refine ⟨(h.2.2 _).mpr (Or.inl ⟨i,?_⟩),?_⟩
  · ext j
    simp [axis,PiLp.ofLp_single,Pi.single_apply,eq_comm]
  · simpa using (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i

/-- Centering and scaling transform each spatial difference by exactly the
inverse scale. -/
lemma inverse_distance {s : ℝ} (hs : 0 < s) (c x y : Space d) :
    dist (s⁻¹ • (x-c)) (s⁻¹ • (y-c)) = dist x y / s := by
  rw [dist_eq_norm,← smul_sub,show x-c-(y-c) = x-y by abel,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le),← dist_eq_norm,div_eq_inv_mul]

/-- A point in the rescaled support is within the corresponding physical radius. -/
lemma inverse_support {s r : ℝ} (hs : 0 < s) {x c : Space d}
    (h : s⁻¹ • (x-c) ∈ closedBall (0:Space d) r) : dist x c ≤ r*s := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ← dist_eq_norm,← div_eq_inv_mul] at h
  exact (div_le_iff₀ hs).mp h

/-- A ball with center in the one-mesh cube has a controlled coordinate reach. -/
lemma center_reach {s : ℝ} (hs : 0 < s) {x c a : Space d}
    (hc : c ∈ closedCube a s) (hx : dist x c ≤ 12*s) : x ∈ closedCube a (17*s) := by
  intro i
  have hi : |x i - c i| ≤ dist x c := by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using PiLp.norm_apply_le (x-c) i
  exact (abs_sub_le _ (c i) _).trans ((add_le_add (hi.trans hx) (hc i)).trans (by linarith))

/-- On each rescaled ball the derivative pairing gains exactly the Jacobian
factor t/t^d. All tests pull back to the original seventeen-mesh window. -/
lemma normalized_test {g : Space d → ℝ} {V A : Finset (Space d)} {N k : ℕ}
    {u : Space d → Fin (d-1) → Space d} {R β : Pieces d}
    (hg : ContDiff ℝ 1 g) (hi : Integrable (gradient g) volume)
    (hv : DirectionSetWithNet V A u) (h : Cancellation g V N R β) (hk : k ∈ Finset.Icc 1 N)
    (p : Grid d) {c : Space d} (hc : c ∈ closedCube (node k p) (scale k))
    (i : Fin d) (T : Space d → ℝ) (B L : ℝ) (hm : Measurable T)
    (hS : Function.support T ⊆ region d) (hb : ∀ y, |T y| ≤ B)
    (hl : ∀ y z, |T y - T z| ≤ L * Real.sqrt (dist y z)) (hL : 0 ≤ L) :
    let t := 4 * scale k
    |∫ y, fderiv ℝ (normalizedInput c t g) y (EuclideanSpace.single i 1) * T y| ≤
      max B (L * Real.sqrt (2 * Real.sqrt d)) *
        (t*(t^d)⁻¹ * (charge V N k p β + localMass g k p)) := by
  let t := 4 * scale k
  have hs := scale_pos k
  have ht : 0 < t := by unfold t; positivity
  let v := EuclideanSpace.single i (1:ℝ)
  let U := fun x : Space d => T (t⁻¹ • (x-c))
  have hu : Function.support U ⊆ closedCube (node k p) (17 * scale k) := by
    intro x hx
    exact center_reach hs hc ((inverse_support ht (x := x) (c := c) (hS hx)).trans_eq
      (by unfold t; ring))
  have hdist (x y) : |U x - U y| ≤ L * Real.sqrt (dist x y / scale k) := by
    apply (hl _ _).trans
    rw [inverse_distance ht]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left dist_nonneg hs (by unfold t; linarith))) hL
  have H := local_test hi h (unit_member hv i).1 (unit_member hv i).2 hk p
    (show Measurable U from hm.comp (by fun_prop : Measurable (fun x : Space d => t⁻¹ • (x-c))))
    (fun _ => hb _) hdist hL hu
  let f := fun x => inner ℝ v (gradient g x) * U x
  have he (y : Space d) : fderiv ℝ (normalizedInput c t g) y v * T y =
      t * shiftedInput c f (t • y) := by
    unfold shiftedInput f U
    rw [normalizedInput_fderiv hg _ _ ht,smul_apply,smul_eq_mul,
      real_inner_comm,R136.bv_gradient_inner,add_sub_cancel_left,smul_smul,
      inv_mul_cancel₀ ht.ne',one_smul,mul_assoc]
  change |∫ y, fderiv ℝ (normalizedInput c t g) y v * T y| ≤ _
  simp_rw [he]
  rw [integral_dilateDensity (shiftedInput c f) ht]
  unfold shiftedInput
  rw [integral_add_left_eq_self,abs_mul,abs_of_pos (show 0 < t*(t^d)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ t*(t^d)⁻¹)).trans_eq
    (by dsimp only [t]; ring)

/-- Reflection converts the arbitrary mollifier in the statement into a
probability density for the positive-translation averaging convention. -/
lemma reflect_density {ψ : Space d → ℝ} (hψ : Mollifier ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ κ : GeneralDensity d B, κ.density = (fun x => ψ (-x)) := by
  obtain ⟨B,hB⟩ := hψ.1.2.exists_bound_of_continuous hψ.1.1.continuous
  have hc : Continuous (fun x => ψ (-x)) := hψ.1.1.continuous.comp continuous_neg
  have hs : Function.support (fun x => ψ (-x)) ⊆ closedBall (0:Space d) 1 := by
    intro x hx
    simpa using hψ.2.2.2 (subset_tsupport ψ (show -x ∈ Function.support ψ from hx))
  refine ⟨B,(norm_nonneg _).trans (hB 0),⟨_,hc.measurable,fun _ => hψ.2.1 _,?_,
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) hs),?_,hs⟩,rfl⟩
  · exact fun x => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB (-x))
  · rw [integral_neg_eq_self,hψ.2.2.1]

/-- The complete mollified function is an actual kernel average. -/
lemma smooth_eq {ψ : Space d → ℝ} {B : ℝ} (κ : GeneralDensity d B)
    (he : κ.density = (fun x => ψ (-x))) (g : Space d → ℝ) (k : ℕ) :
    smooth ψ g k = fun x => kernelAvg κ g x (scale k) := by
  funext x
  unfold smooth kernelAvg
  rw [densityLaw_integral,he,← integral_neg_eq_self
    (f := fun y => ψ (-y) * g (x + scale k • y))]
  simp only [neg_neg,smul_neg,sub_eq_add_neg,mul_comm]

/-- A bounded Lipschitz function is half-Hölder, uniformly on all of space. -/
lemma half_holder {ψ : Space d → ℝ} {K : ℝ≥0} {B : ℝ} (hk : LipschitzWith K ψ)
    (hb : ∀ x, |ψ x| ≤ B) (x y : Space d) :
    |ψ x - ψ y| ≤ max (K:ℝ) (2*B) * Real.sqrt (dist x y) := by
  rcases le_total (dist x y) 1 with h | h
  · have hx : dist x y ≤ Real.sqrt (dist x y) := by
      rw [Real.le_sqrt dist_nonneg dist_nonneg]
      rw [pow_two]
      exact mul_le_of_le_one_right dist_nonneg h
    rw [← Real.dist_eq]
    exact (hk.dist_le_mul x y).trans
      (mul_le_mul (le_max_left _ _) hx dist_nonneg (K.coe_nonneg.trans (le_max_left _ _)))
  · have hx : 1 ≤ Real.sqrt (dist x y) := by simpa using Real.sqrt_le_sqrt h
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb x)
    apply (abs_sub _ _).trans
    apply (add_le_add (hb x) (hb y)).trans
    rw [← two_mul]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (K.coe_nonneg.trans (le_max_left _ _)) hx)

/-- The derivative of the mollified input on a four-mesh ball is bounded
by the signed cancellation budget, divided by the mesh volume. -/
lemma gradient_bound {ψ g : Space d → ℝ} {V A : Finset (Space d)} {N k : ℕ}
    {u : Space d → Fin (d-1) → Space d} {R β : Pieces d} {B : ℝ}
    (κ : GeneralDensity d B) (he : κ.density = (fun x => ψ (-x)))
    {K : ℝ≥0} (hK : LipschitzWith K ψ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hi : Integrable (gradient g) volume)
    (hv : DirectionSetWithNet V A u) (h : Cancellation g V N R β) (hk : k ∈ Finset.Icc 1 N)
    (p : Grid d) {c x : Space d} (hc : c ∈ closedCube (node k p) (scale k))
    (hx : x ∈ closedBall c (4 * scale k)) :
    ‖gradient (smooth ψ g k) x‖ ≤ (d:ℝ) * max B
      (max (K:ℝ) (2*B) * Real.sqrt (2*Real.sqrt d)) * ((scale k)^d)⁻¹ *
        (charge V N k p β + localMass g k p) := by
  let s := scale k
  have hs : 0 < s := scale_pos k
  let U := fun y : Space d => κ.density (s⁻¹ • (y-x))
  have hu : Function.support U ⊆ closedCube (node k p) (17 * s) := by
    intro y hy
    have hh := inverse_support hs (x := y) (c := x) (κ.supported hy)
    exact center_reach hs hc ((dist_triangle y x c).trans
      ((add_le_add hh (mem_closedBall.mp hx)).trans (by unfold s; linarith [scale_pos k])))
  have hb (y) : |ψ y| ≤ B := by
    have hn := κ.nonnegative (-y)
    have hh := κ.bounded (-y)
    rw [he] at hn hh
    change 0≤ψ (-(-y)) at hn
    change ψ (-(-y))≤B at hh
    rw [neg_neg] at hn hh
    rwa [abs_of_nonneg hn]
  have hl (y z) : |U y - U z| ≤ max (K:ℝ) (2*B) * Real.sqrt (dist y z / s) := by
    unfold U
    rw [he]
    apply (half_holder hK hb _ _).trans_eq
    rw [dist_neg_neg,inverse_distance hs]
  rw [smooth_eq κ he]
  apply (euclidean_norm_le_coord_sum _).trans
  let C := max B (max (K:ℝ) (2*B) * Real.sqrt (2*Real.sqrt d))
  let D := charge V N k p β + localMass g k p
  have bound (i : Fin d) :
      |gradient (fun z => kernelAvg κ g z s) x i| ≤ (s^d)⁻¹ * (C*D) := by
    let v := EuclideanSpace.single i (1:ℝ)
    have H := local_test hi h (unit_member hv i).1 (unit_member hv i).2 hk p
      (show Measurable U from κ.measurable_density.comp
        (by fun_prop : Measurable (fun y : Space d => s⁻¹ • (y-x))))
      (fun y => (abs_of_nonneg (κ.nonnegative _)).trans_le (κ.bounded _)) hl
      (K.coe_nonneg.trans (le_max_left _ _)) hu
    rw [coordinate_gradient_eq,(kernelAvg_hasFDerivAt κ hg hgc x s).fderiv,
      kernelAvgDerivative_density κ hg _ _ hs]
    have hfun (y : Space d) : fderiv ℝ g y v * scaledDensity κ s (y-x) =
        (s^d)⁻¹ * (inner ℝ v (gradient g y) * U y) := by
      rw [real_inner_comm,R136.bv_gradient_inner]
      unfold scaledDensity U
      ring
    change |∫ y, fderiv ℝ g y v * scaledDensity κ s (y-x)| ≤ _
    simp_rw [hfun]
    rw [integral_const_mul,abs_mul,abs_of_pos (show 0 < (s^d)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  apply (Finset.sum_le_sum (fun i _ => bound i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold C D s
  ring

/-- Every sample contributing to the diameter, including the upper endpoints,
is controlled by the same maximal average after normalization. -/
lemma diameter_bound {B ρ δ b : ℝ} {F : Set (Pair d)} [Fintype ↥F] [Nonempty ↥F]
    (P : ↥F → GeneralPair d B ρ δ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    {ψ : Space d → ℝ} (κ : GeneralDensity d b) (he : κ.density = (fun x => ψ (-x)))
    {g : Space d → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hP : ∀ J : Set ℝ, IsCompact J → J.Nonempty → ∀ y, S F J g y = generalFiniteBand P g J y)
    {N k : ℕ} {r₀ : ℝ} (hr : ∀ l ∈ Icc k N, (radii r₀ l).Nonempty)
    (c : Space d) (m : ℝ) {x : Space d} (hx : x ∈ closedBall (0:Space d) 1) :
    let t := 4 * scale k
    let G := normalizedInput c t g
    let T := max (generalKernelBallRatio d B) (generalKernelBallRatio d b)
    oscillation F r₀ N k ψ g (c + t • x) ≤
      2*T*maxReal 1 ((region d).indicator (fun y => |G y-m|)) x := by
  let s := scale k
  let t := 4 * s
  have hs : 0 < s := scale_pos k
  have ht : 0 < t := by unfold t; positivity
  let G := normalizedInput c t g
  let T := max (generalKernelBallRatio d B) (generalKernelBallRatio d b)
  let Mx := maxReal 1 ((region d).indicator (fun y => |G y-m|)) x
  have hM : 0 ≤ Mx := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := (generalKernelBallRatio_nonneg hB).trans (le_max_left _ _)
  have hc : Continuous G := (normalizedInput_contDiff hg c t).continuous
  obtain ⟨U,hU⟩ := (normalizedInput_compact hgc c ht).exists_bound_of_continuous hc
  have hu : 0 ≤ U + |m| := add_nonneg ((norm_nonneg _).trans (hU 0)) (abs_nonneg _)
  have hbound (z) (_ : z ∈ region d) : |G z - m| ≤ U + |m| :=
    (abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hU z) le_rfl)
  have hrad {r : ℝ} (hr : r ≤ 2*s) : t⁻¹*r ≤ 1/2 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ ht).mpr (by unfold t; linarith)
  have hball {r : ℝ} (hru : r ≤ 1/2) (a : Space d) (ha : dist a x ≤ r) :
      ball a (2*r) ⊆ region d := by
    intro y hy
    change dist y 0 ≤ 3
    linarith [dist_triangle y a x,dist_triangle y x 0,mem_ball.mp hy,mem_closedBall.mp hx]
  have band (J : Set ℝ) (hcJ : IsCompact J) (hn : J.Nonempty)
      (hj : ∀ r ∈ J, 0 < r ∧ r ≤ 2*s) :
      |S F J g (c+t • x) - m| ≤ T*Mx := by
    rw [hP J hcJ hn,← generalFiniteBand_normalizedInput P hρ hg.continuous hcJ hn ht c x]
    let J' := (fun r : ℝ => t⁻¹*r) '' J
    have hJ' : IsCompact J' := hcJ.image (by fun_prop)
    have hr' : ∀ r ∈ J', 0 < r ∧ r ≤ 1/2 := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨mul_pos (inv_pos.mpr ht) (hj r hr).1,hrad (hj r hr).2⟩
    apply (generalFiniteBand_local_abs_le_max P hρ hc hJ' (hn.image _)
      (show MeasurableSet (region d) from measurableSet_closedBall) m hu hbound
      (x := x) (fun _ h => (hr' _ h).1) (fun _ h => hball (hr' _ h).2)).trans
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  have sample_bound (a : ℝ) (ha : ∃ l ∈ Icc k N,
      a = S F (radii r₀ l) g (c+t • x) ∨ a = smooth ψ g l (c+t • x) ∨
      a = S F {2*scale l} g (c+t • x)) : |a - m| ≤ T*Mx := by
    obtain ⟨l,hl,hval⟩ := ha
    have hsl : scale l ≤ s := by
      unfold s scale
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl.1)
    have hrp := scale_pos l
    rcases hval with rfl | rfl | rfl
    · exact band _ (isCompact_Icc.inter isCompact_Icc) (hr l hl)
        (fun r h => ⟨hrp.trans_le h.1.1,h.1.2.trans (by linarith)⟩)
    · have heq : smooth ψ g l (c+t • x) = kernelAvg κ G x (t⁻¹ * scale l) := by
        rw [smooth_eq κ he]
        unfold kernelAvg G normalizedInput dilateInput shiftedInput
        simp only [smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,add_assoc]
      rw [heq]
      have hr' := mul_pos (inv_pos.mpr ht) hrp
      have hx' : dist x x ≤ t⁻¹ * scale l := by rw [dist_self]; exact hr'.le
      apply (kernelAvg_local_abs_le_max κ hc
        (show MeasurableSet (region d) from measurableSet_closedBall) m hu hbound
        hr' hx' (hball (hrad (by linarith)) x hx')).trans
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM
    · apply band _ isCompact_singleton (singleton_nonempty _)
      rintro r hr
      rw [mem_singleton_iff.mp hr]
      constructor <;> linarith
  change Metric.diam _ ≤ 2*T*Mx
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb
  rw [Real.dist_eq]
  have hh := sample_bound b hb
  rw [abs_sub_comm] at hh
  exact (abs_sub_le a m b).trans ((add_le_add (sample_bound a ha) hh).trans_eq (by ring))

/-- The finite strong maximal constant on the normalized unit ball, including
the factor two for taking a diameter. -/
def diameterFactor (d : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*T) * volume (closedBall (0:Space d) 1) ^
    ((potentialExponent d-1)/potentialExponent d) *
      (maximalStrongConstant d 1 (potentialExponent d))^(1/potentialExponent d)

/-- The normalized constant is finite in positive dimension. -/
lemma diameterFactor_finite (hd : 1 ≤ d) (T : ℝ) : diameterFactor d T ≠ ⊤ := by
  have hp := potentialExponent_gt_one hd
  exact (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith))
        measure_closedBall_lt_top.ne))
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith))
      ENNReal.ofReal_ne_top)).ne

/-- A measurable normalized majorant can be integrated after pulling it back.
The factor t^d cancels the potential Jacobian, leaving exactly t/s = 4. -/
lemma oscillation_transfer (c : Space d) {s C D T : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hd : 1 ≤ d) {v W : Space d → ℝ} (hm : Measurable W)
    (hW : ∀ x ∈ closedBall (0:Space d) 1, v (c + (4*s) • x) ≤ W x)
    (hh : (∫⁻ x in closedBall (0:Space d) 1, ENNReal.ofReal (W x)) ≤
      diameterFactor d T * ENNReal.ofReal (C * ((4*s) * ((4*s)^d)⁻¹ * D))) :
    (∫⁻ x in closedBall c (4*s), ENNReal.ofReal (s⁻¹ * v x)) ≤
      ENNReal.ofReal ((diameterFactor d T).toReal * (4*C) * D) := by
  let t := 4*s
  have ht : 0 < t := by unfold t; positivity
  let f := fun x : Space d => ENNReal.ofReal (s⁻¹ * W (t⁻¹ • (x-c)))
  have hfm : Measurable f := (measurable_const.mul (hm.comp
    (by fun_prop : Measurable (fun x : Space d => t⁻¹ • (x-c))))).ennreal_ofReal
  have hf : (∫⁻ x in closedBall c t, ENNReal.ofReal (s⁻¹ * v x)) ≤
      ∫⁻ x in closedBall c t, f x := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hy : t⁻¹ • (x-c) ∈ closedBall (0:Space d) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        ← dist_eq_norm,← div_eq_inv_mul,div_le_iff₀ ht,one_mul]
      exact hx
    have h := hW _ hy
    change v (c+t • (t⁻¹ • (x-c))) ≤ _ at h
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul,show c+(x-c)=x by abel] at h
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s⁻¹))
  apply hf.trans
  rw [affineLIntegral_closedBall c ht hfm]
  have he (x) : f (c + t • x) = ENNReal.ofReal s⁻¹ * ENNReal.ofReal (W x) := by
    unfold f
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (mul_le_mul_right hh _) _).trans_eq
  rw [← ENNReal.ofReal_toReal (diameterFactor_finite hd T)]
  simp only [ENNReal.toReal_ofReal (show 0 ≤ (diameterFactor d T).toReal from ENNReal.toReal_nonneg)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
    ← ENNReal.ofReal_mul (pow_nonneg ht.le _)]
  congr 1
  change t^d * (s⁻¹ * ((diameterFactor d T).toReal * (C * (t * (t^d)⁻¹ * D)))) = _
  field_simp [ht.ne',hs.ne']
  unfold t
  ring

/-- Transfer the derivative duality estimate to the sample diameter on the
physical ball. The maximal majorant is measurable independently of the diameter. -/
lemma ball_oscillation (hd : 1 ≤ d) {B ρ δ b C : ℝ}
    {F : Set (Pair d)} [Fintype ↥F] [Nonempty ↥F]
    (P : ↥F → GeneralPair d B ρ δ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    {ψ : Space d → ℝ} (κ : GeneralDensity d b) (he : κ.density = (fun x => ψ (-x)))
    {g : Space d → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hP : ∀ J : Set ℝ, IsCompact J → J.Nonempty → ∀ y, S F J g y = generalFiniteBand P g J y)
    {N k : ℕ} {r₀ : ℝ} (hr : ∀ l ∈ Icc k N, (radii r₀ l).Nonempty)
    (c : Space d) {D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hpot : ∃ m : ℝ, realMomentNorm (volume.restrict (region d)) (potentialExponent d)
      (fun x => normalizedInput c (4*scale k) g x - m) ≤
      ENNReal.ofReal (C * ((4*scale k)*((4*scale k)^d)⁻¹*D))) :
    (∫⁻ x in closedBall c (4*scale k),
      ENNReal.ofReal ((scale k)⁻¹ * oscillation F r₀ N k ψ g x)) ≤
      ENNReal.ofReal ((diameterFactor d (max (generalKernelBallRatio d B)
        (generalKernelBallRatio d b))).toReal * (4*C) * D) := by
  obtain ⟨m,hpot⟩ := hpot
  let G := normalizedInput c (4*scale k) g
  let T := max (generalKernelBallRatio d B) (generalKernelBallRatio d b)
  let f := (region d).indicator (fun y => |G y - m|)
  let W := fun x => 2*T*maxReal 1 f x
  have hG : Continuous G := (normalizedInput_contDiff hg c _).continuous
  have hT : 0 ≤ T := (generalKernelBallRatio_nonneg hB).trans (le_max_left _ _)
  have hI : Integrable f volume := by
    unfold f region
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hm : Measurable W := measurable_const.mul
    (show Measurable (maxReal 1 f) from (R136.posMax_measurable zero_le_one _).ennreal_toReal)
  apply oscillation_transfer c (scale_pos k) hC hD hd hm
    (fun _ hx => diameter_bound P hρ hB κ he hg hgc hP hr c m hx)
  exact potential_to_maximal_oscillation (Q := closedBall (0:Space d) 1) (U := region d)
    (v := W) measurableSet_closedBall measurableSet_closedBall hG.measurable m hI
    zero_le_one (potentialExponent_gt_one hd) (show 0 ≤ 2*T by positivity)
    (fun _ _ => le_rfl) _ hpot

/-- Combine a uniform gradient estimate and the oscillation integral on a ball.
Haar scaling cancels the inverse volume in the gradient estimate. -/
lemma ball_sum (c : Space d) {s D C A : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hA : 0 ≤ A) {f v : Space d → ℝ} (hf : ∀ x, 0 ≤ f x) (hv : ∀ x, 0 ≤ v x)
    (hfb : ∀ x ∈ closedBall c (4*s), f x ≤ A*(s^d)⁻¹*D)
    (hvb : (∫⁻ x in closedBall c (4*s), ENNReal.ofReal (v x)) ≤ ENNReal.ofReal (C*D)) :
    (∫⁻ x in closedBall c (4*s), ENNReal.ofReal (f x + v x)) ≤
      ENNReal.ofReal ((A*4^d * (volume (closedBall (0:Space d) 1)).toReal + C)*D) := by
  let U := closedBall c (4*s)
  let Q := closedBall (0:Space d) 1
  have ht : 0 < 4*s := by positivity
  have hh : (∫⁻ x in U, ENNReal.ofReal (f x + v x)) ≤
      ∫⁻ x in U, ENNReal.ofReal (A*(s^d)⁻¹*D) + ENNReal.ofReal (v x) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_closedBall)] with x hx
    rw [ENNReal.ofReal_add (hf x) (hv x)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hfb x hx)) le_rfl
  apply hh.trans
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
  have he : ENNReal.ofReal (A*(s^d)⁻¹*D) * volume U =
      ENNReal.ofReal (A*4^d * (volume Q).toReal * D) := by
    have hQ : volume Q ≠ ⊤ := measure_closedBall_lt_top.ne
    have hu : volume U = ENNReal.ofReal ((4*s)^d) * volume Q := by
      have H := Measure.addHaar_closedBall_mul_of_pos (volume : Measure (Space d)) c ht 1
      rw [mul_one,finrank_euclideanSpace_fin] at H
      exact H
    rw [hu,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ A*(s^d)⁻¹*D)]
    have hs' : A*(s^d)⁻¹*D*(4*s)^d = A*4^d*D := by
      rw [mul_pow]; field_simp [hs.ne']
    rw [hs',mul_right_comm (A*4^d) (volume Q).toReal,
      ENNReal.ofReal_mul (by positivity : 0 ≤ A*4^d*D),ENNReal.ofReal_toReal hQ]
  rw [he,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl hvb

/-- A dimension-dependent family of four-mesh balls covers the half-open
grid cell. Every chosen center remains in the one-mesh cube. -/
lemma cell_cover (d : ℕ) [Nonempty (Fin d)] :
    ∃ Z : Finset (Space d), ∀ k : ℕ, ∀ p : Grid d,
      (∀ z ∈ Z, node k p + scale k • z ∈ closedCube (node k p) (scale k)) ∧
      cell k p ⊆ ⋃ z : ↥Z, closedBall (node k p + scale k • z.val) (4 * scale k) := by
  obtain ⟨A,hA,hfin,hcov⟩ := finite_cover_balls_of_compact
    (closedCube_isCompact (0:Space d) zero_le_one) zero_lt_one
  refine ⟨hfin.toFinset,?_⟩
  intro k p
  have hs := scale_pos k
  constructor
  · intro z hz i
    have hh : |z i| ≤ 1 := by simpa using hA (hfin.mem_toFinset.mp hz) i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left,
      abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hh
  · intro x hx
    let y := (scale k)⁻¹ • (x-node k p)
    have hy : y ∈ closedCube (0:Space d) 1 := by
      intro i
      simp only [y,PiLp.smul_apply,PiLp.sub_apply,PiLp.zero_apply,sub_zero,smul_eq_mul,
        abs_mul,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul]
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul,abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
      linarith [(hx i).2]
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov hy)
    refine mem_iUnion.mpr ⟨⟨z,hfin.mem_toFinset.mpr hz⟩,?_⟩
    have he : x - (node k p + scale k • z) = scale k • (y-z) := by
      simp only [y,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
      abel
    change x ∈ closedBall (node k p + scale k • z) _
    rw [mem_closedBall,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hs.le,← dist_eq_norm]
    exact (mul_le_of_le_one_right hs.le (mem_ball.mp hyz).le).trans (by linarith)

/-- Summing a uniform integral estimate over a finite cover is valid without
disjointness. The real integral is bounded through its extended norm. -/
lemma integrate_cover {Z : Finset (Space d)} {U : Set (Space d)} {Q : ↥Z → Set (Space d)}
    (hU : U ⊆ ⋃ z, Q z) {f : Space d → ℝ} (hf : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C) (hQ : ∀ z, (∫⁻ x in Q z, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C) :
    (∫ x in U, f x) ≤ (Z.card:ℝ)*C := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (Z.card:ℝ)*C)).mp
  rw [ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm f).trans
  simp_rw [← ofReal_norm,Real.norm_of_nonneg (hf _)]
  apply (lintegral_mono_set hU).trans
  apply (lintegral_iUnion_le Q _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun z _ => hQ z)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

end PTZ.R132.LocalCharge
