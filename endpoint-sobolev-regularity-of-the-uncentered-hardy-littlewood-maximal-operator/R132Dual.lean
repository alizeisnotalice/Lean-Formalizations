module

public import Mathlib
public import R132Cancellation
public import R17.GeneralGridOscillation

@[expose] public section
noncomputable section
open MeasureTheory Metric Filter Set R17
open scoped Topology ENNReal NNReal Classical
namespace PTZ.R132.LocalCharge
variable {d : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3800000

/-- A measurable scalar kernel with bounded p-th moment belongs to Lᵖ and
its real moment is bounded by the real representative of that budget. -/
lemma moment_real {μ : Measure (Space d)} {f : Space d → ℝ} {p : ℝ} (hp : 0 < p)
    (hm : Measurable f) {U : ℝ≥0∞} (hu : U ≠ ⊤)
    (h : (∫⁻ x, ENNReal.ofReal (|f x|^p) ∂μ) ≤ U) :
    MemLp f (ENNReal.ofReal p) μ ∧ (∫ x, ‖f x‖ ^ p ∂μ) ≤ U.toReal := by
  have hi : Integrable (fun x => ‖f x‖ ^ p) μ := by
    refine ⟨(hm.norm.pow_const p).aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs]
    exact h.trans_lt (lt_top_iff_ne_top.mpr hu)
  refine ⟨(integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal hp.le]),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _) hi.1]
  simp_rw [Real.norm_eq_abs]
  exact ENNReal.toReal_mono hu h

/-- The dual test of a bounded scalar function realizes its exact p-th
moment and has the corresponding conjugate moment. -/
lemma moment_dual {μ : Measure (Space d)} [IsFiniteMeasure μ]
    {f : Space d → ℝ} (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    {p q : ℝ} (hp : 1 < p) (hq : p.HolderConjugate q) :
    ∃ w : Space d → ℝ, Measurable w ∧ (∃ B, ∀ x, ‖w x‖ ≤ B) ∧
      MemLp w (ENNReal.ofReal q) μ ∧
      (∀ x, f x * w x = |f x| ^ p) ∧ (∀ x, ‖w x‖ ^ q = |f x| ^ p) := by
  let t := fun x => |f x|^(p-1)
  let w := fun x => if 0 ≤ f x then t x else -t x
  have ht : Measurable t := hf.abs.pow_const _
  have hw : Measurable w := Measurable.ite (measurableSet_le measurable_const hf) ht ht.neg
  have hn (x) : ‖w x‖ = t x := by
    have h0 : 0 ≤ t x := Real.rpow_nonneg (abs_nonneg _) _
    unfold w
    split <;> simp [Real.norm_of_nonneg h0]
  have hu (x) : ‖w x‖ ≤ A ^ (p-1) := by
    rw [hn]
    exact Real.rpow_le_rpow (abs_nonneg _) (hb x) (by linarith)
  refine ⟨w,hw,⟨_,hu⟩,MemLp.of_bound hw.aestronglyMeasurable _ (Eventually.of_forall hu),?_,?_⟩
  · intro x
    have he : f x * w x = t x * |f x| := by
      unfold w
      split_ifs with h
      · rw [abs_of_nonneg h,mul_comm]
      · rw [abs_of_neg (not_le.mp h)]; ring
    rw [he]
    have hh : p-1+1=p := by ring
    by_cases hz : f x = 0
    · simp [hz,Real.zero_rpow (show p ≠ 0 by linarith)]
    exact (Real.rpow_add_one (abs_ne_zero.mpr hz) (p-1)).symm.trans (by rw [hh])
  · intro x
    rw [hn,show t x = |f x|^(p-1) from rfl,← Real.rpow_mul (abs_nonneg _),
      show (p-1)*q=p by rw [hq.conjugate_eq]; field_simp [show p-1 ≠ 0 by linarith]]

/-- Convert a dual pairing estimate into the critical potential norm, including
the zero-moment case where cancellation of a positive factor is unavailable. -/
lemma moment_finish {μ : Measure (Space d)} [IsFiniteMeasure μ] {p q U : ℝ}
    (hp : 1 < p) (hq : p.HolderConjugate q) (hU : 0 ≤ U)
    {f : Space d → ℝ} (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (h : (∫ x, |f x| ^ p ∂μ) ≤ U * (∫ x, |f x| ^ p ∂μ) ^ (1/q)) :
    realMomentNorm μ p f ≤ ENNReal.ofReal U := by
  have hp0 := hq.pos
  have hm : MemLp f (ENNReal.ofReal p) μ := MemLp.of_bound hf.aestronglyMeasurable A
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hi : Integrable (fun x => |f x| ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le,Real.norm_eq_abs] using hm.integrable_norm_rpow'
  let a := ∫ x, |f x| ^ p ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have he : 1/p+1/q = 1 := by simpa [one_div] using (Real.holderConjugate_iff.mp hq).2
  have hle : a ^ (1/p) ≤ U := by
    rcases ha.eq_or_lt with hz|hpos
    · rw [← hz,Real.zero_rpow (by positivity : (1:ℝ)/p ≠ 0)]
      exact hU
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (1/q))).mp
    rw [← Real.rpow_add hpos,he,Real.rpow_one]
    exact h
  unfold realMomentNorm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _)]
  change ENNReal.ofReal a ^ (1/p) ≤ ENNReal.ofReal U
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- The normalized receiver and its restricted volume. -/
def region (d : ℕ) := closedBall (0 : Space d) 3

/-- The coordinate kernel after integrating in the receiver variable. -/
def dualKernel (ψ w : Space d → ℝ) (i : Fin d) (y : Space d) :=
  ∫ x in region d, potentialCoord ψ i x y * w x

/-- The dual kernel inherits the square-root modulus of the Lᵖ kernel.
Its integrals are ordinary scalar integrals over the receiver ball. -/
lemma kernel_control (hd : 1 ≤ d) {ψ w : Space d → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hB : 0 ≤ B)
    (hS : Function.support ψ ⊆ region d) (hb : ∀ x, |ψ x| ≤ B)
    {q : ℝ} (hq : (potentialExponent d).HolderConjugate q)
    (hw : Measurable w) (hw' : MemLp w (ENNReal.ofReal q) (volume.restrict (region d)))
    {W : ℝ} (hW : ∀ x, ‖w x‖ ≤ W) (i : Fin d) :
    let p := potentialExponent d
    let U := region d
    let D := (∫ x in U, ‖w x‖ ^ q) ^ (1/q)
    let A := (potentialSizeMomentConstant d B 3).toReal ^ (1/p)
    let C := (potentialMomentConstant d B L 3).toReal ^ (1/p)
    Measurable (dualKernel ψ w i) ∧ Function.support (dualKernel ψ w i) ⊆ U ∧
    (∀ y, Integrable (fun x => potentialCoord ψ i x y * w x) (volume.restrict U)) ∧
    (∀ y, (∫ x in U, ‖potentialCoord ψ i x y * w x‖) ≤ A * D) ∧
    ∀ y z, |dualKernel ψ w i y - dualKernel ψ w i z| ≤ C * D * Real.sqrt (dist y z) := by
  intro p U D A C
  let μ : Measure (Space d) := volume.restrict U
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ U region
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  let K (y x : Space d) := potentialCoord ψ i x y
  have hp : 0 < p := hq.pos
  have hD : 0 ≤ D := by unfold D; positivity
  have hs : tsupport ψ ⊆ closedBall 0 3 := closure_minimal hS isClosed_closedBall
  have hψm := hψ.continuous.measurable
  have hm (y) : Measurable (K y) := (potentialCoord_measurable hψm i).comp
    (measurable_id.prodMk measurable_const)
  have hzero (y) (hy : y ∉ U) : ∀ᵐ x ∂μ, K y x = 0 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_closedBall)] with x hx
    unfold K potentialCoord
    simp only [potentialKernel_support (convex_closedBall _ _) hS hx hy,PiLp.zero_apply]
  have hsize (y) : MemLp (K y) (ENNReal.ofReal p) μ ∧
      (∫ x, ‖K y x‖ ^ p ∂μ) ≤ (potentialSizeMomentConstant d B 3).toReal := by
    apply moment_real hp (hm y)
    · unfold potentialSizeMomentConstant
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top)).ne
    by_cases hy : y ∈ U
    · refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_abs_le ψ i x y) hp.le))).trans ?_
      exact potentialKernel_size_moment hψm hB (by norm_num : (0:ℝ)<3) hs hb hd
        (by simpa [U,region] using hy)
    · apply le_trans (b := 0) _ bot_le
      apply le_of_eq
      rw [← lintegral_zero (μ := μ)]
      apply lintegral_congr_ae
      filter_upwards [hzero y hy] with x hx
      simp [hx,Real.zero_rpow hp.ne']
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (potentialExponent_gt_one hd).le
  have hi (y) : Integrable (fun x => K y x * w x) μ :=
    ((hsize y).1.integrable hp1).mul_bdd hw.aestronglyMeasurable (Eventually.of_forall hW)
  refine ⟨?_,?_,hi,?_,?_⟩
  · exact (((potentialCoord_measurable hψm i).mul
      (hw.comp measurable_fst)).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  · intro y hy
    by_contra hy'
    apply hy
    apply integral_eq_zero_of_ae
    filter_upwards [hzero y hy'] with x hx
    exact mul_eq_zero_of_left hx _
  · intro y
    simp_rw [norm_mul]
    exact (integral_mul_norm_le_Lp_mul_Lq hq (hsize y).1 hw').trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hsize y).2
        (by positivity)) hD)
  · intro y z
    let f := fun x => K y x - K z x
    let P := potentialMomentConstant d B L 3
    have hP : P ≠ ⊤ := (potentialMomentConstant_finite d B L 3).ne
    have hdiff := moment_real (μ := μ) hp (show Measurable f from (hm y).sub (hm z))
      (ENNReal.mul_ne_top hP (ENNReal.ofReal_ne_top (r := ‖y-z‖^(p/2))))
      ((lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
        (potentialCoord_sub_abs_le ψ i x y z) hp.le))).trans
        (potentialKernel_difference_moment hψ hB (by norm_num : (0:ℝ)<3) hs hb hd y z))
    unfold dualKernel
    rw [← integral_sub (hi y) (hi z),← Real.norm_eq_abs]
    simp_rw [← sub_mul]
    apply (norm_integral_le_integral_norm _).trans
    simp_rw [norm_mul]
    apply (integral_mul_norm_le_Lp_mul_Lq hq hdiff.1 hw').trans
    have hh := hdiff.2
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hh
      (by positivity : 0 ≤ 1/p)) hD).trans_eq
    rw [Real.mul_rpow ENNReal.toReal_nonneg (by positivity),← Real.rpow_mul (norm_nonneg _),
      show p/2*(1/p) = 1/2 by field_simp,← Real.sqrt_eq_rpow,dist_eq_norm]
    unfold C P
    ring

/-- Fubini is applied only to Lebesgue integrals of the smooth derivative
and the dual test. No trace of the singular kernel on an atom is required. -/
lemma dual_identity {G ψ w : Space d → ℝ} (hg : ContDiff ℝ 1 G)
    (hgc : HasCompactSupport G) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hnorm : ∫ z, ψ z = 1) (hw : Measurable w)
    (hi : ∀ i y, Integrable (fun x => potentialCoord ψ i x y * w x)
      (volume.restrict (region d))) {D : ℝ}
    (hb : ∀ i y, (∫ x in region d, ‖potentialCoord ψ i x y * w x‖) ≤ D) :
    (∫ x in region d, (G x - (∫ z, ψ z * G z)) * w x) =
      ∑ i : Fin d, ∫ y, fderiv ℝ G y (EuclideanSpace.single i 1) * dualKernel ψ w i y := by
  let μ := (volume : Measure (Space d)).restrict (region d)
  let f := fun i y => fderiv ℝ G y (EuclideanSpace.single i 1)
  let H := fun i (x y : Space d) => potentialCoord ψ i x y * w x * f i y
  have hI (i : Fin d) : Integrable (Function.uncurry (H i)) (μ.prod volume) := by
    have hfm : Measurable (f i) :=
      ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    have hm : Measurable (Function.uncurry (H i)) := ((potentialCoord_measurable hψ.measurable i).mul
      (hw.comp measurable_fst)).mul (hfm.comp measurable_snd)
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => ?_),?_⟩
    · change Integrable (fun x => potentialCoord ψ i x y * w x * f i y) μ
      exact (hi i y).mul_const _
    · apply ((scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)).norm.const_mul D).mono'
        (hm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
      filter_upwards with y
      change ‖∫ x, ‖potentialCoord ψ i x y * w x * f i y‖ ∂μ‖ ≤ D * ‖f i y‖
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [norm_mul (potentialCoord ψ i _ y * _) (f i y)]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hb i y) (norm_nonneg _)
  have he : (∫ x in region d, (G x - (∫ z, ψ z * G z)) * w x) =
      ∫ x, ∑ i, ∫ y, H i x y ∂volume ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i => (hI i).prod_right_ae)] with x hx
    rw [potential_representation hg hgc hψ hψc hnorm,← integral_mul_const,
      ← integral_finsetSum (f:=fun i y=>H i x y) _ (fun i _ => hx i)]
    apply integral_congr_ae
    filter_upwards with y
    rw [derivative_coordinate_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold H f potentialCoord
    ring
  rw [he,integral_finsetSum (f:=fun i x=>∫y,H i x y ∂volume) _ (fun i _ => (hI i).integral_prod_left)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_integral_swap (f := H i) (hI i)]
  apply integral_congr_ae
  filter_upwards with y
  unfold H
  rw [integral_mul_const,mul_comm]
  rfl

/-- A local derivative bound tested only on half-Hölder functions suffices
to bound the potential norm on the ball of radius three. -/
lemma dual_potential (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Space d → ℝ), ContDiff ℝ 1 G → HasCompactSupport G →
      ∀ D : ℝ, 0 ≤ D →
      (∀ (i : Fin d) (T : Space d → ℝ) (A L : ℝ), Measurable T →
        Function.support T ⊆ region d → (∀ y, |T y| ≤ A) →
        (∀ y z, |T y - T z| ≤ L * Real.sqrt (dist y z)) → 0 ≤ L →
        |∫ y, fderiv ℝ G y (EuclideanSpace.single i 1) * T y| ≤
          max A (L * Real.sqrt (2 * Real.sqrt d)) * D) →
      ∃ m : ℝ, realMomentNorm (volume.restrict (region d)) (potentialExponent d)
        (fun x => G x - m) ≤ ENNReal.ofReal (C * D) := by
  let p := potentialExponent d
  let q := Real.conjExponent p
  have hp : 1 < p := potentialExponent_gt_one hd
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let ψ := normalizedBump (d := d) 1
  let b := bumpNormConstant d 1
  let K : ℝ≥0 := ⟨b,inv_nonneg.mpr (rawBump_integral_pos (d := d) one_pos).le⟩
  let A := (potentialSizeMomentConstant d b 3).toReal ^ (1/p)
  let L := (potentialMomentConstant d b K 3).toReal ^ (1/p)
  let C := max A (L * Real.sqrt (2 * Real.sqrt d))
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 ≤ C := (mul_nonneg hL (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  refine ⟨(d:ℝ) * C,by positivity,?_⟩
  intro G hg hgc D hD ht
  let m := ∫ z, ψ z * G z
  let F := fun x => G x - m
  let μ := (volume : Measure (Space d)).restrict (region d)
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ region
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  obtain ⟨U,hU⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hF : Measurable F := hg.continuous.measurable.sub measurable_const
  have hFb (x) : |F x| ≤ U + |m| := (abs_sub _ _).trans
    (add_le_add (by simpa only [Real.norm_eq_abs] using hU x) le_rfl)
  obtain ⟨w,hw,⟨W,hW⟩,hw',hfw,hwp⟩ := moment_dual (μ := μ) hF hFb hp hq
  let E := (∫ x, ‖w x‖ ^ q ∂μ) ^ (1/q)
  have hE : 0 ≤ E := by unfold E; positivity
  have hψ := normalizedBump_properties (d := d) one_pos
  have hlip : LipschitzWith K ψ := normalizedBump_uniform_lipschitz one_pos
  have hb (z) : |ψ z| ≤ b := by
    simpa [ψ,b,Real.norm_eq_abs] using normalizedBump_uniform_bound one_pos z
  have hs : Function.support ψ ⊆ region d := hψ.2.2.2.2.1.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have H (i : Fin d) := kernel_control hd hlip K.coe_nonneg hs hb hq hw hw' hW i
  have hdual := dual_identity hg hgc hlip.continuous hψ.2.2.2.1 hψ.2.2.1 hw
    (fun i => (H i).2.2.1) (D := A*E) (fun i => (H i).2.2.2.1)
  refine ⟨m,moment_finish (μ := μ) hp hq (by positivity) hF hFb ?_⟩
  have he : (∫ x, |F x| ^ p ∂μ) ^ (1/q) = E := by unfold E; simp_rw [hwp]
  rw [he]
  have he' : (∫ x, |F x| ^ p ∂μ) = ∫ x, F x * w x ∂μ := by simp_rw [hfw]
  rw [he']
  apply hdual.le.trans
  have hbound (i : Fin d) :
      (∫ y, fderiv ℝ G y (EuclideanSpace.single i 1) * dualKernel ψ w i y) ≤ C*E*D := by
    have hT (y) : |dualKernel ψ w i y| ≤ A*E := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans ((H i).2.2.2.1 y)
    apply (le_abs_self _).trans
    apply (ht i _ _ _ (H i).1 (H i).2.1 hT (H i).2.2.2.2 (mul_nonneg hL hE)).trans_eq
    change max (A*E) ((L*E)*Real.sqrt (2*Real.sqrt d))*D = C*E*D
    unfold C
    rw [mul_right_comm L E,← max_mul_of_nonneg _ _ hE]
  apply (Finset.sum_le_sum (fun i _ => hbound i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end PTZ.R132.LocalCharge
