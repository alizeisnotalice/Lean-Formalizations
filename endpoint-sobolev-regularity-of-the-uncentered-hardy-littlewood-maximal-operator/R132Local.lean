module

public import Mathlib
public import R132Signed
public import R132Sweep
public import R17.CubeGeometryLocal
public import R136.BVLipschitzPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter R17
open scoped Topology ContDiff ENNReal NNReal Classical
namespace PTZ.R132
variable {n : ℕ}
set_option maxHeartbeats 3600000

/-- The supplied frame gives a basis with precisely the required test vectors,
apart from the two redundant values zero and twice the axial vector. -/
lemma frame_basis {v : Space (n+1)} {u : Fin n → Space (n+1)} (hf : Frame v u) :
    ∃ e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)), e 0 = v ∧
      ∀ j : ConeIndex (n+1), coneVec e 0 j = 0 ∨ coneVec e 0 j = v + v ∨
        coneVec e 0 j ∈ directions v u := by
  let b : Fin (n+1) → Space (n+1) := Fin.cons v u
  have ho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [b,real_inner_self_eq_norm_sq,hf.1]
    · simp [b,hf.2.1]
      intro h
      have H := congrArg Fin.val h
      simp at H
    · rw [real_inner_comm]
      simp [b,hf.2.1]
    · simp [b,hf.2.2]
  let e := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [finrank_euclideanSpace_fin])).ge
  have he : ⇑e = b := OrthonormalBasis.coe_mk _ _
  refine ⟨e,by rw [he]; simp [b],?_⟩
  rintro (_|⟨i,a⟩)
  · right; right
    simp [coneVec,he,b,directions]
  · cases i using Fin.cases with
    | zero => cases a <;> simp [coneVec,he,b]
    | succ i =>
      right; right
      cases a
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [coneVec,he,b]⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [coneVec,he,b]⟩))

/-- The total list charge is nonnegative, including when all the lists are empty. -/
lemma errorSum_nonneg {d : ℕ} (V : Finset (Space d)) (l : Space d → List (ℝ × Signed d)) :
    0 ≤ errorSum V l := by
  apply Finset.sum_nonneg
  intro v _
  apply List.sum_nonneg
  intro y hy
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

/-- Pair a normalized swept kernel with the original measures after pulling it
back to the physical coordinates. The Jacobian is the one for a derivative. -/
lemma scaled_test {s B L : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hL : 0 ≤ L)
    {g : Space (n+1) → ℝ} (hi : Integrable (gradient g) volume)
    {Ω : Set (Space (n+1))} {v : Space (n+1)} {l : List (ℝ × Signed (n+1))}
    (h : Decomposes g v Ω s l) {T : Space (n+1) → ℝ} (hm : Measurable T)
    (hn : ∀ y, 0 ≤ T y) (hb : ∀ y, |T y| ≤ B*2)
    (hc : ∀ y z, |T y - T z| ≤ B*L*Real.sqrt (dist y z))
    (hS : ∀ x, T x ≠ 0 → s • x ∈ Ω) :
    -((s*(s^(n+1))⁻¹) * (B * max 2 (L * Real.sqrt (2 * Real.sqrt (n+1:ℕ))) *
      (l.map (fun e => Real.sqrt e.1 * e.2.variation.real univ)).sum)) ≤
        ∫ y, fderiv ℝ (dilateInput s g) y v * T y := by
  let U : Space (n+1) → ℝ := fun x => T (s⁻¹ • x)
  have hU : Function.support U ⊆ Ω := by
    intro x hx
    simpa [smul_smul,hs.ne'] using hS (s⁻¹ • x) hx
  have hu (x y) : |U x - U y| ≤ B*L * Real.sqrt (dist x y / s) := by
    have hh : dist (s⁻¹ • x) (s⁻¹ • y) = dist x y / s := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        ← dist_eq_norm,div_eq_inv_mul]
    exact (hc _ _).trans_eq (by rw [hh])
  have H := decomposition_test hs (hi.const_inner v) h
    (show Measurable U from hm.comp (by fun_prop : Measurable (fun x : Space (n+1) => s⁻¹ • x)))
    (fun _ => hn _) (fun _ => hb _) hu (mul_nonneg hB hL) hU
  rw [mul_assoc B L,← mul_max_of_nonneg _ _ hB] at H
  let f := fun x => inner ℝ v (gradient g x) * U x
  have he (y : Space (n+1)) : fderiv ℝ (dilateInput s g) y v * T y = s * f (s • y) := by
    unfold f U
    rw [fderiv_dilate hs.ne',smul_apply,smul_eq_mul,real_inner_comm,
      R136.bv_gradient_inner,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,mul_assoc]
  simp_rw [he]
  rw [integral_dilateDensity f hs,← mul_neg]
  exact mul_le_mul_of_nonneg_left H (by positivity)

/-- Finite covering of a unit cube. Scaling the same centers by any s puts
their seven-balls within the prescribed 21-fold open cube. -/
lemma cube_cover (d : ℕ) [Nonempty (Fin d)] :
    ∃ Z : Finset (Space d), ∀ (z : Space d) (s : ℝ), 0 < s →
      (∀ x ∈ cube z s, ∃ p ∈ Z, x ∈ closedBall (z + s • p) s) ∧
      ∀ p ∈ Z, closedBall (z + s • p) (s*(1+6)) ⊆ cube z (21*s) := by
  obtain ⟨A,hA,hfin,hcov⟩ := finite_cover_balls_of_compact
    (closedCube_isCompact (0:Space d) (show 0 ≤ (1:ℝ)/2 by norm_num)) zero_lt_one
  refine ⟨hfin.toFinset,?_⟩
  intro z s hs
  constructor
  · intro x hx
    let y := s⁻¹ • (x-z)
    have hy : y ∈ closedCube (0:Space d) (1/2) := by
      intro i
      simp only [y,PiLp.smul_apply,PiLp.sub_apply,PiLp.zero_apply,sub_zero,smul_eq_mul,
        abs_mul,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul]
      have h : |x i-z i| / s ≤ (1:ℝ)/2 := (div_le_iff₀ hs).mpr (by linarith [hx i])
      rw [abs_div,abs_of_pos hs]
      exact h
    obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp (hcov hy)
    refine ⟨p,hfin.mem_toFinset.mpr hp,?_⟩
    have he : x - (z + s • p) = s • (y-p) := by
      simp only [y,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
      abel
    rw [mem_closedBall,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hs.le,← dist_eq_norm]
    exact mul_le_of_le_one_right hs.le (mem_ball.mp hyp).le
  · intro p hp x hx i
    have hp' : |p i| ≤ 1/2 := by simpa using hA (hfin.mem_toFinset.mp hp) i
    have hb : |x i - (z + s • p) i| ≤ s*(1+6) := by
      have hh := PiLp.norm_apply_le (x-(z + s • p)) i
      have H := hh.trans (show ‖x-(z + s • p)‖ ≤ s*(1+6) by rw [← dist_eq_norm]; exact hx)
      simpa only [PiLp.sub_apply,Real.norm_eq_abs] using H
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hb
    rw [abs_le] at hp' hb
    rw [abs_lt]
    constructor <;> nlinarith

/-- Integrate the pointwise bound by the sum of indicators of the covering
balls intersected with the same gradient cone. No disjointness is required. -/
lemma cone_cover {Z : Finset (Space (n+1))} {z v : Space (n+1)} {s γ : ℝ}
    {G : Space (n+1) → ℝ} (hG : Integrable (gradient G) volume)
    (hcover : ∀ x ∈ cube z s, ∃ p ∈ Z, x ∈ closedBall (z + s • p) s) :
    (∫ x in cube z s ∩ {x | inner ℝ v (gradient G x) ≤ γ * ‖gradient G x‖},
      ‖gradient G x‖) ≤
      ∑ p ∈ Z, ∫ x in reverseConeSet G (z + s • p) v s γ, ‖gradient G x‖ := by
  let f := fun x => ‖gradient G x‖
  let A := cube z s ∩ {x | inner ℝ v (gradient G x) ≤ γ * f x}
  let D (p : Space (n+1)) := reverseConeSet G (z + s • p) v s γ
  have hm (p) : MeasurableSet (D p) := reverseConeSet_measurable _ _ _ _ _
  have ha : MeasurableSet A := (openCube_measurable z (s/2)).inter
    (measurableSet_le (measurable_const.inner (R136.bv_gradient_measurable G))
      (measurable_const.mul (R136.bv_gradient_measurable G).norm))
  have hle (x : Space (n+1)) : A.indicator f x ≤ ∑ p ∈ Z, (D p).indicator f x := by
    have hpos (p) (_ : p ∈ Z) : 0 ≤ (D p).indicator f x :=
      indicator_nonneg (fun _ _ => norm_nonneg _) x
    by_cases hx : x ∈ A
    · obtain ⟨p,hp,hb⟩ := hcover x hx.1
      have h := Finset.single_le_sum hpos hp
      rw [indicator_of_mem (show x ∈ D p from ⟨hb,hx.2⟩)] at h
      rw [indicator_of_mem hx]
      exact h
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg hpos
  have hi (p) (_ : p ∈ Z) : Integrable ((D p).indicator f) volume := hG.norm.indicator (hm p)
  have h := integral_mono (hG.norm.indicator ha) (integrable_finsetSum Z hi) hle
  rw [integral_indicator ha,integral_finsetSum Z hi] at h
  simp_rw [integral_indicator (hm _)] at h
  exact h

/-- The estimate on each physical ball uses only the decomposition in the
surrounding 21-fold cube and has a uniform coefficient multiplying B. -/
lemma single_ball (hd : 2 ≤ n+1) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ}, 0 ≤ B → ∀ {I : Type} [Fintype I] [Nonempty I]
      [DecidableEq I] (F : I → GeneralPair (n+1) B ρ δ) (s : ℝ), 0 < s →
      ∀ (J : Set ℝ), IsCompact J → J.Nonempty → J ⊆ Icc s (2*s) →
      ∀ (g : Space (n+1) → ℝ), Test g → ∀ a z v : Space (n+1),
      ∀ (u : Fin n → Space (n+1)) (l : Space (n+1) → List (ℝ × Signed (n+1))),
      Frame v u → (∀ w ∈ directions v u, Decomposes g w (cube z (21*s)) s (l w)) →
      closedBall a (s*(1+6)) ⊆ cube z (21*s) →
      (∫ x in reverseConeSet (generalFiniteBand F g J) a v s (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖) ≤ C * B * errorSum (directions v u) l := by
  obtain ⟨L,C,hL,hC,H⟩ := sweep_energy hd hρ hδ
  let A := max 2 (L * Real.sqrt (2 * Real.sqrt (n+1:ℕ)))
  have hA : 0 ≤ A := (show (0:ℝ) ≤ 2 by norm_num).trans (le_max_left _ _)
  refine ⟨C * 2 * A,by positivity,?_⟩
  intro B hB I _ _ _ F s hs J hJ hJn hJsub g hg a z v u l hv hl hsub
  obtain ⟨e,he,hdir⟩ := frame_basis hv
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by norm_num)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg.2 hg1 one_ne_zero
  have hi := R136.bv_gradient_compact_integrable hK hg.2
  let J' := (fun r : ℝ => r/s) '' J
  let a' := s⁻¹ • a
  have hj : IsCompact J' := hJ.image (continuous_id.div_const s)
  have hjn : J'.Nonempty := hJn.image _
  have hjp : J' ⊆ Icc 1 2 := by
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨(le_div_iff₀ hs).mpr (by simpa using (hJsub hr).1),
      (div_le_iff₀ hs).mpr (hJsub hr).2⟩
  let D := errorSum (directions v u) l
  let b := s*(s^(n+1))⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hD : 0 ≤ D := errorSum_nonneg _ _
  let M := b * (B * A * D)
  have hM : 0 ≤ M := by unfold M; positivity
  have H' := H hB F (dilateInput s g) (dilateInput_contDiff hg1 s)
    (dilateInput_compact hg.2 hs.ne') (dilateInput_lipschitz hK hs)
    J' hj hjn hjp e 0 a' (2*M) (by positivity)
  have htest (j : ConeIndex (n+1)) (T : Space (n+1) → ℝ) (hm : Measurable T)
      (hn : ∀ y, 0 ≤ T y) (ht : ∀ y, |T y| ≤ B*2)
      (hc : ∀ y z, |T y - T z| ≤ B*L*Real.sqrt (dist y z))
      (hS : Function.support T ⊆ closedBall a' (1+6)) :
      -(2*M) ≤ ∫ y, fderiv ℝ (dilateInput s g) y (coneVec e 0 j) * T y := by
    have hU (y : Space (n+1)) (hy : T y ≠ 0) : s • y ∈ cube z (21*s) := by
      apply hsub
      rw [mem_closedBall,dist_eq_norm,show s • y - a = s • (y-a') by
        simp [a',smul_sub,smul_smul,hs.ne'],norm_smul,Real.norm_of_nonneg hs.le,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hS hy)) hs.le
    have hp (w) (hw : w ∈ directions v u) :
        -M ≤ ∫ y, fderiv ℝ (dilateInput s g) y w * T y := by
      apply le_trans _ (scaled_test hs hB hL hi (hl w hw) hm hn ht hc hU)
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ hb.le
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hA)
      unfold D errorSum
      apply Finset.single_le_sum _ hw
      intro w _
      apply List.sum_nonneg
      intro b' hb'
      obtain ⟨e',_,rfl⟩ := List.mem_map.mp hb'
      exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    rcases hdir j with hz|hvv|hw
    · rw [hz]
      simp only [map_zero,zero_mul,integral_zero]
      linarith
    · rw [hvv]
      have heq (y : Space (n+1)) : fderiv ℝ (dilateInput s g) y (v+v) * T y =
          2 * (fderiv ℝ (dilateInput s g) y v * T y) := by rw [map_add]; ring
      simp_rw [heq]
      rw [integral_const_mul]
      linarith [hp v (by simp [directions])]
    · exact le_trans (by linarith : -(2*M) ≤ -M) (hp _ hw)
  specialize H' htest
  have heq : generalFiniteBand F (dilateInput s g) J' =
      dilateInput s (generalFiniteBand F g J) :=
    funext (fun x => generalFiniteBand_dilate F hρ.le hg.1.continuous hs hJ hJn x)
  rw [heq,he] at H'
  unfold a' at H'
  rw [reverseGradient_integral_dilate hs,mul_one] at H'
  apply (mul_le_mul_iff_right₀ hb).mp
  exact H'.trans_eq (by unfold M D b; ring)

end PTZ.R132
