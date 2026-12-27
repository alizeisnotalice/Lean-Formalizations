module

public import EuclideanBallJN.GlobalVariation

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n δ η : ℝ} {e u z : Point d}

theorem whole_sq_point (h : WholeParam d n δ η) (e : Point d) (c : ℝ)
    (hr : B.radius ≤ 1/8) (hb : ‖B.center‖ ≤ 2)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) :
    (wholeExample e n δ η c (B.affine z) - wholeConstant B e n δ η c)^2 ≤
      2 * (profile B.radius η |radial n (B.affine z)|)^2 + 2 * sqEnvelope u e z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (whole_small h e c hr hb hu hz) 2
  rw [sq_abs] at hh
  have hi (a b c : ℝ) : (4 * |a| + c + |b|)^2 ≤ 100 * a^2 + 100 * b^2 + 100 * c^2 := by
    nlinarith only [sq_abs a, sq_abs b, sq_nonneg (4*|a|-c),
      sq_nonneg (4*|a|-|b|), sq_nonneg (c-|b|), sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hs (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a-b)]
  refine hh.trans ((hs _ _).trans (add_le_add_right ?_ _))
  rw [mul_pow, h.root]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi _ _ _) (Nat.cast_nonneg d))
    (by norm_num)

theorem mean_on {g : Point d → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : Continuous g)
    (h : ∀ x ∈ B.region, f x ≤ g x) : mean B f ≤ mean B g := by
  rw [← B.law_integral, ← B.law_integral]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hf) (B.integrable_law hg)
    (B.ae_region.mono h)

theorem whole_small_bound (h : WholeParam d n δ η) (he : ‖e‖ ≤ 1) (c : ℝ)
    (hr : B.radius ≤ 1/8) (hlo : 1/2 ≤ ‖B.center‖) (hb : ‖B.center‖ ≤ 2) :
    mean B (fun x => (wholeExample e n δ η c x - wholeConstant B e n δ η c)^2) ≤ 18448 := by
  have : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨u,hu,ha⟩ := direction B.center
  let g (x : Point d) := (profile B.radius η |radial n x|)^2
  have hg : Continuous (g ∘ B.affine) :=
    (((profile_cont _ h.cutoff).comp
      (by unfold radial; fun_prop : Continuous fun x : Point d => |radial n x|)).pow 2).comp
        (by unfold Ball.affine; fun_prop)
  have hh : Continuous (sqEnvelope u e) := by unfold sqEnvelope; fun_prop
  have h1 : mean B g ≤ 8224 := log_profile_sq_mean h.pos h.root hlo hr h.cutoff
  rw [← mean_from_unit]
  refine le_trans (mean_on (fun _ => sq_nonneg _) ((continuous_const.mul hg).add
    (continuous_const.mul hh)) (fun z hz => whole_sq_point h e c hr hb ha (mem_unit.mp hz))) ?_
  change mean (unitBall d) (fun z => 2 * (g ∘ B.affine) z + 2 * sqEnvelope u e z) ≤ 18448
  rw [mean_add _ (f := fun z => 2 * (g ∘ B.affine) z) (g := fun z => 2 * sqEnvelope u e z)
    (continuous_const.mul hg) (continuous_const.mul hh), mean_smul, mean_smul]
  have h2 := sqEnvelope_mean hu.le he
  rw [← mean_from_unit] at h1
  linarith

theorem whole_osc (h : WholeParam d n δ η) (he : ‖e‖ = 1) (c : ℝ) (B : Ball d) :
    osc .two B (wholeExample e n δ η c) ≤ 256 := by
  have hm : MemLp (wholeExample e n δ η c) 2 (volume.restrict B.region) :=
    B.memLp_of_continuous (whole_cont h e c)
  suffices ∃ a, mean B (fun x => (wholeExample e n δ η c x - a)^2) ≤ 18448 by
    obtain ⟨a, ha⟩ := this
    nlinarith only [(osc_two_sq_le hm a).trans ha]
  rcases le_total (1/8) B.radius with hr|hr
  · refine ⟨0, ?_⟩
    simp only [sub_zero]
    exact (whole_large h he c hr).trans (by norm_num)
  by_cases hx : ∃ x ∈ B.region, wholeExample e n δ η c x ≠ 0
  · obtain ⟨x,hx,hf⟩ := hx
    obtain ⟨hlo,hb⟩ := near_center h hr e c hx hf
    exact ⟨_, whole_small_bound h he.le c hr hlo hb⟩
  · push Not at hx
    refine ⟨0, (mean_on (g := fun _ => 0) (fun _ => sq_nonneg _) continuous_const ?_).trans ?_⟩
    · intro x h'
      simp [hx x h']
    · rw [mean_eq]
      norm_num

theorem whole_high_set (h : WholeParam d n δ η) : HighSet .whole 3 256 d := by
  have : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Point d) zero_le_one
  obtain ⟨c,hc⟩ := pick_band h he
  have hf (B : Ball d) : MemLp (wholeExample e n δ η c) 2 (volume.restrict B.region) :=
    B.memLp_of_continuous (whole_cont h e c)
  let U := unitBall d
  refine ⟨U, wholeExample e n δ η c, log δ - log η, band n δ η c e, hf,
    fun B _ => whole_osc h he c B, ?_, whole_top h e c, ?_, hc⟩
  · have hs := (mean_sq_le (hf U)).trans (whole_large h he c (by norm_num [U,unitBall]))
    apply le_trans (b := 16) _ (by linarith [h.tall])
    exact abs_le.mpr ⟨by nlinarith only [hs], by nlinarith only [hs]⟩
  · change log d / log (log d) * log (log d) ≤ _
    rw [div_mul_cancel₀ _ (loglog_pos h.dim).ne']
    linarith [h.height]

open Filter

theorem eventual_whole_high_set : ∀ᶠ d in atTop, HighSet .whole 3 256 d := by
  filter_upwards [eventual_whole_params] with d hd
  obtain ⟨_,_,_,h⟩ := hd
  exact whole_high_set h

/-- The witnesses have one global seminorm bound on all positive-radius balls. -/
theorem global_lower (p : Moment) :
    ∀ᶠ d : ℕ in atTop, ENNReal.ofReal ((1/8192) * (log d / log (log d))) ≤ best .whole p d := by
  filter_upwards [eventual_whole_high_set, eventually_ge_atTop 16] with d hd hD
  have h := hd.lower hD (by norm_num) (by norm_num)
  rw [show (1:ℝ)/(8*256*(1+3)) = 1/8192 by norm_num] at h
  cases p with
  | one => exact h.trans (best_two_le_one .whole d)
  | two => exact h

theorem global_orders_of_upper {C : ℝ} (hC : 1 ≤ C)
    (hu : ∀ᶠ d in atTop, RoughUpper .whole C d) :
    SharpOrder .whole .one globalRate ∧ SharpOrder .whole .two globalRate :=
  orders_of_estimates (K := 256) (A := 3) hC (by norm_num) (by norm_num) hu
    eventual_whole_high_set

end EuclideanBallJN
