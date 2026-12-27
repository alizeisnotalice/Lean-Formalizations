module

public import EuclideanBallJN.LocalVariation

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n t : ℝ} {e u z : Point d}

theorem parent_const_range (h : ParentParam d n t) (e : Point d) (B : Ball d) :
    0 ≤ parentConstant B e n t ∧ parentConstant B e n t ≤ n * log n := by
  have hn := h.pos
  have hh := profile_bound (one_div_pos.mpr hn) h.width (n * middle B)
  rw [log_one, show log (1/n) = -log n by rw [one_div, log_inv], sub_neg_eq_add, zero_add] at hh
  unfold parentConstant
  split
  · refine ⟨mul_nonneg hn.le (mul_nonneg (ramp_nonneg _) (profile_nonneg _ _ _)),
      mul_le_mul_of_nonneg_left ?_ hn.le⟩
    exact (mul_le_of_le_one_left (profile_nonneg _ _ _) (ramp_le _)).trans hh
  · exact ⟨le_rfl, mul_nonneg hn.le (by linarith [h.log_ge])⟩

theorem envelope_dom (a b c : ℝ) :
    (2 * (2 * |a| + c) + |b|)^2 ≤ 100 * a^2 + 100 * b^2 + 100 * c^2 := by
  nlinarith only [sq_abs a, sq_abs b, sq_nonneg (4 * |a| - 2*c),
    sq_nonneg (4 * |a| - |b|), sq_nonneg (2*c - |b|), sq_nonneg a, sq_nonneg b, sq_nonneg c]

theorem parent_good (h : ParentParam d n t) (he : ‖e‖ ≤ 1)
    (hb : B.radius + ‖B.center‖ ≤ 1) (hu : B.center = ‖B.center‖ • u)
    (hz : ‖z‖ < 1) (hg : |inner ℝ z u| ≤ t) (hf : |inner ℝ z e| ≤ t) :
    (parentExample e n t (B.affine z) - parentConstant B e n t)^2 ≤ sqEnvelope u e z := by
  by_cases hr : B.radius ≤ 1/2
  · have ha := parent_small h e hb hr hu hz hg
    have hx := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow, h.root] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (envelope_dom _ _ _) (Nat.cast_nonneg d))
  · rw [parent_large h he hb (le_of_not_ge hr) hu hz hg hf, parentConstant, ite_eq_right hr,
      sub_zero, zero_pow (by decide : 2 ≠ 0)]
    unfold sqEnvelope
    positivity

theorem parent_comparison (h : ParentParam d n t) (he : ‖e‖ ≤ 1)
    (hb : B.region ⊆ (unitBall d).region) :
    mean B (fun x => (parentExample e n t x - parentConstant B e n t)^2) ≤ 1004 := by
  have : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨u, hu, ha⟩ := direction B.center
  let E := {z | t ≤ |inner ℝ z u|} ∪ {z | t ≤ |inner ℝ z e|}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun z => |inner ℝ z u|)).union
      (measurableSet_le measurable_const (by fun_prop))
  have hA : (unitBall d).prob E ≤ 2 / (d:ℝ)^4 + 2 / (d:ℝ)^4 :=
    ((unitBall d).prob_union _ _).trans (add_le_add (h.small_cap hu.le) (h.small_cap he))
  have hd : (16:ℝ) ≤ d := by exact_mod_cast h.dim
  have hd0 : 0 < (d:ℝ) := by linarith
  rw [← mean_from_unit]
  refine (mean_exception (K := (d:ℝ)^2) (g := sqEnvelope u e)
    (fun _ => sq_nonneg _) (by unfold sqEnvelope; fun_prop)
    (fun _ => by unfold sqEnvelope; positivity) hE ?_ ?_).trans ?_
  · intro x _
    obtain ⟨hf, hf'⟩ := parent_range h e (B.affine x)
    obtain ⟨hc, hc'⟩ := parent_const_range h e B
    have hu' : n * log n ≤ d := by
      rw [← h.root, sq]
      exact mul_le_mul_of_nonneg_left (log_le_self h.pos.le) h.pos.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  · intro x hx hn
    exact parent_good h he (B.sub_unit.mp hb) ha (mem_unit.mp hx)
      (le_of_not_ge fun hh => hn (Or.inl hh)) (le_of_not_ge fun hh => hn (Or.inr hh))
  · have hs : (d:ℝ)^2 * (2 / (d:ℝ)^4 + 2 / (d:ℝ)^4) ≤ 4 := by
      rw [show (d:ℝ)^2 * (2 / (d:ℝ)^4 + 2 / (d:ℝ)^4) = 4 / (d:ℝ)^2 by field_simp; ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    linarith only [sqEnvelope_mean hu.le he, mul_le_mul_of_nonneg_left hA (sq_nonneg (d:ℝ)), hs]

theorem parent_high_set (hd : 1048576 ≤ d) : HighSet .parent 257 32 d := by
  obtain ⟨n,t,h⟩ := parent_params hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Point d) zero_le_one
  have hf (B : Ball d) : MemLp (parentExample e n t) 2 (volume.restrict B.region) :=
    B.memLp_of_continuous (parent_cont h e)
  let U := unitBall d
  refine ⟨U, parentExample e n t, n * log n, shellCap e (3*t), hf U, ?_, ?_,
    parent_top h e, ?_, h.mass he⟩
  · intro B hB
    have h1 := (osc_two_sq_le (hf B) (parentConstant B e n t)).trans (parent_comparison h he.le hB)
    nlinarith only [h1]
  · have h1 := parent_comparison (B := U) h he.le (Subset.refl _)
    have h0 : parentConstant U e n t = 0 := by norm_num [parentConstant, U, unitBall]
    simp only [h0, sub_zero] at h1
    have h2 := (mean_sq_le (hf U)).trans h1
    have hl : 128 ≤ n * log n := h.large.trans (le_mul_of_one_le_right h.pos.le h.log_ge)
    apply le_trans (b := 32) _ (by linarith)
    exact abs_le.mpr ⟨by nlinarith only [h2], by nlinarith only [h2]⟩
  · change √(d:ℝ) * log d ≤ _
    rw [h.log_eq, ← h.root, sqrt_sq h.pos.le]
    nlinarith [h.log_ge, h.pos]

/-- Unconditional lower bound, for both oscillation exponents. -/
theorem local_lower (p : Moment) (hd : 1048576 ≤ d) :
    ENNReal.ofReal ((1/66048) * √(d:ℝ)) ≤ best .parent p d := by
  have h := (parent_high_set hd).lower (by omega) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/(8*32*(1+257)) = 1/66048 by norm_num] at h
  cases p with
  | one => exact h.trans (best_two_le_one .parent d)
  | two => exact h

open Filter

theorem local_orders_of_upper {C : ℝ} (hC : 1 ≤ C)
    (hu : ∀ᶠ d in atTop, RoughUpper .parent C d) :
    SharpOrder .parent .one localRate ∧ SharpOrder .parent .two localRate :=
  orders_of_estimates (K := 32) (A := 257) hC (by norm_num) (by norm_num) hu
    ((eventually_ge_atTop 1048576).mono (fun _ hd => parent_high_set hd))

end EuclideanBallJN
