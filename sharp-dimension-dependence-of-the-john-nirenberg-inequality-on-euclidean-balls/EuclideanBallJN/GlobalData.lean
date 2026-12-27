module

public import EuclideanBallJN.Slabs

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

open Filter

structure WholeParam (d : ℕ) (n δ η : ℝ) : Prop where
  root : n^2 = d
  large : 8 ≤ n
  big : 4096 ≤ log d
  width : 0 < δ
  cutoff : 0 < η
  prod : δ * (log d)^2 = 1
  shell : n * η = 8
  height : log d / 4 ≤ log δ - log η
  ceiling : log δ - log η ≤ log d

variable {n δ η : ℝ}

theorem whole_params {d : ℕ} (hd : 4096 ≤ log d) (hD : 64 ≤ d) :
    ∃ n δ η, WholeParam d n δ η := by
  let n := √(d:ℝ)
  let L := log d
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hD
  have hd0 : 0 < (d:ℝ) := by linarith
  have hn : 8 ≤ n := (le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hn0 : 0 < n := by linarith
  have hl : 4096 ≤ L := hd
  have hl0 : 0 < L := by linarith
  have heq : log (1/L^2) - log (8/n) = L/2 - 2 * log L - log 8 := by
    rw [log_div one_ne_zero (by positivity), log_one, log_pow, log_div (by norm_num) hn0.ne']
    have h : log n = L / 2 := log_sqrt hd0.le
    norm_num
    linarith
  refine ⟨n, 1/L^2, 8/n, sq_sqrt hd0.le, hn, hd, by positivity, by positivity,
    (one_div_mul_cancel (by positivity : L^2 ≠ 0)), mul_div_cancel₀ _ hn0.ne', ?_, ?_⟩
  · have h : 64 ≤ √L := (le_sqrt (by norm_num) hl0.le).mpr (by linarith)
    have ha := log_le_self (sqrt_nonneg L)
    rw [log_sqrt hl0.le] at ha
    have hb : 64 * √L ≤ L := by nlinarith [sq_sqrt hl0.le]
    rw [heq]
    change L/4 ≤ _
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 8)]
  · rw [heq]
    change _ ≤ L
    linarith [log_nonneg (show 1 ≤ L by linarith), log_nonneg (by norm_num : (1:ℝ) ≤ 8)]

theorem eventual_whole_params :
    ∀ᶠ d : ℕ in atTop, ∃ n δ η, WholeParam d n δ η := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 4096), eventually_ge_atTop 64] with d hd hD
  exact whole_params hd hD

namespace WholeParam

theorem pos (h : WholeParam d n δ η) : 0 < n := by linarith [h.large]
theorem dim (h : WholeParam d n δ η) : 16 ≤ d := by
  have : (16:ℝ) ≤ d := by nlinarith [h.root, h.large]
  exact_mod_cast this

theorem width_le (h : WholeParam d n δ η) : δ ≤ 1 := by
  exact (le_mul_of_one_le_right h.width.le (show 1 ≤ (log d)^2 by nlinarith [h.big])).trans_eq
    h.prod

theorem cutoff_le (h : WholeParam d n δ η) : η ≤ δ :=
  (log_le_log_iff h.cutoff h.width).mp (by linarith [h.height, h.big])

theorem tall (h : WholeParam d n δ η) : 1024 ≤ log δ - log η := by
  linarith [h.height, h.big]

end WholeParam

def wholeGate (e : Point d) (n δ c : ℝ) (x : Point d) :=
  ramp (2 - |coord n e x - c| / δ)

def wholeExample (e : Point d) (n δ η c : ℝ) (x : Point d) :=
  wholeGate e n δ c x * profile δ η |radial n x|

theorem whole_cont (h : WholeParam d n δ η) (e : Point d) (c : ℝ) :
    Continuous (wholeExample e n δ η c) := by
  have := h.width.ne'
  unfold wholeExample wholeGate
  exact (ramp_lip.continuous.comp (by unfold coord; fun_prop)).mul
    ((profile_cont δ h.cutoff).comp (by unfold radial; fun_prop))

theorem whole_range (h : WholeParam d n δ η) (e x : Point d) (c : ℝ) :
    0 ≤ wholeExample e n δ η c x ∧ wholeExample e n δ η c x ≤ log d := by
  exact ⟨mul_nonneg (ramp_nonneg _) (profile_nonneg _ _ _),
    (mul_le_of_le_one_left (profile_nonneg _ _ _) (ramp_le _)).trans
      ((profile_bound h.cutoff h.cutoff_le _).trans h.ceiling)⟩

theorem whole_large (h : WholeParam d n δ η) {e : Point d} (he : ‖e‖ = 1) (c : ℝ)
    (hr : 1/8 ≤ B.radius) :
    mean B (fun x => (wholeExample e n δ η c x)^2) ≤ 128 := by
  have hδ := h.width
  let E := {x | |coord n e x - c| < 2*δ}
  have hE : MeasurableSet E := measurableSet_lt (by unfold coord; fun_prop) measurable_const
  refine (mean_exception (B := B) (K := (log d)^2) (g := fun _ => 0)
    (fun _ => sq_nonneg _) continuous_const (fun _ => le_rfl) hE ?_ ?_).trans ?_
  · intro x _
    exact pow_le_pow_left₀ (whole_range h e x c).1 (whole_range h e x c).2 2
  · intro x _ hx
    have hx' : 2*δ ≤ |coord n e x - c| := le_of_not_gt hx
    have hz : 2 - |coord n e x - c| / δ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hδ).mpr hx')
    rw [wholeExample, wholeGate, ramp_zero hz, zero_mul]
    norm_num
  · have h0 : mean B (fun _ => 0) = 0 := by rw [mean_eq]; simp
    rw [h0, zero_add]
    refine (mul_le_mul_of_nonneg_left (coord_slab B h.pos h.root he c
      (show 0 < 2*δ by positivity)) (sq_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ B.pos]
    linarith [h.prod]

def band (n δ η c : ℝ) (e : Point d) :=
  {x | |coord n e x - c| ≤ δ ∧ |radial n x| ≤ η}

theorem whole_top (h : WholeParam d n δ η) (e : Point d) (c : ℝ)
    (x : Point d) (hx : x ∈ band n δ η c e) :
    wholeExample e n δ η c x = log δ - log η := by
  have hu := (div_le_one h.width).mpr hx.1
  rw [wholeExample, wholeGate, ramp_one (by linarith), one_mul,
    profile_top h.cutoff h.cutoff_le hx.2]

end EuclideanBallJN
