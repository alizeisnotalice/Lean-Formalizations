module
public import Gap.Core.Heat.Mass
public import Gap.Selection.HeatTargets

/-! # Positive-time regularity against arbitrary stationary probabilities -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace YauGap.Heat
open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {x : Amb n} {τ : Measure (Amb n)} {A : Amb n → End n}
    {t : ℝ} {f : Amb n → ℝ}

def flow (a : ℕ) (τ : Measure (Amb n)) (f : Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  ∫ y, series n a 0 t (coord x y) * f y ∂τ

theorem heatApply_eq (ht : 0 < t) (f : Amb n → ℝ) : heatApply (kernel n) t f =
    flow 0 (round n) f t := by
  funext x
  rw [heatApply,ite_eq_right ht.ne']
  rfl

theorem flow_smooth (hn : 0 < n) (a : ℕ) (ht : 0 < t) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flow a (round n) f t) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry
      (fun x y : Amb n => series n a 0 t (coord x y) * f y)) :=
    ((series_smooth hn a 0 ht).comp (coord_pair_smooth n)).mul (hf.comp contDiff_snd)
  exact (Smoothing.round_param n).smooth_integral hs

theorem eval_series_continuous (hn : 0 < n) (a : ℕ) (ht : 0 < t)
    {Z : Type*} [TopologicalSpace Z] {T g : Z → ℝ} (hT : Continuous T) (hg : Continuous g) :
    Continuous (fun z => series n a 0 (max t (T z)) (g z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : 0 < max t (T z) := ht.trans_le (le_max_left _ _)
  exact (series_continuousAt hn a 0 hp (g z)).comp (f := fun z => (max t (T z),g z))
    (((continuous_const.max hT).prodMk hg).continuousAt)

theorem flow_continuousAt (hn : 0 < n) (a : ℕ) (ht : 0 < t) (hf : Continuous f) (x : Amb n) :
    ContinuousAt (fun p : ℝ × Amb n => flow a (round n) f p.1 p.2) (t,x) := by
  let F (p : ℝ × Amb n) (y : Amb n) :=
    series n a 0 (max (t/2) p.1) (coord p.2 y) * f y
  have hG : Continuous (Function.uncurry F) :=
    (eval_series_continuous hn a (half_pos ht) continuous_fst.fst
      ((coord_pair_smooth n).continuous.comp (continuous_fst.snd.prodMk continuous_snd))).mul
        (hf.comp continuous_snd)
  have hc := (Smoothing.round_param n).continuous_integral hG
  apply (hc.continuousAt (x := (t,x))).congr
  have hgt : ∀ᶠ p : ℝ × Amb n in 𝓝 (t,x), t/2 < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self ht))
  filter_upwards [hgt] with p hp
  simp only [F,max_eq_right hp.le,flow]

theorem flow_deriv (hn : 0 < n) (h : IsStress τ A) (ht : 0 < t) (hf : Continuous f)
    (hx : ‖x‖ = Real.sqrt n) : HasDerivAt (fun r => flow 0 τ f r x) (flow 1 τ f t x) t := by
  let F (a : ℕ) (v : ℝ) (y : Amb n) := series n a 0 v (coord x y) * f y
  let M := ∑' l, majorant n 3 1 (t/2) l
  have hc (a : ℕ) {v : ℝ} (hv : 0 < v) : Continuous (F a v) :=
    ((series_smooth hn a 0 hv).continuous.comp (coord_smooth x).continuous).mul hf
  have hm : ∀ᶠ v in 𝓝 t, AEStronglyMeasurable (F 0 v) τ :=
    (lt_mem_nhds ht).mono fun _ hv => (hc _ hv).aestronglyMeasurable
  have hb : ∀ᵐ y ∂τ, ∀ v ∈ Ioi (t/2), ‖F 1 v y‖ ≤ M * ‖f y‖ := by
    filter_upwards [h.2.1] with y hy
    intro v hv
    have hr := coord_range hn hx hy
    have hv' := (half_pos ht).trans (mem_Ioi.mp hv)
    simp only [F,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (summable_term hn 1 0 hv' (coord x y)).norm).trans
    exact (summable_term hn 1 0 hv' (coord x y)).norm.tsum_le_tsum
      (fun l => term_bound hn 1 0 l (mem_Ioi.mp hv).le (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn _ _ (half_pos ht))
  have hd : ∀ᵐ y ∂τ, ∀ v ∈ Ioi (t/2), HasDerivAt (fun r => F 0 r y) (F 1 v y) v :=
    ae_of_all _ fun y v hv => (series_deriv_t hn 0 0 ((half_pos ht).trans hv) _).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self ht))
    hm (h.integrable (hc 0 ht)) (hc 1 ht).aestronglyMeasurable hb
    ((h.integrable hf.norm).const_mul _) hd).2

end YauGap.Heat
