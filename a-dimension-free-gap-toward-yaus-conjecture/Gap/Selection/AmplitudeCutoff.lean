module

public import Gap.Selection.MajorantTrace
public import Gap.Recovery.AnnulusTime
public import Gap.Recovery.DisplacementHeatChain

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ}

/-- A smooth cutoff with derivative confined to the same disjoint dyadic
bands as the piecewise-affine cutoff in the paper. -/
def amplitudeCutoff (L r : ℝ) : ℝ :=
  Real.smoothTransition ((4/L)*r-5/2) + Real.smoothTransition ((4/L)*(-r)-5/2)

theorem amplitudeCutoff_smooth (L : ℝ) : ContDiff ℝ ∞ (amplitudeCutoff L) := by
  have h : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul h.neg).sub contDiff_const))

theorem amplitudeCutoff_range {L : ℝ} (hL : 0 < L) (r : ℝ) :
    0 ≤ amplitudeCutoff L r ∧ amplitudeCutoff L r ≤ 1 := by
  unfold amplitudeCutoff
  refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  by_cases hr : 0 ≤ r
  · have h : (4/L)*(-r)-5/2 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4/L by positivity) (neg_nonpos.mpr hr)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h,add_zero]
    exact Real.smoothTransition.le_one _
  · have h : (4/L)*r-5/2 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4/L by positivity) (le_of_not_ge hr)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h,zero_add]
    exact Real.smoothTransition.le_one _

theorem amplitudeCutoff_eq_zero {L r : ℝ} (hL : 0 < L) (hr : |r| ≤ L/2) :
    amplitudeCutoff L r = 0 := by
  have h₁ : (4/L)*r-5/2 < 0 := by
    have hb := mul_le_mul_of_nonneg_left ((le_abs_self r).trans hr) (show 0 ≤ 4/L by positivity)
    have hE : (4/L)*(L/2) = 2 := by field_simp; ring
    linarith
  have h₂ : (4/L)*(-r)-5/2 < 0 := by
    have hb := mul_le_mul_of_nonneg_left ((neg_le_abs r).trans hr) (show 0 ≤ 4/L by positivity)
    have hE : (4/L)*(L/2) = 2 := by field_simp; ring
    linarith
  rw [amplitudeCutoff, Real.smoothTransition.zero_of_nonpos h₁.le,
    Real.smoothTransition.zero_of_nonpos h₂.le, add_zero]

private theorem amplitudeCutoff_one_pos {L r : ℝ} (hL : 0 < L) (hr : L ≤ r) :
    amplitudeCutoff L r = 1 := by
  have h₁ : 1 ≤ (4/L)*r-5/2 := by
    have hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4/L by positivity)
    have hE : (4/L)*L = 4 := div_mul_cancel₀ _ hL.ne'
    linarith
  have h₂ : (4/L)*(-r)-5/2 ≤ 0 := by
    have hb : (4/L)*(-r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (hL.le.trans hr))
    linarith
  rw [amplitudeCutoff, Real.smoothTransition.zero_of_nonpos h₂,
    Real.smoothTransition.one_of_one_le h₁,add_zero]

theorem amplitudeCutoff_even (L r : ℝ) : amplitudeCutoff L (-r) = amplitudeCutoff L r := by
  simp [amplitudeCutoff, add_comm]

theorem amplitudeCutoff_eq_one {L r : ℝ} (hL : 0 < L) (hr : L ≤ |r|) :
    amplitudeCutoff L r = 1 := by
  rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
  · exact amplitudeCutoff_one_pos hL (h ▸ hr)
  · simpa only [amplitudeCutoff_even] using amplitudeCutoff_one_pos (r := -r) hL (h ▸ hr)

theorem amplitudeCutoff_deriv_formula (L r : ℝ) :
    deriv (amplitudeCutoff L) r = (4/L) *
      (deriv Real.smoothTransition ((4/L)*r-5/2) -
        deriv Real.smoothTransition ((4/L)*(-r)-5/2)) := by
  have h₁ : HasDerivAt (fun x : ℝ => (4/L)*x-5/2) (4/L) r := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul (4/L)).sub_const (5/2)
  have h₂ : HasDerivAt (fun x : ℝ => (4/L)*(-x)-5/2) (-(4/L)) r := by
    simpa only [Pi.neg_apply,id_eq, mul_neg, mul_one] using
      (((hasDerivAt_id r).neg).const_mul (4/L)).sub_const (5/2)
  let h (x : ℝ) := (Real.smoothTransition.contDiff.differentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hd := ((h _).comp r h₁).add ((h _).comp r h₂)
  rw [show deriv (amplitudeCutoff L) r = _ from hd.deriv]
  ring

theorem amplitudeCutoff_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L > 0, ∀ r, |deriv (amplitudeCutoff L) r| ≤ B/L := by
  obtain ⟨C,hC,h⟩ := smoothTransition_derivative_bounded
  refine ⟨8*C,by positivity,fun L hL r => ?_⟩
  rw [amplitudeCutoff_deriv_formula,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4/L)]
  calc
    _ ≤ (4/L)*(C+C) := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (h _) (h _))) (by positivity)
    _ = _ := by ring

/-- Buffer zones around both cutoff levels ensure zero derivatives at both
dyadic endpoints. -/
theorem amplitudeCutoff_deriv_zero {L r : ℝ} (hL : 0 < L)
    (houtside : |r| ≤ L/2 ∨ L ≤ |r|) : deriv (amplitudeCutoff L) r = 0 := by
  rcases houtside with hs | hl
  · have hC (x : ℝ) (hx : |x| < (5/8)*L) : amplitudeCutoff L x = 0 := by
      have h₁ := mul_lt_mul_of_pos_left ((le_abs_self x).trans_lt hx) (show 0 < 4/L by positivity)
      have h₂ := mul_lt_mul_of_pos_left ((neg_le_abs x).trans_lt hx) (show 0 < 4/L by positivity)
      have he : (4/L)*((5/8)*L) = 5/2 := by field_simp; ring
      rw [amplitudeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (4/L)*x-5/2 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : (4/L)*(-x)-5/2 ≤ 0),add_zero]
    have hE : amplitudeCutoff L =ᶠ[𝓝 r] fun _ => (0:ℝ) :=
      ((continuous_abs.continuousAt.eventually_lt continuousAt_const
        (show |r| < (5/8)*L by linarith))).mono fun x hx => hC x hx
    rw [hE.deriv_eq,deriv_const]
  · have hC (x : ℝ) (hx : (7/8)*L < |x|) : amplitudeCutoff L x = 1 := by
      have hpos (y : ℝ) (hy : (7/8)*L < y) : amplitudeCutoff L y = 1 := by
        have h₁ := mul_lt_mul_of_pos_left hy (show 0 < 4/L by positivity)
        have he : (4/L)*((7/8)*L) = 7/2 := by field_simp; ring
        have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4/L by positivity)
          (show -y ≤ 0 by linarith)
        rw [amplitudeCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (4/L)*y-5/2),
          Real.smoothTransition.zero_of_nonpos (by linarith : (4/L)*(-y)-5/2 ≤ 0),add_zero]
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
      · exact hpos x (h ▸ hx)
      · simpa only [amplitudeCutoff_even] using hpos (-x) (h ▸ hx)
    have hE : amplitudeCutoff L =ᶠ[𝓝 r] fun _ => (1:ℝ) :=
      (continuousAt_const.eventually_lt continuous_abs.continuousAt
        (show (7/8)*L < |r| by linarith)).mono fun x hx => hC x hx
    rw [hE.deriv_eq,deriv_const]

def amplitude (j : ℕ) : ℝ := 2^j

theorem amplitude_pos (j : ℕ) : 0 < amplitude j := by unfold amplitude; positivity

theorem amplitude_succ (j : ℕ) : amplitude (j+1) = 2*amplitude j := by
  unfold amplitude
  rw [pow_succ,mul_comm]

theorem amplitude_mono : Monotone amplitude := monotone_nat_of_le_succ fun j => by
  rw [amplitude_succ]
  linarith only [amplitude_pos j]

private theorem amplitude_geometric (N : ℕ) :
    (∑ j ∈ Finset.range N, amplitude j^2) ≤ amplitude N^2/3 := by
  induction N with
  | zero => simp [amplitude]
  | succ j ih =>
    rw [Finset.sum_range_succ,amplitude_succ]
    nlinarith only [ih]

theorem amplitude_cutoff_point_mass (N : ℕ) (r : ℝ) :
    (∑ j ∈ Finset.range N, amplitude j^2 * (amplitudeCutoff (amplitude j) r)^2) ≤
      (16/3)*r^2 := by
  induction N with
  | zero => simp; positivity
  | succ j ih =>
    rw [Finset.sum_range_succ]
    by_cases hr : |r| ≤ amplitude j/2
    · simpa [amplitudeCutoff_eq_zero (amplitude_pos j) hr] using ih
    · have hV : amplitude j^2 ≤ 4*r^2 := by
        have hh := pow_le_pow_left₀ (amplitude_pos j).le
          (by linarith only [lt_of_not_ge hr] : amplitude j ≤ 2*|r|) 2
        rw [mul_pow, sq_abs] at hh
        norm_num at hh ⊢
        exact hh
      have hS : (∑ k ∈ Finset.range j, amplitude k^2 * (amplitudeCutoff (amplitude k) r)^2) ≤
          amplitude j^2/3 := by
        refine (Finset.sum_le_sum fun k _ => ?_).trans (amplitude_geometric j)
        have h := amplitudeCutoff_range (amplitude_pos k) r
        apply mul_le_of_le_one_right (sq_nonneg _)
        simpa using pow_le_pow_left₀ h.1 h.2 2
      have hj : amplitude j^2 * (amplitudeCutoff (amplitude j) r)^2 ≤ amplitude j^2 := by
        have h := amplitudeCutoff_range (amplitude_pos j) r
        apply mul_le_of_le_one_right (sq_nonneg _)
        simpa using pow_le_pow_left₀ h.1 h.2 2
      nlinarith only [hS,hj,hV]

theorem amplitude_band_unique {j k : ℕ} {r : ℝ}
    (hj : amplitude j/2 < |r| ∧ |r| < amplitude j)
    (hk : amplitude k/2 < |r| ∧ |r| < amplitude k) : j = k := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh := amplitude_mono (show j+1 ≤ k by omega)
    rw [amplitude_succ] at hh
    linarith only [hh,hj.2,hk.1]
  · have hh := amplitude_mono (show k+1 ≤ j by omega)
    rw [amplitude_succ] at hh
    linarith only [hh,hk.2,hj.1]

theorem amplitude_cutoff_point_gradient (N : ℕ) (r : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ L > 0, ∀ s, |deriv (amplitudeCutoff L) s| ≤ B/L) :
    (∑ j ∈ Finset.range N, amplitude j^2 * (deriv (amplitudeCutoff (amplitude j)) r)^2) ≤ B^2 := by
  classical
  let band (j : ℕ) := amplitude j/2 < |r| ∧ |r| < amplitude j
  have hZero (k : ℕ) (hk : ¬band k) :
      amplitude k^2 * (deriv (amplitudeCutoff (amplitude k)) r)^2 = 0 := by
    rw [amplitudeCutoff_deriv_zero (amplitude_pos k), zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    unfold band at hk
    contrapose! hk
    exact hk
  by_cases hAny : ∃ j ∈ Finset.range N, band j
  · obtain ⟨j,hj,hjb⟩ := hAny
    rw [Finset.sum_eq_single_of_mem j hj (fun k hk hn => hZero k (fun hkb =>
      hn (amplitude_band_unique hkb hjb)))]
    have hL := amplitude_pos j
    rw [← sq_abs (deriv (amplitudeCutoff (amplitude j)) r),← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ amplitude j*(B/amplitude j) := mul_le_mul_of_nonneg_left (h _ hL _) hL.le
      _ = B := by field_simp
  · rw [Finset.sum_eq_zero fun k hk => hZero k (fun hkb => hAny ⟨k,hk,hkb⟩)]
    positivity

end YauGap.Selection
