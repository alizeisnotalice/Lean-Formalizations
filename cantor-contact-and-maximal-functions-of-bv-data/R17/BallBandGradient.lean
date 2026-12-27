module

public import R136.ActualWeakType
public import R136.BVLipschitzCutoff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import R136.BVFullLocality
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! ## R17.Foundations -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
abbrev X := R136.BVSpace
end
end R17

end

/-! ## R17.RefinementDefect -/

@[expose] public section

namespace R17
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I P Q : Type*}

/-- Exact equality in source (4.1): weighted children with vector sums
conserving the parent direction. Scalar mass need not be conserved. -/
theorem refinement_defect [Fintype I] (w a : I → ℝ) (θ : I → E)
    (A : ℝ) (θp : E) (hu : ∀ i, ‖θ i‖ = 1) (hp : ‖θp‖ = 1)
    (hvec : (∑ i, (w i*a i) • θ i) = A • θp) :
    (∑ i, w i*a i) - A =
      (1/2 : ℝ) * ∑ i, w i*a i * ‖θ i-θp‖^2 := by
  have hin := congrArg (fun v : E => @inner ℝ _ _ θp v) hvec
  simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one] at hin
  have he : ∀ i, ‖θ i-θp‖^2 = 2 - 2*@inner ℝ _ _ θp (θ i) := by
    intro i
    rw [norm_sub_sq_real, hu i, hp, real_inner_comm (θ i) θp]
    norm_num
    ring
  simp_rw [he, mul_sub, ← mul_assoc, sum_sub_distrib]
  rw [show (∑ i, w i*a i*2*@inner ℝ _ _ θp (θ i)) =
      2*∑ i, w i*a i*@inner ℝ _ _ θp (θ i) by
        rw [mul_sum]
        apply sum_congr rfl; intro i hi; ring,
    show (∑ i, w i*a i*2) = 2*∑ i, w i*a i by
      rw [mul_sum]
      apply sum_congr rfl; intro i hi; ring, hin]
  ring

/-- Nonnegative mass increases, proved from the actual defect identity. -/
theorem refinement_scalar_le [Fintype I] (w a : I → ℝ) (θ : I → E)
    (A : ℝ) (θp : E) (hw : ∀ i, 0≤ w i) (ha : ∀ i, 0≤ a i)
    (hu : ∀ i, ‖θ i‖=1) (hp : ‖θp‖=1)
    (hvec : (∑ i, (w i*a i) • θ i) = A • θp) :
    A ≤ ∑ i, w i*a i := by
  have he := refinement_defect w a θ A θp hu hp hvec
  have hnon : 0 ≤ (1/2:ℝ)*∑ i, w i*a i * ‖θ i-θp‖^2 := by
    apply mul_nonneg (by norm_num)
    exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hw i) (ha i)) (sq_nonneg _))
  linarith

/-- Column-stochastic coefficients transport total scalar mass exactly. -/
theorem sum_refinement_columns [Fintype P] [Fintype Q] (w : P → Q → ℝ)
    (a : Q→ℝ) (hcol : ∀ q, ∑ p, w p q=1) :
    (∑ p, ∑ q, w p q * a q) = ∑ q, a q := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← sum_mul,hcol q,one_mul]

/-- Global defect identity, summing the actual per-parent weighted directions. -/
theorem global_refinement_defect [Fintype P] [Fintype Q] (w : P→Q→ℝ)
    (a : Q→ℝ) (θ : Q→E) (A : P→ℝ) (θp : P→E)
    (hcol : ∀ q, ∑ p,w p q=1) (hu : ∀ q,‖θ q‖=1)
    (hp : ∀ p,‖θp p‖=1)
    (hv : ∀ p,(∑ q,(w p q*a q) • θ q)=A p • θp p) :
    (∑ q,a q)-(∑ p,A p) =
      (1/2:ℝ)*∑ p,∑ q,w p q*a q*‖θ q-θp p‖^2 := by
  have hs := congrArg (fun f : P→ℝ => ∑ p,f p)
    (funext fun p => refinement_defect (w p) a θ (A p) (θp p) hu (hp p) (hv p))
  rw [sum_sub_distrib,sum_refinement_columns w a hcol,←mul_sum] at hs
  exact hs

/-- The exact local direction-comparison cost used in the spatial estimate.
A reference parent receiving both cells with coefficients >= c, and the
second cell no smaller than the first, pays their squared direction gap. -/
theorem direction_pair_charge {a b L M c : ℝ} (ha : 0≤ a) (hab : a≤ b)
    (hc : 0≤ c) (hL : c≤ L) (hM : c≤ M) (u v p : E) :
    (c*a/2)*‖u-v‖^2 ≤ L*a*‖u-p‖^2 + M*b*‖v-p‖^2 := by
  have htri : ‖u-v‖ ≤ ‖u-p‖+‖v-p‖ := by
    simpa [norm_sub_rev v p, sub_add_sub_cancel] using norm_add_le (u-p) (p-v)
  have hsq : ‖u-v‖^2 ≤ 2*(‖u-p‖^2+‖v-p‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg (u-v)) htri 2
    nlinarith [sq_nonneg (‖u-p‖-‖v-p‖)]
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0≤ c*a/2 by positivity)
  have h2 : c*a ≤ L*a := mul_le_mul_of_nonneg_right hL ha
  have h3 : c*a ≤ M*b := (mul_le_mul_of_nonneg_right hM ha).trans
    (mul_le_mul_of_nonneg_left hab (hc.trans hM))
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u-p‖),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v-p‖)]

end
end R17

end

/-! ## R17.MarkovRows -/

@[expose] public section

namespace R17
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι]

def rowPush (u : ι→ℝ) (P : ι→ι→ℝ) : ι→ℝ :=
  fun j => ∑ i,u i*P i j

def RowStochastic (P : ι→ι→ℝ) : Prop :=
  (∀ i j,0≤ P i j) ∧ (∀ i,∑ j,P i j=1)

def rowL1 (u v : ι→ℝ) : ℝ := ∑ i,|u i-v i|

theorem rowPush_nonneg {u : ι→ℝ} {P : ι→ι→ℝ}
    (hu : ∀i,0≤ u i) (hP : RowStochastic P) :
    ∀j,0≤ rowPush u P j := by
  intro j
  exact sum_nonneg (fun i _ => mul_nonneg (hu i) (hP.1 i j))

theorem rowPush_mass (u : ι→ℝ) {P : ι→ι→ℝ}
    (hP : RowStochastic P) : (∑ j,rowPush u P j)=∑ i,u i := by
  unfold rowPush
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,hP.2 i,mul_one]

theorem rowL1_triangle (u v w : ι→ℝ) :
    rowL1 u w≤ rowL1 u v+rowL1 v w := by
  unfold rowL1
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simpa [sub_add_sub_cancel] using abs_add_le (u i-v i) (v i-w i)

/-- Actual L1 contraction for stochastic rows; no stochastic positivity
assumed of the difference vector. -/
theorem rowPush_contract (u v : ι→ℝ) {P : ι→ι→ℝ} (hP:RowStochastic P) :
    rowL1 (rowPush u P) (rowPush v P)≤ rowL1 u v := by
  unfold rowL1 rowPush
  calc
    (∑ j, |(∑ i,u i*P i j)-(∑ i,v i*P i j)|)
        ≤ ∑ j,∑ i,|u i-v i| *P i j := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←sub_mul]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hP.1 i j)])
    _ = ∑ i,|u i-v i| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←mul_sum,hP.2 i,mul_one]

/-- Difference of two row arrays after averaging by a fixed nonnegative
marginal; this is the exact inequality in the path-neighborhood proof. -/
theorem rowPush_compare_rows {v : ι→ℝ} (hv : ∀i,0≤ v i) (P Q : ι→ι→ℝ) :
    rowL1 (rowPush v P) (rowPush v Q) ≤
      ∑ i,v i * (∑ j,|P i j-Q i j|) := by
  unfold rowL1 rowPush
  calc
    (∑ j,|(∑ i,v i*P i j)-(∑ i,v i*Q i j)|) ≤
        ∑ j,∑ i,v i*|P i j-Q i j| := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←mul_sub]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hv i)])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro i hi
      rw [mul_sum]

theorem rowPush_joint (u : ι→ℝ) {v : ι→ℝ} (hv : ∀i,0≤ v i)
    {P : ι→ι→ℝ} (hP : RowStochastic P) (Q : ι→ι→ℝ) :
    rowL1 (rowPush u P) (rowPush v Q) ≤
      rowL1 u v+∑ i,v i*(∑ j,|P i j-Q i j|) := by
  exact (rowL1_triangle _ (rowPush v P) _).trans
    (add_le_add (rowPush_contract u v hP) (rowPush_compare_rows hv P Q))

def marginals (P : ℕ→ι→ι→ℝ) (u : ι→ℝ) : ℕ→ι→ℝ
  | 0 => u
  | k+1 => rowPush (marginals P u k) (P k)

theorem marginals_nonneg (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤ u i) (hP : ∀n,RowStochastic (P n)) :
    ∀ k i,0 ≤ marginals P u k i := by
  intro k
  induction k with
  | zero => exact hu
  | succ k ih => exact rowPush_nonneg ih (hP k)

theorem marginals_mass (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hP : ∀n,RowStochastic (P n)) :
    ∀ k,(∑ i,marginals P u k i)=∑ i,u i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i,rowPush (marginals P u k) (P k) i)=_
    rw [rowPush_mass _ (hP k),ih]

/-- Real Markov path comparison, iterating the actual rows from two
spatial points, with the comparison marginal inserted at each level. -/
theorem marginals_compare (P Q : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤ u i) (hP : ∀n,RowStochastic (P n)) (hQ : ∀n,RowStochastic (Q n)) :
    ∀ k,rowL1 (marginals P u k) (marginals Q u k) ≤
      ∑ l∈range k,∑ i,marginals Q u l i*(∑ j,|P l i j-Q l i j|) := by
  intro k
  induction k with
  | zero => simp [marginals,rowL1]
  | succ k ih =>
    change rowL1 (rowPush (marginals P u k) (P k)) (rowPush (marginals Q u k) (Q k))≤_
    rw [sum_range_succ]
    exact (rowPush_joint _ (marginals_nonneg Q u hu hQ k) (hP k) (Q k)).trans
      (add_le_add_left ih _)

end
end R17

end

/-! ## R17.MovingBall -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual affine move of an admissible center. The endpoint in the body
is the convex combination from §3 of the paper, not a presumed feasible
center. -/
theorem translated_center_admissible
    {r ρ t ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hle : t * ε ≤ r) {b z w : E}
    (hb : ‖b‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
    ‖r • b + t • w - t • (w + ε • (b - z))‖ ≤ r * ρ := by
  have hs : 0 ≤ t * ε := mul_nonneg ht hε
  have hsub : 0 ≤ r - t * ε := sub_nonneg.mpr hle
  have he : r • b + t • w - t • (w + ε • (b - z)) =
      (r - t * ε) • b + (t * ε) • z := by
    module
  rw [he]
  calc
    ‖(r - t * ε) • b + (t * ε) • z‖
        ≤ ‖(r - t * ε) • b‖ + ‖(t * ε) • z‖ := norm_add_le _ _
    _ = (r - t * ε) * ‖b‖ + (t * ε) * ‖z‖ := by
      simp [norm_smul, Real.norm_of_nonneg hsub, Real.norm_of_nonneg hs]
    _ ≤ (r - t * ε) * ρ + (t * ε) * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hb hsub)
        (mul_le_mul_of_nonneg_left hz hs)
    _ = r * ρ := by ring

/-- The ball supporting-normal calculation in §3. For a nonzero vector
minimizing the corresponding linear functional on a genuine closed ball,
the support point is its exact antipodal point. -/
theorem ball_support_point {ρ : ℝ} (hρ : 0 < ρ) {p b : E}
    (hp : p ≠ 0) (hb : ‖b‖ ≤ ρ)
    (hmin : ∀ y : E, ‖y‖ ≤ ρ → 0 ≤ @inner ℝ _ _ p (y - b)) :
    b = (-(ρ / ‖p‖)) • p := by
  have hpN : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let y : E := (-(ρ / ‖p‖)) • p
  have hy : ‖y‖ ≤ ρ := by
    rw [show y = (-(ρ / ‖p‖)) • p by rfl, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (div_nonneg hρ.le hpN.le)]
    field_simp [hpN.ne'] <;> norm_num
  have hin := hmin y hy
  rw [inner_sub_right] at hin
  have hey : @inner ℝ _ _ p y = -(ρ * ‖p‖) := by
    dsimp [y]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpN.ne'] <;> norm_num <;> ring
  rw [hey] at hin
  have hbound : @inner ℝ _ _ p b ≤ -(ρ * ‖p‖) := by linarith
  have hn : ‖b + (ρ / ‖p‖) • p‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hρ.le hpN.le), real_inner_smul_right]
    have hbnd : @inner ℝ _ _ b p ≤ -(ρ * ‖p‖) := by simpa [real_inner_comm b p] using hbound
    have hmul := mul_le_mul_of_nonneg_left hbnd (div_nonneg hρ.le hpN.le)
    have hh : (ρ / ‖p‖) * ‖p‖ = ρ := by field_simp [hpN.ne']
    have hbr : ‖b‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg b]
    rw [show -(ρ * ‖p‖) = ‖p‖ * (-ρ) by ring, ← mul_assoc, hh] at hmul
    rw [hh]
    nlinarith
  have hz : ‖b + (ρ / ‖p‖) • p‖ = 0 := by
    nlinarith [norm_nonneg (b + (ρ / ‖p‖) • p)]
  have hv := norm_eq_zero.mp hz
  have hb' : b = -((ρ / ‖p‖) • p) := eq_neg_of_add_eq_zero_left hv
  simpa [neg_smul] using hb'

/-- Exact inward segment at a ball's support point: the length parameter
can be any t in [0,2 ρ η]. -/
theorem ball_backward_segment {ρ η t : ℝ} (hρ : 0 < ρ)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (ht' : t ≤ 2*ρ*η)
    {p w : E} (hp : p ≠ 0) (hw : ‖w‖ = 1)
    (hn : @inner ℝ _ _ p w ≤ -η * ‖p‖) :
    ‖(-(ρ / ‖p‖)) • p - t • w‖ ≤ ρ := by
  have hpN : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hb : ‖(-(ρ / ‖p‖)) • p‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hρ.le hpN.le)]
    field_simp [hpN.ne'] <;> norm_num
  have hi : ρ * η ≤ @inner ℝ _ _ ((-(ρ / ‖p‖)) • p) w := by
    rw [real_inner_smul_left]
    have hm := mul_le_mul_of_nonpos_left hn
      (neg_nonpos.mpr (div_nonneg hρ.le hpN.le))
    have hcalc : -(ρ / ‖p‖) * (-η * ‖p‖) = ρ * η := by
      field_simp [hpN.ne'] <;> norm_num <;> ring
    rw [hcalc] at hm
    exact hm
  have hsq : ‖(-(ρ / ‖p‖)) • p - t • w‖ ^ 2 ≤ ρ ^ 2 := by
    rw [norm_sub_sq_real, hb, norm_smul, Real.norm_of_nonneg ht, hw,
      mul_one, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hi ht, mul_le_mul_of_nonneg_left ht' ht]
  exact le_of_not_gt (fun hh => (not_lt_of_ge hsq) (by
    nlinarith [norm_nonneg ((-(ρ / ‖p‖)) • p - t • w)]))

/-- An actual function whose value is minimal on a convex containing body
has a nonnegative gradient in every segment reaching another body point. -/
theorem gradient_body_support [CompleteSpace E] {G : E → ℝ} {p x y : E} {S : Set E}
    (hx : x ∈ S) (hy : y ∈ S) (hconv : Convex ℝ S)
    (hmin : ∀ z ∈ S, G x ≤ G z)
    (hd : HasGradientAt G p x) :
    0 ≤ @inner ℝ _ _ p (y - x) := by
  have hlocal : IsLocalMinOn G S x := (isMinOn_iff.mpr hmin).localize
  have hcone := sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hx hy)
  have h := hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [InnerProductSpace.toDual_apply_apply] using h

end
end R17

end

/-! ## R17.BallBands -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Pointwise
noncomputable section
set_option maxHeartbeats 1500000

variable {d : ℕ} [Nonempty (Fin d)]

/-- Rescaled literal signed Euclidean ball average. -/
def unitAvg (g : X d → ℝ) (c : X d) (r : ℝ) : ℝ :=
  R136.ballAvg (fun u => g (c + r • u)) 0 1

/-- Exact change of variables (no positivity assumption on the integrand). -/
theorem unitAvg_eq_ballAvg (g : X d → ℝ) (c : X d)
    {r : ℝ} (hr : 0 < r) : unitAvg g c r = R136.ballAvg g c r := by
  unfold unitAvg R136.ballAvg
  have htrans : ∫ y in ball c r, g y ∂volume =
      ∫ w in ball (0 : X d) r, g (c+w) ∂volume := by
    have hm := measurePreserving_add_left (volume : Measure (X d)) c
    have hpre : (fun w => c+w) ⁻¹' ball c r = ball 0 r := by
      ext w; simp [mem_ball, dist_eq_norm]
    have h := hm.setIntegral_preimage_emb (measurableEmbedding_addLeft c) g (ball c r)
    rw [hpre] at h
    exact h.symm
  have hball : r • ball (0 : X d) 1 = ball 0 r := by
    rw [_root_.smul_ball hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (X d))
    (fun w => g (c+w)) (ball 0 1) hr
  simp only [finrank_euclideanSpace_fin, hball, smul_eq_mul] at hscale
  have hv : (volume (ball c r)).toReal =
      r^d * (volume (ball (0:X d) 1)).toReal := by
    rw [R136.volume_ball_scale c hr, R136.unitVolume]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [htrans, hv, hscale]
  have hp := pow_pos hr d
  field_simp [hp.ne']

lemma unitVolume_real_pos (d : ℕ) :
    0 < (volume (ball (0 : X d) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

lemma continuous_unitAvg (g : X d → ℝ) (hg : Continuous g) :
    Continuous (fun p : X d × ℝ => unitAvg g p.1 p.2) := by
  unfold unitAvg R136.ballAvg
  have hSet : ball (0 : X d) 1 =ᵐ[(volume : Measure (X d))] closedBall 0 1 := by
    exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hI : (fun p : X d × ℝ =>
      ∫ u in ball (0 : X d) 1, g (p.1+p.2 • u) ∂volume) =
      fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, g (p.1+p.2 • u) ∂volume := by
    funext p
    exact setIntegral_congr_set hSet
  have hc : Continuous (fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, g (p.1+p.2 • u) ∂volume) := by
    apply continuous_parametric_integral_of_continuous (μ := (volume : Measure (X d)))
      (f := fun p : X d × ℝ => fun u : X d => g (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
    fun_prop
  rw [← hI] at hc
  exact hc.div_const _

lemma unitAvg_lipschitz_center {g : X d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (r : ℝ) :
    LipschitzWith K (fun c => unitAvg g c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ : IntegrableOn (fun u : X d => g (x+r • u)) (ball 0 1) volume :=
    ((show Continuous (fun u : X d => g (x+r • u)) from hg.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
  have h₂ : IntegrableOn (fun u : X d => g (y+r • u)) (ball 0 1) volume :=
    ((show Continuous (fun u : X d => g (y+r • u)) from hg.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
  change |unitAvg g x r-unitAvg g y r| ≤ (K:ℝ)*dist x y
  refine (R136.ballAvg_sub_abs_le h₁ h₂).trans ?_
  have hmono :
      (∫ u in ball (0:X d) 1, |g (x+r • u)-g (y+r • u)| ∂volume) ≤
        ∫ _u in ball (0:X d) 1, (K:ℝ)*dist x y ∂volume := by
    apply setIntegral_mono_on (h₁.sub h₂).abs (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball
    intro u hu
    simpa [Real.dist_eq, dist_add_right] using hg.dist_le_mul (x+r • u) (y+r • u)
  apply (div_le_iff₀ (unitVolume_real_pos d)).mpr
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm
    (volume (ball (0:X d) 1)).toReal] at hmono
  exact hmono

/-- Actual signed restricted-radius aperture average, parameterized by all
allowed center offsets b, not by a discretization. -/
def bandParam (J : Set ℝ) (α : ℝ) : Set (ℝ × X d) :=
  J ×ˢ closedBall (0 : X d) α

def bandValue (g : X d → ℝ) (x : X d) (p : ℝ × X d) : ℝ :=
  unitAvg g (x-p.1 • p.2) p.1

def signedBand (J : Set ℝ) (α : ℝ) (g : X d → ℝ) (x : X d) : ℝ :=
  sSup (bandValue g x '' bandParam (d:=d) J α)

theorem bandValue_continuous (g : X d → ℝ) (hg : Continuous g) (x : X d) :
    Continuous (bandValue g x) := by
  unfold bandValue
  exact (continuous_unitAvg g hg).comp (show Continuous (fun p : ℝ × X d => (x-p.1 • p.2,p.1)) by fun_prop)

lemma bandParam_compact {J : Set ℝ} (hJ : IsCompact J) (α : ℝ) :
    IsCompact (bandParam (d:=d) J α) :=
  hJ.prod (isCompact_closedBall 0 α)

lemma bandParam_nonempty {J : Set ℝ} (hJ : J.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
    (bandParam (d:=d) J α).Nonempty :=
  hJ.prod ⟨0, by simpa using hα⟩

lemma band_bddAbove (g : X d → ℝ) (hg : Continuous g) {J : Set ℝ} (hJ : IsCompact J)
    (α : ℝ) (x : X d) :
    BddAbove (bandValue g x '' bandParam (d:=d) J α) :=
  (bandParam_compact hJ α).bddAbove_image (bandValue_continuous g hg x).continuousOn

lemma band_ge_value (g : X d → ℝ) (hg : Continuous g) {J : Set ℝ} (hJ : IsCompact J)
    (α : ℝ) (x : X d) {p : ℝ × X d} (hp : p∈bandParam J α) :
    bandValue g x p ≤ signedBand J α g x :=
  le_csSup (band_bddAbove g hg hJ α x) ⟨p,hp,rfl⟩

/-- A maximizing pair exists for every actual x and any nonempty compact
radius band with nonnegative aperture. No regularity is assumed of the
set of maximizing parameters. -/
theorem band_exists_maximizer (g : X d → ℝ) (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (x : X d) :
    ∃ p ∈ bandParam J α, signedBand J α g x = bandValue g x p := by
  obtain ⟨p,hp,hm⟩ := (bandParam_compact (d:=d) hJ α).exists_isMaxOn
    (bandParam_nonempty hJn hα) (bandValue_continuous g hg x).continuousOn
  refine ⟨p,hp,le_antisymm ?_ (band_ge_value g hg hJ α x hp)⟩
  apply csSup_le ((bandParam_nonempty (d:=d) hJn hα).image _)
  rintro t ⟨q,hq,rfl⟩
  exact hm hq

/-- Genuine all-center signed band is Lipschitz whenever the input is
Lipschitz, with the SAME constant. -/
theorem signedBand_lipschitz {g : X d → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) : LipschitzWith K (signedBand J α g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have haux : ∀ a b : X d, signedBand J α g a-signedBand J α g b ≤ (K:ℝ)*dist a b := by
    intro a b
    obtain ⟨p,hp,ha⟩ := band_exists_maximizer g hg.continuous hJ hJn hα a
    have hb := band_ge_value g hg.continuous hJ α b hp
    have hc := (unitAvg_lipschitz_center hg p.1).dist_le_mul (a-p.1 • p.2) (b-p.1 • p.2)
    have hcd : bandValue g a p-bandValue g b p ≤ (K:ℝ)*dist a b := by
      unfold bandValue
      have hh : |unitAvg g (a-p.1 • p.2) p.1-unitAvg g (b-p.1 • p.2) p.1| ≤
          (K:ℝ)*dist a b := by simpa [Real.dist_eq, dist_sub_right] using hc
      exact (le_abs_self _).trans hh
    rw [ha]
    linarith
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have h := haux y x
    rw [dist_comm] at h
    linarith
  · exact haux x y

/-- At any actual maximizing pair, the same average is available at every
point of the genuine containing closed ball. -/
theorem band_maximizer_body_min (g : X d → ℝ) (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) {α : ℝ} {x : X d} {p : ℝ × X d}
    (hp : p∈bandParam J α) (hr : 0< p.1)
    (hm : signedBand J α g x = bandValue g x p) :
    ∀ y ∈ closedBall (x-p.1 • p.2) (p.1*α), signedBand J α g x≤ signedBand J α g y := by
  intro y hy
  let c := x-p.1 • p.2
  let b' := p.1⁻¹ • (y-c)
  have hb' : ‖b'‖ ≤ α := by
    rw [show b' = p.1⁻¹ • (y-c) by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have h : ‖y-c‖≤ p.1*α := by simpa [mem_closedBall,dist_eq_norm,c] using hy
    apply (inv_mul_le_iff₀ hr).mpr h
  let p' : ℝ × X d := (p.1,b')
  have hp' : p'∈bandParam J α := ⟨hp.1,by simpa [p',mem_closedBall,dist_zero_right] using hb'⟩
  have havg : bandValue g y p' = bandValue g x p := by
    unfold bandValue
    have hcenter : y-p.1 • b' = c := by
      simp [b', smul_smul, hr.ne']
    simpa [p',c] using congrArg (fun t => unitAvg g t p.1) hcenter
  rw [hm,←havg]
  exact band_ge_value g hg hJ α y hp'

end
end R17

end

/-! ## R17.BallBandGradient -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {d : ℕ} [Nonempty (Fin d)]

/-- The actual gradient of a finite-radius band at a nonzero gradient point is
the inward supporting normal of EVERY actual maximizing ball of centers. -/
theorem band_maximizer_normal {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) {α : ℝ} (hα : 0<α)
    {x p : X d} (hgrad : HasGradientAt (signedBand J α g) p x) (hpn : p≠0)
    {par : ℝ × X d} (hp : par∈bandParam J α) (hr : 0< par.1)
    (hm : signedBand J α g x=bandValue g x par) :
    x-(x-par.1 • par.2)=(-(par.1*α/‖p‖)) • p := by
  let c := x-par.1 • par.2
  let ρ := par.1*α
  have hc : x-c=par.1 • par.2 := by dsimp [c]; abel
  have hb : ‖x-c‖≤ρ := by
    rw [hc,norm_smul, Real.norm_of_nonneg hr.le]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have ht := hp.2
    simpa [bandParam,mem_closedBall,dist_zero_right] using ht
  have hx : x∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hb
  have hmin : ∀ y∈closedBall c ρ, signedBand J α g x≤ signedBand J α g y :=
    band_maximizer_body_min g hg hJ hp hr hm
  have hsup : ∀ z : X d, ‖z‖≤ρ → 0≤@inner ℝ _ _ p (z-(x-c)) := by
    intro z hz
    have hy : c+z∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hz
    have H := gradient_body_support hx hy (convex_closedBall c ρ) hmin hgrad
    have he : c+z-x=z-(x-c) := by abel
    rw [←he]
    exact H
  exact ball_support_point (mul_pos hr hα) hpn hb hsup

/-- Geometric no-rise part of the one-sided ordering in Lemma 3.1:
at a later actual maximizing point and a negative directional derivative,
move the earlier point into the same ball of admissibility. -/
theorem band_order_backward {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    (rmin : ℝ) (hrmin : 0< rmin) (hsub : J⊆Set.Ici rmin)
    {α : ℝ} (hα : 0<α)
    {x p w : X d} (hgrad : HasGradientAt (signedBand J α g) p x)
    (hp : p≠0) (hw : ‖w‖=1) {η t : ℝ} (hη : 0≤η) (ht : 0≤ t)
    (ht' : t≤2*rmin*α*η)
    (hn : @inner ℝ _ _ p w≤ -η*‖p‖) :
    signedBand J α g x≤ signedBand J α g (x-t • w) := by
  obtain ⟨par,hpar,hm⟩ := band_exists_maximizer g hg hJ hJn hα.le x
  have ha : rmin≤ par.1:=hsub hpar.1
  have hr : 0< par.1:=hrmin.trans_le ha
  have ht'' : t≤2*(par.1*α)*η := by
    have hmul : 2*rmin*α*η≤2*par.1*α*η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hα.le) hη
    linarith
  have hnrm := band_maximizer_normal hg hJ hα hgrad hp hpar hr hm
  have hback := ball_backward_segment (ρ:=par.1*α) (η:=η) (t:=t)
    (mul_pos hr hα) hη ht ht'' hp hw hn
  have hmem : x-t • w∈closedBall (x-par.1 • par.2) (par.1*α) := by
    rw [mem_closedBall,dist_eq_norm]
    have he : x-t • w-(x-par.1 • par.2)=x-(x-par.1 • par.2)-t • w := by abel
    rw [he,hnrm]
    exact hback
  exact band_maximizer_body_min g hg hJ hpar hr hm _ hmem

/-- Differentiability a.e. for the actual (continuum-parameter) signed band. -/
theorem signedBand_ae_differentiable {g : X d→ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {J : Set ℝ} (hJ : IsCompact J)
    (hJn : J.Nonempty) {α : ℝ} (hα : 0≤α) :
    ∀ᵐ x ∂(volume : Measure (X d)), DifferentiableAt ℝ (signedBand J α g) x :=
  (signedBand_lipschitz hg hJ hJn hα).ae_differentiableAt

/-- Equality of gradients for an actual active component of a maximum,
as used in §5's maximizing-component argument. -/
theorem equal_gradient_of_touching {G H : X d→ℝ} {x p q : X d}
    (hG : HasGradientAt G p x) (hH : HasGradientAt H q x)
    (h : ∀ y,G y≥ H y) (hx : G x=H x) : p=q := by
  have hm : IsLocalMin (fun y=>G y-H y) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ)
    · apply isMinOn_iff.mpr
      intro y _
      rw [hx,sub_self]
      exact sub_nonneg.mpr (h y)
    · exact univ_mem
  have hder := hm.hasFDerivAt_eq_zero (hG.hasFDerivAt.sub hH.hasFDerivAt)
  have hh : InnerProductSpace.toDual ℝ (X d) p =
      InnerProductSpace.toDual ℝ (X d) q := sub_eq_zero.mp hder
  exact (InnerProductSpace.toDual ℝ (X d)).injective hh

end
end R17

end
