module

public import R136.BVStrongApproximation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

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

/-! ## R17.DyadicHats -/

@[expose] public section

namespace R17
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

/-- The genuine one-dimensional piecewise-linear hat. -/
def hat (x : ℝ) : ℝ := max 0 (1-|x|)

lemma hat_nonneg (x:ℝ) : 0≤ hat x := le_max_left _ _
lemma hat_le_one (x:ℝ) : hat x≤1 := by
  apply max_le (by norm_num)
  linarith [abs_nonneg x]
lemma hat_eq_zero_of_one_le_abs {x:ℝ} (h:1≤|x|) : hat x=0 := by
  unfold hat
  rw [max_eq_left]
  linarith

/-- Exact adjacent-scale hat refinement, for every real argument. This is
literal interpolation, not a stipulated partition identity. -/
theorem hat_dyadic_refine (x:ℝ) :
    hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) := by
  have hneg : ∀ y:ℝ,hat (-y)=hat y := by intro y; simp [hat,abs_neg]
  suffices h : ∀ x:ℝ,0≤ x → hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) by
    by_cases hx:0≤ x
    · exact h x hx
    · have H:=h (-x) (by linarith)
      rw [hneg,show 2*(-x)=-(2*x) by ring,
        show -(2*x)-1=-(2*x+1) by ring,
        show -(2*x)+1=-(2*x-1) by ring,hneg,hneg,hneg] at H
      linarith
  intro y hy
  have hz : hat (2*y+1)=0 := by
    apply hat_eq_zero_of_one_le_abs
    rw [abs_of_nonneg (by linarith : 0≤2*y+1)]
    linarith
  rw [hz,mul_zero,add_zero]
  by_cases h1 : y≤1/2
  · have hA : hat y=1-y := by
      rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
    have hB : hat (2*y)=1-2*y := by
      rw [hat,abs_of_nonneg (by linarith : 0≤2*y),max_eq_right (by linarith)]
    have hC : hat (2*y-1)=2*y := by
      rw [hat,abs_of_nonpos (by linarith : 2*y-1≤0)]
      rw [max_eq_right (by linarith)]
      ring
    rw [hA,hB,hC];ring
  · by_cases h2:y≤1
    · have hA : hat y=1-y := by
        rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)]
        linarith
      have hC : hat (2*y-1)=2-2*y := by
        rw [hat,abs_of_nonneg (by linarith : 0≤2*y-1)]
        rw [max_eq_right (by linarith)]
        ring
      rw [hA,hB,hC];ring
    · have hA : hat y=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg hy];linarith
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)];linarith
      have hC : hat (2*y-1)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y-1)];linarith
      rw [hA,hB,hC];ring

/-- The two nonzero hats at any real grid phase sum to exactly one. -/
theorem hat_partition_two {x:ℝ} (hx0:0≤ x) (hx1:x≤1) :
    hat x+hat (x-1)=1 := by
  rw [hat,hat,abs_of_nonneg hx0,abs_of_nonpos (by linarith : x-1≤0)]
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

/-- Outside the two integer neighbors of the floor, every real grid hat
is zero. -/
theorem hat_grid_zero_other (x:ℝ) (p:ℤ)
    (hp : p ≠ ⌊x⌋) (hp' : p ≠ ⌊x⌋+1) : hat (x-(p:ℝ))=0 := by
  apply hat_eq_zero_of_one_le_abs
  have h0 : (⌊x⌋:ℝ)≤ x := Int.floor_le x
  have h1 : x<(⌊x⌋:ℝ)+1 := Int.lt_floor_add_one x
  by_cases hh:p<⌊x⌋
  · have hq : p+1≤⌊x⌋ := hh
    have hq' : (p:ℝ)+1≤(⌊x⌋:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonneg (by linarith : 0≤ x-(p:ℝ))]
    linarith
  · have hq : ⌊x⌋+2≤ p := by omega
    have hq' : (⌊x⌋:ℝ)+2≤(p:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonpos (by linarith : x-(p:ℝ)≤0)]
    linarith

theorem hat_grid_partition_finset (x:ℝ) (F:Finset ℤ)
    (h0 : ⌊x⌋∈F) (h1 : ⌊x⌋+1∈F) :
    ∑ p∈F,hat (x-(p:ℝ))=1 := by
  have hsub : ({⌊x⌋,⌊x⌋+1}:Finset ℤ)⊆F := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  rw [←sum_subset hsub (fun p hp hpn=>hat_grid_zero_other x p
    (by intro he;apply hpn;simp [he]) (by intro he;apply hpn;simp [he]))]
  rw [sum_insert (by simp),sum_singleton]
  have H:=hat_partition_two (x:=x-(⌊x⌋:ℝ)) (by linarith [Int.floor_le x])
    (by linarith [Int.lt_floor_add_one x])
  push_cast
  convert H using 1 <;> congr 1 <;> ring

end
end R17

end

/-! ## R17.TensorHats -/

@[expose] public section

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

def childShift (j:Fin 3):ℤ := if j=0 then -1 else if j=1 then 0 else 1
def childWeight (j:Fin 3):ℝ := if j=1 then 1 else 1/2
lemma childWeight_pos (j:Fin 3):0< childWeight j := by unfold childWeight;split_ifs <;> norm_num
lemma childShift_abs_le (j:Fin 3):|((childShift j:ℤ):ℝ)|≤1 := by
  fin_cases j <;> norm_num [childShift]

/-- Literal scaled 1D hat refinement at every real point. -/
theorem hat_scaled_refine {s:ℝ} (hs:s≠0) (p:ℤ) (x:ℝ) :
    hat (x/s-p)=∑ j:Fin 3, childWeight j*hat (x/(s/2)-((2*p+childShift j:ℤ):ℝ)) := by
  rw [Fin.sum_univ_three]
  have h0 : (0:Fin 3) ≠ 1 := by decide
  have h1 : (1:Fin 3) ≠ 0 := by decide
  have h2 : (2:Fin 3) ≠ 0 := by decide
  have h3 : (2:Fin 3) ≠ 1 := by decide
  simp [childWeight,childShift,h0,h1,h2,h3,Int.cast_add,Int.cast_mul]
  have h : x/(s/2)=2*(x/s) := by field_simp <;> ring
  rw [h]
  have ha : 2*(x/s)-(2*(p:ℝ)+(-1))=2*(x/s-p)+1 := by ring
  have hb : 2*(x/s)-(2*(p:ℝ))=2*(x/s-p) := by ring
  have hc : 2*(x/s)-(2*(p:ℝ)+1)=2*(x/s-p)-1 := by ring
  rw [ha,hb,hc]
  linarith [hat_dyadic_refine (x/s-p)]

/-- The actual multidimensional product hat of source §4.1. -/
def tensorHat {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d):ℝ :=
    ∏ i,hat (x i/s-p i)

def fineChild {d:ℕ} (p:Fin d→ℤ) (j:Fin d→Fin 3):Fin d→ℤ :=
  fun i=>2*p i+childShift (j i)
def fineWeight {d:ℕ} (j:Fin d→Fin 3):ℝ := ∏ i,childWeight (j i)

theorem tensorHat_nonneg {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d) :
    0≤ tensorHat s p x :=
  prod_nonneg (fun _ _=>hat_nonneg _)

theorem fineWeight_nonneg {d:ℕ} (j:Fin d→Fin 3):0≤ fineWeight j :=
  prod_nonneg (fun _ _=>(childWeight_pos _).le)

/-- Exact tensor-product adjacent-level refinement, not an abstract λ
hypothesis. Every fine child center has the source interpolation weight. -/
theorem tensorHat_refine {d:ℕ} {s:ℝ} (hs:s≠0) (p:Fin d→ℤ) (x:X d) :
    tensorHat s p x=∑ j:Fin d→Fin 3, fineWeight j*tensorHat (s/2) (fineChild p j) x := by
  unfold tensorHat
  simp_rw [hat_scaled_refine hs (p _) (x _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j hj
  simp only [fineWeight,fineChild,prod_mul_distrib]

/-- Fine-level hat nonzero implies parent hat nonzero. Hence the
topological support of the fine hat lies in the topological support of
the true parent, used for genuine zero-mass cancellations. -/
theorem fineHat_support_subset {d:ℕ} {s:ℝ} (hs:0< s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    Function.support (tensorHat (s/2) (fineChild p j)) ⊆
      Function.support (tensorHat s p) := by
  intro x hx
  change (∏ i,hat (x i/(s/2)-(fineChild p j i)))≠0 at hx
  change (∏ i,hat (x i/s-p i))≠0
  apply prod_ne_zero_iff.mpr
  intro i hi
  have hn := (prod_ne_zero_iff.mp hx) i hi
  have hf : |x i/(s/2)-(fineChild p j i)|<1 := by
    by_contra! H
    exact hn (hat_eq_zero_of_one_le_abs H)
  have he : x i/s-p i=(1/2:ℝ)*(x i/(s/2)-(fineChild p j i))+
      (1/2:ℝ)*(childShift (j i):ℤ) := by
    dsimp [fineChild];push_cast;field_simp [hs.ne'];ring
  have hh : |x i/s-p i|<1 := by
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith [childShift_abs_le (j i)]
  unfold hat
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hh) (le_max_right _ _))

theorem fineHat_tsupport_subset {d:ℕ} {s:ℝ} (hs:0< s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    tsupport (tensorHat (s/2) (fineChild p j))⊆tsupport (tensorHat s p) :=
  closure_mono (fineHat_support_subset hs p j)

end
end R17

end

/-! ## R17.GridPartition -/

@[expose] public section

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Actual finite tensor-product grid partition on every x when the
coordinate boxes contain its two neighboring integers. The finite family
can be chosen uniformly on any bounded support. -/
theorem tensorHat_partition_finite {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (x:X d) (h0:∀ i,⌊x i/s⌋∈F i) (h1:∀i,⌊x i/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p x=1 := by
  unfold tensorHat
  rw [←Finset.prod_univ_sum F (fun i j=>hat (x i/s-(j:ℝ)))]
  simp_rw [hat_grid_partition_finset _ _ (h0 _) (h1 _)]
  simp

/-- Every actual tensor-grid hat has support in the coordinate cell
expanded by one mesh width. -/
theorem tensorHat_support_coordinate {d:ℕ} {s:ℝ} (hs:0< s)
    {p:Fin d→ℤ} {x:X d} (hx:tensorHat s p x≠0) :
    ∀i,|x i-s*(p i:ℝ)|< s := by
  intro i
  have h : hat (x i/s-p i)≠0:=by
    exact (prod_ne_zero_iff.mp hx) i (mem_univ _)
  have ht : |x i/s-p i|<1 := by by_contra! hn;exact h (hat_eq_zero_of_one_le_abs hn)
  have hEq : x i-s*(p i:ℝ)=s*(x i/s-p i):=by field_simp <;> ring
  rw [hEq,abs_mul,abs_of_pos hs]
  simpa using mul_lt_mul_of_pos_left ht hs

/-- Exact parent-grid column sum from the true parent hats evaluated at a
fine lattice point, not a stochastic hypothesis. -/
theorem actual_interpolation_column {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (q:Fin d→ℤ) (h0:∀ i,⌊((s/2)*(q i:ℝ))/s⌋∈F i)
    (h1:∀ i,⌊((s/2)*(q i:ℝ))/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p
      (WithLp.toLp 2 (fun i=>(s/2)*(q i:ℝ)))=1 := by
  apply tensorHat_partition_finite
  · simpa only [PiLp.toLp_apply] using h0
  · simpa only [PiLp.toLp_apply] using h1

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

