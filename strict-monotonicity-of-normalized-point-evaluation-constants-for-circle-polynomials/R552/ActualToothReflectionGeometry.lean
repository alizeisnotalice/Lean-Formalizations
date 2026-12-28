module
public import R552.ActualToothQShift
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothReflection (c : ℝ) (w : ℂ) : ℂ := ((2*c:ℝ):ℂ)-conj w

theorem toothReflection_re (c : ℝ) (w : ℂ) : (toothReflection c w).re=2*c-w.re := by simp [toothReflection]
theorem toothReflection_im (c : ℝ) (w : ℂ) : (toothReflection c w).im=w.im := by simp [toothReflection]
theorem toothReflection_continuous (c : ℝ) : Continuous (toothReflection c) :=
  continuous_const.sub Complex.continuous_conj
theorem toothReflection_involutive (c : ℝ) : Function.Involutive (toothReflection c) := by
  intro z; apply Complex.ext <;> simp [toothReflection_re,toothReflection_im]

theorem toothReflection_arc {c d : ℝ} {w : ℂ} (hw : w∈toothArc d) : toothReflection c w∈toothArc (2*c-d) := by
  have hre : (toothReflection c w).re-(2*c-d)=-(w.re-d) := by rw [toothReflection_re]; ring
  change _ ∧ _
  rw [hre,toothReflection_im,abs_neg,Real.cos_neg]
  exact hw

theorem actual_toothCenter_bounds {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) :
    Real.pi≤toothCenter p j.val ∧ toothCenter p j.val≤toothPeriod n p-Real.pi := by
  have hp : 0<(p:ℝ) := by linarith [p.2]
  have hj : (j.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  unfold toothCenter toothPeriod toothSlope
  constructor
  · nlinarith [show 0≤Real.pi*p*j.val by positivity]
  · nlinarith [mul_le_mul_of_nonneg_left hj (show 0≤Real.pi*p by positivity)]

theorem actual_toothCenter_increasing_gap {n : ℕ} (p : StrictExponent) {i j : Fin (n+1)}
    (h : j < i) : Real.pi<toothCenter p i.val-toothCenter p j.val := by
  have h1 : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by exact h)
  have hp := p.2
  unfold toothCenter
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤Real.pi*p by positivity),Real.pi_pos]

theorem actual_arc_right_strip_indices {n : ℕ} (p : StrictExponent) (j i : Fin (n+1)) (k : ℤ) {w : ℂ}
    (hw : w∈toothArc (toothCenter p i.val+(k:ℝ)*toothPeriod n p))
    (hs : w.re∈Icc (toothCenter p j.val) (toothCenter p j.val+toothPeriod n p)) :
    k=0 ∨ (k=1 ∧ i≤j) := by
  let T := toothPeriod n p
  have hT := toothPeriod_pos n p
  have hi := actual_toothCenter_bounds p i
  have hj := actual_toothCenter_bounds p j
  have h : -(Real.pi/2)<w.re-(toothCenter p i.val+(k:ℝ)*T) ∧
      w.re-(toothCenter p i.val+(k:ℝ)*T)<Real.pi/2 := abs_lt.mp hw.1
  have h0 : 0≤k := by
    by_contra! H
    have H' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right H' hT.le
    change toothCenter p j.val≤w.re ∧ w.re≤toothCenter p j.val+T at hs
    change Real.pi≤toothCenter p i.val ∧ toothCenter p i.val≤T-Real.pi at hi
    change Real.pi≤toothCenter p j.val ∧ toothCenter p j.val≤T-Real.pi at hj
    linarith [Real.pi_pos]
  have h1 : k≤1 := by
    by_contra! H
    have H' : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
    have hm := mul_le_mul_of_nonneg_right H' hT.le
    change toothCenter p j.val≤w.re ∧ w.re≤toothCenter p j.val+T at hs
    change Real.pi≤toothCenter p i.val ∧ toothCenter p i.val≤T-Real.pi at hi
    change Real.pi≤toothCenter p j.val ∧ toothCenter p j.val≤T-Real.pi at hj
    linarith [Real.pi_pos]
  rcases (show k=0 ∨ k=1 by omega) with H|H
  · exact Or.inl H
  · refine Or.inr ⟨H,?_⟩
    by_contra! H'
    have hg := actual_toothCenter_increasing_gap p H'
    rw [H,Int.cast_one,one_mul] at h
    change toothCenter p j.val≤w.re ∧ w.re≤toothCenter p j.val+T at hs
    linarith [Real.pi_pos]

theorem actual_arc_left_strip_indices {n : ℕ} (p : StrictExponent) (j i : Fin (n+1)) (k : ℤ) {w : ℂ}
    (hw : w∈toothArc (toothCenter p i.val+(k:ℝ)*toothPeriod n p))
    (hs : w.re∈Icc (toothCenter p j.val-toothPeriod n p) (toothCenter p j.val)) :
    k= -1 ∨ (k=0 ∧ i≤j) := by
  let T := toothPeriod n p
  have hshift : w+(T:ℂ)∈toothArc (toothCenter p i.val+((k+1:ℤ):ℝ)*T) := by
    have h : (w+(T:ℂ)).re-(toothCenter p i.val+((k+1:ℤ):ℝ)*T)=w.re-(toothCenter p i.val+(k:ℝ)*T) := by
      simp [Complex.add_re]; ring
    change _ ∧ _
    rw [h,Complex.add_im,Complex.ofReal_im,add_zero]
    exact hw
  have hs' : (w+(T:ℂ)).re∈Icc (toothCenter p j.val) (toothCenter p j.val+T) := by
    change toothCenter p j.val≤(w+(T:ℂ)).re ∧ (w+(T:ℂ)).re≤toothCenter p j.val+T
    simp only [Complex.add_re,Complex.ofReal_re]
    change toothCenter p j.val-T≤w.re ∧ w.re≤toothCenter p j.val at hs
    constructor <;> linarith
  rcases actual_arc_right_strip_indices p j i (k+1) hshift hs' with H|⟨H,hij⟩
  · left; omega
  · right; exact ⟨by omega,hij⟩

theorem actual_arc_reflect_matching {n : ℕ} (p : StrictExponent) (j i : Fin (n+1))
    (hj : 2*j.val≤n) (hi : i≤j) :
    ∃ l : Fin (n+1), 2*toothCenter p j.val-toothCenter p i.val=toothCenter p l.val := by
  let l : Fin (n+1) := ⟨2*j.val-i.val,by omega⟩
  have hle : i.val≤2*j.val := by have H : i.val≤j.val := hi; omega
  refine ⟨l,?_⟩
  unfold toothCenter l
  rw [Nat.cast_sub hle]
  push_cast
  ring
end R552
