module
public import Gap.Core.Hamilton.Equations

/-! # Spatial logarithmic derivatives of the heat profile -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat.Hamilton

variable {n : ℕ} {t r : ℝ}

def R (n k : ℕ) (t r : ℝ) := series n 0 k t r / series n 0 0 t r
def D (n k : ℕ) (t r : ℝ) := series n 1 k t r / series n 0 0 t r

def w (n : ℕ) := R n 1
def p (n : ℕ) (t r : ℝ) := R n 2 t r - w n t r ^ 2
def q (n : ℕ) (t r : ℝ) := R n 3 t r - 3*w n t r*p n t r - w n t r ^ 3
def s (n : ℕ) (t r : ℝ) := R n 4 t r - 4*w n t r*q n t r - 3*p n t r ^ 2 -
    6*w n t r ^ 2*p n t r - w n t r ^ 4

theorem nz (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) : series n 0 0 t r ≠ 0 :=
  (profile_pos hn ht hr).ne'

theorem cont_R (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) (k : ℕ) :
    ContinuousAt (fun z : ℝ × ℝ => R n k z.1 z.2) (t,r) :=
  (series_continuousAt hn 0 k ht r).div (series_continuousAt hn 0 0 ht r) (nz hn ht hr)

theorem dr_R (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) (k : ℕ) :
    HasDerivAt (R n k t) (R n (k+1) t r - R n k t r * w n t r) r := by
  have h := nz hn ht hr
  have he := (series_deriv_r hn 0 k ht r).div (series_deriv_r hn 0 0 ht r) h
  convert he using 1
  · rfl
  · unfold w R
    simp only [Nat.reduceAdd]
    field_simp

theorem dt_R (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) (k : ℕ) :
    HasDerivAt (fun v => R n k v r) (D n k t r - R n k t r * D n 0 t r) t := by
  have h := nz hn ht hr
  have he := (series_deriv_t hn 0 k ht r).div (series_deriv_t hn 0 0 ht r) h
  convert he using 1
  · rfl
  · unfold D R
    simp only [Nat.reduceAdd]
    field_simp

theorem dr_w (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (w n t) (p n t r) r := by
  simpa only [w,p,pow_two,Nat.reduceAdd] using dr_R hn ht hr 1

theorem dr_p (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (p n t) (q n t r) r := by
  convert (dr_R hn ht hr 2).sub ((dr_w hn ht hr).pow 2) using 1
  · rfl
  · simp only [q,p,Nat.reduceAdd,Nat.cast_ofNat]
    ring

theorem dr_q (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (q n t) (s n t r) r := by
  have dw := dr_w hn ht hr
  convert ((dr_R hn ht hr 3).sub ((dw.const_mul 3).mul (dr_p hn ht hr))).sub
    (dw.pow 3) using 1
  · rfl
  · simp only [s,q,p,Nat.reduceAdd,Nat.cast_ofNat]
    ring

end YauGap.Heat.Hamilton
