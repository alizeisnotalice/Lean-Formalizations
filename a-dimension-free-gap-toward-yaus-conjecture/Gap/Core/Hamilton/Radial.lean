module
public import Gap.Core.Hamilton.Evolution

/-! # Radial and transverse eigenvalues of the scaled logarithmic Hessian -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat.Hamilton
variable {n : ℕ} {t r : ℝ}

def W (n : ℕ) (t r : ℝ) := b r * w n t r
def H (n : ℕ) (t r : ℝ) := a r * p n t r + b r * w n t r
def Hr (n : ℕ) (t r : ℝ) := a r * q n t r + 3*b r*p n t r - w n t r
def Hrr (n : ℕ) (t r : ℝ) := a r * s n t r + 5*b r*q n t r - 4*p n t r
def Ht (n : ℕ) (t r : ℝ) := a r * pt n t r + b r * wt n t r

theorem dr_W (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (W n t) (b r*p n t r - w n t r) r := by
  convert (db r).mul (dr_w hn ht hr) using 1
  · rfl
  · ring

theorem dr_H (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (H n t) (Hr n t r) r := by
  convert ((da r).mul (dr_p hn ht hr)).add (dr_W hn ht hr) using 1
  · rfl
  · unfold Hr; ring

theorem dr_Hr (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (Hr n t) (Hrr n t r) r := by
  convert (((da r).mul (dr_q hn ht hr)).add
    (((db r).const_mul 3).mul (dr_p hn ht hr))).sub (dr_w hn ht hr) using 1
  · rfl
  · unfold Hrr; ring

theorem dt_H (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (fun v => H n v r) (Ht n t r) t :=
  ((dt_p hn ht hr).const_mul (a r)).add ((dt_w hn ht hr).const_mul (b r))

theorem cont_H (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    ContinuousAt (fun z : ℝ × ℝ => H n z.1 z.2) (t,r) := by
  have ha := (da r).continuousAt.comp (continuousAt_snd (p := (t,r)))
  have hb := (db r).continuousAt.comp (continuousAt_snd (p := (t,r)))
  have hw := cont_R hn ht hr 1
  have hp := (cont_R hn ht hr 2).sub (hw.pow 2)
  exact (ha.mul hp).add (hb.mul hw)

theorem evolution_H (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*Ht n t r = a r*Hrr n t r + (m n*b r+2*a r*w n t r)*Hr n t r +
        2*H n t r ^ 2 - (m n-1)/2*p n t r := by
  unfold Ht
  rw [mul_add,mul_left_comm _ (a r),mul_left_comm _ (b r),evolution_w hn ht,evolution_p hn ht]
  unfold Hrr Hr H a b
  ring

end YauGap.Heat.Hamilton
