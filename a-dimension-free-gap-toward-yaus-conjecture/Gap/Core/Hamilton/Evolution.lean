module
public import Gap.Core.Hamilton.LogDerivatives

/-! # Time evolution of the two logarithmic derivatives -/

@[expose] public noncomputable section
namespace YauGap.Heat.Hamilton
variable {n : ℕ} {t r : ℝ}

def wt (n : ℕ) (t r : ℝ) := D n 1 t r - w n t r * D n 0 t r
def pt (n : ℕ) (t r : ℝ) := D n 2 t r - R n 2 t r * D n 0 t r - 2*w n t r*wt n t r

theorem dt_w (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (fun v => w n v r) (wt n t r) t := dt_R hn ht hr 1

theorem dt_p (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    HasDerivAt (fun v => p n v r) (pt n t r) t := by
  convert (dt_R hn ht hr 2).sub ((dt_w hn ht hr).pow 2) using 1
  · rfl
  · simp [pt]

theorem D0 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*D n 0 t r = a r*R n 2 t r + m n*b r*w n t r := by
  unfold D w R
  rw [← mul_div_assoc,eq0 hn ht]
  ring

theorem D1 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*D n 1 t r =
      a r*R n 3 t r + (m n+2)*b r*R n 2 t r - m n*w n t r := by
  unfold D w R
  rw [← mul_div_assoc,eq1 hn ht]
  ring

theorem D2 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*D n 2 t r =
      a r*R n 4 t r + (m n+4)*b r*R n 3 t r - (2*m n+2)*R n 2 t r := by
  unfold D R
  rw [← mul_div_assoc,eq2 hn ht]
  ring

theorem evolution_w (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*wt n t r = a r*q n t r + ((m n+2)*b r+2*a r*w n t r)*p n t r +
      2*b r*w n t r ^ 2 - m n*w n t r := by
  unfold wt
  rw [mul_sub,mul_left_comm _ (w n t r),D0 hn ht,D1 hn ht]
  unfold q p
  ring

theorem evolution_p (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ)*pt n t r = a r*s n t r + ((m n+4)*b r+2*a r*w n t r)*q n t r +
      2*a r*p n t r ^ 2 + 8*b r*w n t r*p n t r - (2*m n+2)*p n t r - 2*w n t r ^ 2 := by
  unfold pt
  rw [mul_sub,mul_sub,mul_left_comm _ (R n 2 t r),mul_left_comm _ (2*w n t r),
    D0 hn ht,D2 hn ht,evolution_w hn ht]
  unfold s q p
  ring

end YauGap.Heat.Hamilton
