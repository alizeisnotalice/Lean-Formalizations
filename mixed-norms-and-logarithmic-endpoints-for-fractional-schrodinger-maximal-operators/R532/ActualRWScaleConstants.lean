module
public import R532.ActualRWScaleInduction

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwNice_change_scale {δ δ' s t C:ℝ}(D:RWNiceData δ s t C)(h:δ=δ'):
    RWNiceData δ' s t C where
  P:=D.P
  R:=D.R
  M:=D.M
  P_nonempty:=D.P_nonempty
  M_pos:=D.M_pos
  points_unit:=by simpa only [h] using D.points_unit
  incidence:=by simpa only [h] using D.incidence
  slope:=by simpa only [h] using D.slope
  degree:=D.degree
  pointGrowth:=by simpa only [h] using D.pointGrowth
  tubeGrowth:=by simpa only [h] using D.tubeGrowth

def rwRichFactor (A B L:ℝ):ℕ→ℝ
  | 0 => 1
  | n+1 =>A*L^(4*n+3)+(B+1)*L^2*rwRichFactor A B L n

theorem rwRichFactor_ge_one {A B L:ℝ}(hA:0≤A)(hB:0≤B)(hL:1≤L)(n:ℕ):
    1≤rwRichFactor A B L n:=by
  induction n with
  |zero=>rfl
  |succ n ih=>
    rw [rwRichFactor]
    have hL2:1≤L^2:=one_le_pow₀ hL
    have hB1:1≤B+1:=by linarith
    have hFG:1≤(B+1)*L^2*rwRichFactor A B L n:=one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB1 hL2) ih
    exact hFG.trans (le_add_of_nonneg_left (by positivity))

theorem rwRichFactor_poly {A B L K:ℝ}(hA:0≤A)(hB:0≤B)(hL:1≤L)(hK:A+B+1≤K)(n:ℕ):
    rwRichFactor A B L n≤K^(n+1)*L^(6*n+2):=by
  have hK1:1≤K:=by linarith
  have hL0:0≤L:=zero_le_one.trans hL
  have hK0:0≤K:=zero_le_one.trans hK1
  induction n with
  |zero=>
    rw [rwRichFactor]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hL)
  |succ n ih=>
    rw [rwRichFactor]
    have hL₁:L^(4*n+3)≤L^(6*(n+1)+2):=pow_le_pow_right₀ hL (by omega)
    have hL₂:L^(2+(6*n+2))≤L^(6*(n+1)+2):=pow_le_pow_right₀ hL (by omega)
    have hKp:1≤K^(n+1):=one_le_pow₀ hK1
    have hFirst:A*L^(4*n+3)≤A*(K^(n+1)*L^(6*(n+1)+2)):=
      mul_le_mul_of_nonneg_left (hL₁.trans (by exact
        (mul_le_mul_of_nonneg_right hKp (by positivity)).trans_eq' (one_mul _))) hA
    have hSecond:(B+1)*L^2*rwRichFactor A B L n≤(B+1)*(K^(n+1)*L^(6*(n+1)+2)):=by
      calc
        _≤(B+1)*L^2*(K^(n+1)*L^(6*n+2)):=mul_le_mul_of_nonneg_left ih (by positivity)
        _=(B+1)*(K^(n+1)*L^(2+(6*n+2))):=by rw [pow_add];ring
        _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL₂ (by positivity)) (by positivity)
    calc
      _≤A*(K^(n+1)*L^(6*(n+1)+2))+(B+1)*(K^(n+1)*L^(6*(n+1)+2)):=add_le_add hFirst hSecond
      _=(A+B+1)*(K^(n+1)*L^(6*(n+1)+2)):=by ring
      _≤K*(K^(n+1)*L^(6*(n+1)+2)):=mul_le_mul_of_nonneg_right hK (by positivity)
      _=_:=by rw [show n+1+1=n+1+1 by rfl,pow_succ];ring

def rwRichConst (A B L C:ℝ)(S n:ℕ):ℝ:=C^2*(S:ℝ)*rwRichFactor A B L n

theorem rwRichConst_coarse_le {A B L C:ℝ}(hA:0≤A)(hB:0≤B)(hL:1≤L)(S n:ℕ):
    rwRichConst A B L (C*L) S n≤rwRichConst A B L C S (n+1):=by
  unfold rwRichConst
  rw [rwRichFactor]
  have hF:=rwRichFactor_ge_one hA hB hL n
  have hX: L^2*rwRichFactor A B L n≤(B+1)*L^2*rwRichFactor A B L n:=by
    have H:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤B+1 by linarith)
      (show 0≤L^2*rwRichFactor A B L n by positivity)
    simpa only [one_mul,mul_assoc] using H
  have hY:=hX.trans (le_add_of_nonneg_left (show 0≤A*L^(4*n+3) by positivity))
  convert mul_le_mul_of_nonneg_left hY (show 0≤C^2*(S:ℝ) by positivity) using 1 <;> ring

theorem rwRichConst_step {A B L C:ℝ}(hA:0≤A)(hB:0≤B)(hL:1≤L)(S n:ℕ):
    A*C^2*(S:ℝ)*L^(4*n+3)+B*rwRichConst A B L (C*L) S n≤rwRichConst A B L C S (n+1):=by
  unfold rwRichConst
  rw [rwRichFactor]
  have hF:=rwRichFactor_ge_one hA hB hL n
  have H:0≤C^2*(S:ℝ)*L^2*rwRichFactor A B L n:=by positivity
  have he: C^2*(S:ℝ)*(A*L^(4*n+3)+(B+1)*L^2*rwRichFactor A B L n)-
    (A*C^2*(S:ℝ)*L^(4*n+3)+B*((C*L)^2*(S:ℝ)*rwRichFactor A B L n))=
      C^2*(S:ℝ)*L^2*rwRichFactor A B L n:=by ring
  linarith only [he,H]

end
end R532
