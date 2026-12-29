module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section

def diagonalEntropyPhi (x:ℝ):ℝ:=x*Real.log x-x+1
def diagonalEntropyC:ℝ:=Real.log 2-1/2

theorem diagonalEntropyC_pos:0<diagonalEntropyC:=by
  have H:=Real.log_lt_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by positivity) (by norm_num)
  rw[Real.log_inv] at H
  norm_num at H
  unfold diagonalEntropyC
  linarith

theorem diagonalEntropyPhi_nonneg {x:ℝ}(hx:0≤x):0≤diagonalEntropyPhi x:=by
  rcases eq_or_lt_of_le hx with rfl|hx
  · simp[diagonalEntropyPhi]
  have H:=Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw[Real.log_inv] at H
  have H':x*(-Real.log x)≤x*(x⁻¹-1):=mul_le_mul_of_nonneg_left H hx.le
  rw[mul_sub,mul_inv_cancel₀ hx.ne'] at H'
  unfold diagonalEntropyPhi
  linarith

theorem diagonalEntropyPhi_large {x:ℝ}(hx:2<x):diagonalEntropyC*x≤diagonalEntropyPhi x:=by
  have hx0:0<x:=by linarith
  have H:=diagonalEntropyPhi_nonneg (show 0≤x/2 by positivity)
  unfold diagonalEntropyPhi at H ⊢
  rw[Real.log_div hx0.ne' (by norm_num:(2:ℝ)≠0)] at H
  unfold diagonalEntropyC
  nlinarith only[H,hx]

theorem diagonalEntropy_scalar_step {ι:Type*}(S:Finset ι)(w q:ι→ℝ)(W p:ℝ)
    (hw:∀i∈S,0≤w i)(hq:∀i∈S,0≤q i)(hW:0≤W)(hp:0≤p)
    (hws:∑i∈S,w i=W)(hps:∑i∈S,w i*q i=W*p):
    diagonalEntropyC*(∑i∈S,if 2*p<q i then w i*q i else 0)≤
      (∑i∈S,w i*q i*Real.log (q i))-W*p*Real.log p:=by
  by_cases hpz:p=0
  · have hzero:∀i∈S,w i*q i=0:=by
      intro i hi
      have H:=Finset.single_le_sum (fun j hj=>mul_nonneg (hw j hj) (hq j hj)) hi
      rw[hps,hpz,mul_zero] at H
      exact le_antisymm H (mul_nonneg (hw i hi) (hq i hi))
    have hL:(∑i∈S,if 2*p<q i then w i*q i else 0)=0:=Finset.sum_eq_zero (fun i hi=>by simp[hzero i hi])
    have hR:(∑i∈S,w i*q i*Real.log (q i))=0:=Finset.sum_eq_zero (fun i hi=>by rw[hzero i hi,zero_mul])
    rw[hL,hR,hpz];simp
  have hp0:0<p:=lt_of_le_of_ne hp (Ne.symm hpz)
  have hStep:∀i∈S,diagonalEntropyC*(if 2*p<q i then w i*q i else 0)≤
      w i*p*diagonalEntropyPhi (q i/p):=by
    intro i hi
    by_cases H:2*p<q i
    · rw[ite_eq_left H]
      have H':2<q i/p:=(lt_div_iff₀ hp0).mpr H
      have hh:=mul_le_mul_of_nonneg_left (diagonalEntropyPhi_large H') (mul_nonneg (hw i hi) hp)
      have he:w i*p*(diagonalEntropyC*(q i/p))=diagonalEntropyC*(w i*q i):=by field_simp
      rwa[he] at hh
    · rw[ite_eq_right H,mul_zero]
      exact mul_nonneg (mul_nonneg (hw i hi) hp) (diagonalEntropyPhi_nonneg (div_nonneg (hq i hi) hp))
  rw[Finset.mul_sum]
  refine (Finset.sum_le_sum hStep).trans_eq ?_
  have hExact:∀i∈S,w i*p*diagonalEntropyPhi (q i/p)=
      w i*q i*Real.log (q i)-w i*q i*Real.log p-w i*q i+w i*p:=by
    intro i hi
    rcases eq_or_lt_of_le (hq i hi) with hz|hP
    · simp[←hz,diagonalEntropyPhi]
    · unfold diagonalEntropyPhi
      rw[Real.log_div hP.ne' hp0.ne']
      field_simp
      skip
  rw[Finset.sum_congr rfl hExact,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,←Finset.sum_mul,hps,hws]
  ring
end
end R532
