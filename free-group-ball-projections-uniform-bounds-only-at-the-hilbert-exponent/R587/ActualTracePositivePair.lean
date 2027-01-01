module
public import R587.ActualFreeVarianceUniform
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def selfadjointPart (x:A):A:=(1/2:ℝ)•(x+star x)

theorem selfadjointPart_self (x:A):IsSelfAdjoint (selfadjointPart x):=by
  change star ((1/2:ℝ)•(x+star x))=_
  simp [selfadjointPart,add_comm,star_smul,star_trivial]

theorem selfadjointPart_norm_le (x:A):‖selfadjointPart x‖≤‖x‖:=by
  rw [selfadjointPart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  have H:=norm_add_le x (star x)
  rw [norm_star] at H
  linarith

theorem selfadjointPart_le (x:A):selfadjointPart x≤‖x‖•1:=by
  have H:=(selfadjointPart_self x).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at H
  exact H.trans (smul_le_smul_of_nonneg_right (selfadjointPart_norm_le x) zero_le_one)

theorem selfadjointPart_trace (τ:ComplexTracialState A)(x:A):
    τ.realTrace (selfadjointPart x)=(τ.complexTrace x).re:=by
  unfold selfadjointPart
  rw [τ.realTrace.map_smul,τ.realTrace.map_add,←τ.re_eq,←τ.re_eq,τ.star_eq]
  simp [Complex.star_def]
  ring

theorem tracialTrace_re_pos_mul_bound (τ:ComplexTracialState A){P:A}(hP:0≤P)(C:A):
    (τ.complexTrace (P*C)).re≤τ.realTrace P*‖C‖:=by
  let R:=freeSqrt P
  have hR:star R=R:=(freeSqrt_nonneg hP).isSelfAdjoint
  have hRR:R*R=P:=freeSqrt_sq hP
  have hEq:τ.complexTrace (P*C)=τ.complexTrace (R*C*R):=by
    rw [τ.tracial (R*C) R,←mul_assoc,hRR]
  have hP' : selfadjointPart (R*C*R)=R*selfadjointPart C*R:=by
    unfold selfadjointPart
    simp only [star_mul,hR,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    simp only [mul_assoc]
  have H:=star_left_conjugate_le_conjugate (selfadjointPart_le C) R
  rw [hR,mul_smul_comm,mul_one,smul_mul_assoc,hRR] at H
  have ht:=τ.realTrace.monotone H
  rw [←hP',selfadjointPart_trace,τ.realTrace.map_smul,←hEq,mul_comm] at ht
  exact ht

/-- Genuine absolute trace pairing against an arbitrary positive operator;
no commutativity of P and C is assumed. -/
theorem tracialTrace_pos_mul_bound (τ:ComplexTracialState A){P:A}(hP:0≤P)(C:A):
    ‖τ.complexTrace (P*C)‖≤τ.realTrace P*‖C‖:=by
  let w:=τ.complexTrace (P*C)
  by_cases hw:w=0
  · change ‖w‖≤_
    rw [hw,norm_zero]
    exact mul_nonneg (τ.realTrace.nonneg hP) (norm_nonneg _)
  let z:ℂ:=star w/(‖w‖:ℂ)
  have hn:0<‖w‖:=norm_pos_iff.mpr hw
  have hz:‖z‖=1:=by
    unfold z
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
  have hzw:z*w=(‖w‖:ℂ):=by
    unfold z
    rw [div_mul_eq_mul_div,mul_comm (star w) w,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [show (‖w‖:ℂ)≠0 by exact_mod_cast hn.ne']
  have H:=tracialTrace_re_pos_mul_bound τ hP (z•C)
  rw [mul_smul_comm,map_smul,smul_eq_mul] at H
  change (z*w).re≤_ at H
  rw [hzw,Complex.ofReal_re,norm_smul,hz,one_mul] at H
  exact H

end R587
