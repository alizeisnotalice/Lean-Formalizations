module
public import R587.ActualTracePositivePair
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
@[expose] public section
noncomputable section
namespace R587
open Set Complex
open scoped CStarAlgebra ComplexOrder
open NormedSpace

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem traceExp_imag_unitary {L:A}(hL:IsSelfAdjoint L)(t:ℝ):
    exp ((Complex.I*(t:ℂ))•L)∈unitary A:=by
  letI : NormedAlgebra ℚ A:=NormedAlgebra.restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp only [star_smul,star_mul,show star L=L from hL,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  rw [mul_neg,mul_comm (t:ℂ) Complex.I,neg_smul]

theorem traceExp_split (L:A)(z:ℂ):
    exp (z•L)=exp ((z.re:ℂ)•L)*exp ((Complex.I*(z.im:ℂ))•L):=by
  letI : NormedAlgebra ℚ A:=NormedAlgebra.restrictScalars ℚ ℂ A
  have he:z=(z.re:ℂ)+Complex.I*(z.im:ℂ):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  conv_lhs=>rw [he,add_smul,exp_add_of_commute ((Commute.refl L).smul_left _ |>.smul_right _)]

theorem traceExp_imag_norm_le {L:A}(hL:IsSelfAdjoint L)(t:ℝ):
    ‖exp ((Complex.I*(t:ℂ))•L)‖≤1:=CStarRing.norm_le_one_of_mem_unitary (traceExp_imag_unitary hL t)

theorem traceExp_re_norm_le {L:A}(hL:IsSelfAdjoint L)(z:ℂ):
    ‖exp (z•L)‖≤‖exp ((z.re:ℂ)•L)‖:=by
  rw [traceExp_split]
  exact (norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left (traceExp_imag_norm_le hL z.im) (norm_nonneg _))

theorem traceExp_re_nonneg {L:A}(hL:IsSelfAdjoint L)(t:ℝ):0≤exp ((t:ℂ)•L):=by
  apply IsSelfAdjoint.exp_nonneg
  change star ((t:ℂ)•L)=_
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,show star L=L from hL]

def traceStripFunction (τ:ComplexTracialState A)(L M C:A)(z:ℂ):ℂ:=
  τ.complexTrace (exp (z•L)*C*exp ((1-z)•M))

theorem traceStrip_differentiable (τ:ComplexTracialState A)(L M C:A):
    Differentiable ℂ (traceStripFunction τ L M C):=by
  unfold traceStripFunction
  exact τ.complexTrace.differentiable.comp (by
    have hL:=differentiable_exp_smul_const ℂ L
    have hM: Differentiable ℂ (fun z:ℂ=>exp ((1-z)•M)):=
      (differentiable_exp_smul_const ℂ M).comp (by fun_prop : Differentiable ℂ (fun z:ℂ=>1-z))
    exact (hL.mul_const C).mul hM)

theorem traceStrip_bounded (τ:ComplexTracialState A){L M C:A}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M):
    BddAbove ((norm∘traceStripFunction τ L M C)''Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  let f:ℝ→ℝ:=fun t=>‖exp ((t:ℂ)•L)‖
  let g:ℝ→ℝ:=fun t=>‖exp ((t:ℂ)•M)‖
  have hf:Continuous f:=(differentiable_exp_smul_const ℂ L).continuous.comp Complex.continuous_ofReal |>.norm
  have hg:Continuous g:=(differentiable_exp_smul_const ℂ M).continuous.comp Complex.continuous_ofReal |>.norm
  obtain ⟨B,hB⟩:=((isCompact_Icc (a:=0) (b:=1)).image hf).bddAbove
  obtain ⟨D,hD⟩:=((isCompact_Icc (a:=0) (b:=1)).image hg).bddAbove
  have hB₀:0≤B:=(norm_nonneg _).trans (hB ⟨0,by simp,rfl⟩)
  have hD₀:0≤D:=(norm_nonneg _).trans (hD ⟨0,by simp,rfl⟩)
  refine ⟨‖τ.complexTrace‖*(B*‖C‖*D),?_⟩
  rintro r ⟨z,hz,rfl⟩
  have hz':z.re∈Icc (0:ℝ) 1:=hz
  have hz'':(1-z).re∈Icc (0:ℝ) 1:=by simp only [Complex.sub_re,Complex.one_re];exact ⟨by linarith [hz'.2],by linarith [hz'.1]⟩
  have hLB:‖exp (z•L)‖≤B:=(traceExp_re_norm_le hL z).trans (hB ⟨z.re,hz',rfl⟩)
  have hMD:‖exp ((1-z)•M)‖≤D:=(traceExp_re_norm_le hM (1-z)).trans (hD ⟨(1-z).re,hz'',rfl⟩)
  change ‖τ.complexTrace (exp (z•L)*C*exp ((1-z)•M))‖≤_
  apply (τ.complexTrace.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hLB (norm_nonneg C))) hMD (norm_nonneg _) (mul_nonneg hB₀ (norm_nonneg C)))

theorem traceStrip_left (τ:ComplexTracialState A){L M C:A}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hC:‖C‖≤1){z:ℂ}(hz:z.re=0):
    ‖traceStripFunction τ L M C z‖≤τ.realTrace (exp M):=by
  let U:=exp ((Complex.I*(z.im:ℂ))•L)
  let V:=exp ((Complex.I*((1-z).im:ℂ))•M)
  have hU:‖U‖≤1:=traceExp_imag_norm_le hL _
  have hV:‖V‖≤1:=traceExp_imag_norm_le hM _
  have he₁:exp (z•L)=U:=by rw [traceExp_split,hz,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  have he₂:exp ((1-z)•M)=exp M*V:=by
    rw [traceExp_split,Complex.sub_re,Complex.one_re,hz,sub_zero,Complex.ofReal_one,one_smul]
  have hNorm:‖V*(U*C)‖≤1:=(norm_mul_le _ _).trans
    (by calc
      _≤1*(‖U‖*‖C‖):=mul_le_mul hV (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
      _≤1:=by rw [one_mul];exact mul_le_one₀ hU (norm_nonneg _) hC)
  unfold traceStripFunction
  rw [he₁,he₂,τ.tracial (U*C) (exp M*V),mul_assoc]
  exact (tracialTrace_pos_mul_bound τ (hM.exp_nonneg) _).trans
    (by simpa using mul_le_mul_of_nonneg_left hNorm (τ.realTrace.nonneg hM.exp_nonneg))

theorem traceStrip_right (τ:ComplexTracialState A){L M C:A}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hC:‖C‖≤1){z:ℂ}(hz:z.re=1):
    ‖traceStripFunction τ L M C z‖≤τ.realTrace (exp L):=by
  let U:=exp ((Complex.I*(z.im:ℂ))•L)
  let V:=exp ((Complex.I*((1-z).im:ℂ))•M)
  have hU:‖U‖≤1:=traceExp_imag_norm_le hL _
  have hV:‖V‖≤1:=traceExp_imag_norm_le hM _
  have he₁:exp (z•L)=exp L*U:=by rw [traceExp_split,hz,Complex.ofReal_one,one_smul]
  have he₂:exp ((1-z)•M)=V:=by
    rw [traceExp_split,Complex.sub_re,Complex.one_re,hz,sub_self,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  have hNorm:‖U*(C*V)‖≤1:=(norm_mul_le _ _).trans
    (by calc
      _≤1*(‖C‖*‖V‖):=mul_le_mul hU (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
      _≤1:=by rw [one_mul];exact mul_le_one₀ hC (norm_nonneg _) hV)
  unfold traceStripFunction
  rw [he₁,he₂,mul_assoc,mul_assoc]
  exact (tracialTrace_pos_mul_bound τ (hL.exp_nonneg) _).trans
    (by simpa using mul_le_mul_of_nonneg_left hNorm (τ.realTrace.nonneg hL.exp_nonneg))

/-- Genuine tracial three-lines inequality with bounded intervening
contraction; the trace powers occur with exactly the dual exponents. -/
theorem tracialTrace_strip (τ:ComplexTracialState A){L M C:A}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hC:‖C‖≤1){t:ℝ}(ht:t∈Icc 0 1):
    ‖τ.complexTrace (exp ((t:ℂ)•L)*C*exp (((1-t:ℝ):ℂ)•M))‖≤
      (τ.realTrace (exp M))^(1-t)*(τ.realTrace (exp L))^t:=by
  have H:=Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=traceStripFunction τ L M C) (z:=(t:ℂ)) (l:=0) (u:=1) (by norm_num)
    (show (t:ℂ)∈Complex.HadamardThreeLines.verticalClosedStrip 0 1 from by simpa [Complex.HadamardThreeLines.verticalClosedStrip] using ht)
    (traceStrip_differentiable τ L M C).diffContOnCl
    (traceStrip_bounded τ hL hM)
    (fun z hz=>traceStrip_left τ hL hM hC hz)
    (fun z hz=>traceStrip_right τ hL hM hC hz)
  simpa [traceStripFunction] using H

end R587
