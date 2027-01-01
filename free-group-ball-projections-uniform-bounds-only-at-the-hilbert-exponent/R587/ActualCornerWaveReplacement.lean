module
public import R587.ActualCornerWaveSeries
@[expose] public section
noncomputable section
namespace R587
open Complex Polynomial
open Polynomial.Chebyshev

def cornerWaveA (σ:ℝ):ℝ:=(1-σ)/(Real.sqrt (1+σ))
def cornerWaveB (σ:ℝ):ℝ:=σ/(Real.sqrt (1+σ))

theorem cornerP_U_replacement (σ θ:ℝ)(m:ℕ):
    (cornerScalarPoly σ (m+1)).eval (Real.cos θ)=
      cornerWaveA σ*(U ℝ ((m+1:ℕ):ℤ)).eval (Real.cos θ)+
      2*cornerWaveB σ*Real.cos (((m:ℝ)+1)*θ):=by
  have H:=congrArg (Polynomial.eval (Real.cos θ)) (two_mul_T_eq_U_sub_U ℝ (((m+1:ℕ):ℤ)-2))
  rw [show (((m+1:ℕ):ℤ)-2+2)=((m+1:ℕ):ℤ) by omega] at H
  rw [eval_sub,eval_mul,eval_ofNat,T_real_cos] at H
  push_cast at H
  rw [cornerScalarPoly_succ_eval]
  unfold cornerWaveA cornerWaveB
  calc
    _=(1-σ)/(Real.sqrt (1+σ))*(U ℝ ((m+1:ℕ):ℤ)).eval (Real.cos θ)+
      σ/(Real.sqrt (1+σ))*((U ℝ ((m+1:ℕ):ℤ)).eval (Real.cos θ)-(U ℝ (((m+1:ℕ):ℤ)-2)).eval (Real.cos θ)):=by ring
    _=_:=by
      have he:(U ℝ ((m+1:ℕ):ℤ)).eval (Real.cos θ)-(U ℝ (((m+1:ℕ):ℤ)-2)).eval (Real.cos θ)=
          2*Real.cos (((m:ℝ)+1)*θ):=by push_cast;linarith
      rw [he]
      ring

theorem toeplitzPhase_pow_nat (u:ℝ)(m:ℕ):toeplitzPhase u^m=toeplitzPhase ((m:ℝ)*u):=by
  unfold toeplitzPhase
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem toeplitzPhase_pair_cos (θ:ℝ)(m:ℕ):
    toeplitzPhase θ^m+toeplitzPhase (-θ)^m=(((2*Real.cos ((m:ℝ)*θ):ℝ):ℂ)):=by
  rw [toeplitzPhase_pow_nat,toeplitzPhase_pow_nat,show (m:ℝ)*(-θ)=-((m:ℝ)*θ) by ring]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re]
    have hRe (u:ℝ):(toeplitzPhase u).re=Real.cos u:=by simp [toeplitzPhase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    rw [hRe,hRe,Real.cos_neg];ring
  · simp only [Complex.add_im,Complex.ofReal_im]
    have hIm (u:ℝ):(toeplitzPhase u).im=Real.sin u:=by simp [toeplitzPhase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
    rw [hIm,hIm,Real.sin_neg];ring

theorem cornerWavePScalar_replacement {δ σ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hσ:0≤σ)(hσ1:σ≤1)
    (α β t θ:ℝ):
    cornerWavePScalar σ δ α β t (Real.cos θ)-cornerWaveUScalar δ α β t (Real.cos θ)=
      ((cornerWaveA σ-1:ℝ):ℂ)*(cornerWaveUScalar δ α β t (Real.cos θ)-1-2*cornerWaveCoeff δ α β 0)+
      2*(cornerWaveB σ:ℂ)*(cornerWaveF δ α β (toeplitzPhase (t+θ))+cornerWaveF δ α β (toeplitzPhase (t-θ))-2*cornerWaveCoeff δ α β 0):=by
  let c:=cornerWaveCoeff δ α β
  let P:=fun m:ℕ=>c m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval (Real.cos θ):ℝ):ℂ)
  let U₀:=fun m:ℕ=>c m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ)
  let F₁:=fun m:ℕ=>c m*toeplitzPhase (t+θ)^m
  let F₂:=fun m:ℕ=>c m*toeplitzPhase (t-θ)^m
  have hX:Real.cos θ∈Set.Icc (-1:ℝ) 1:=⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩
  have hP:Summable P:=cornerWaveP_summable hδ hδ1 hσ hσ1 α β t hX
  have hU:Summable U₀:=cornerWaveU_summable hδ hδ1 α β t hX
  have hF₁:HasSum F₁ (cornerWaveF δ α β (toeplitzPhase (t+θ))):=cornerWaveF_hasSum hδ hδ1 α β (toeplitzPhase_norm _)
  have hF₂:HasSum F₂ (cornerWaveF δ α β (toeplitzPhase (t-θ))):=cornerWaveF_hasSum hδ hδ1 α β (toeplitzPhase_norm _)
  have hPT:HasSum (fun m=>P (m+1)) ((∑'m,P m)-c 0):=by
    have H:=(hasSum_nat_add_iff' 1).mpr hP.hasSum
    simpa [P,cornerScalarPoly] using H
  have hUT:HasSum (fun m=>U₀ (m+1)) ((∑'m,U₀ m)-c 0):=by
    have H:=(hasSum_nat_add_iff' 1).mpr hU.hasSum
    simpa [U₀,U_zero] using H
  have hF₁T:HasSum (fun m=>F₁ (m+1)) (cornerWaveF δ α β (toeplitzPhase (t+θ))-c 0):=by
    simpa [F₁] using (hasSum_nat_add_iff' 1).mpr hF₁
  have hF₂T:HasSum (fun m=>F₂ (m+1)) (cornerWaveF δ α β (toeplitzPhase (t-θ))-c 0):=by
    simpa [F₂] using (hasSum_nat_add_iff' 1).mpr hF₂
  have H:∀m:ℕ,P (m+1)=(cornerWaveA σ:ℂ)*U₀ (m+1)+(cornerWaveB σ:ℂ)*(F₁ (m+1)+F₂ (m+1)):=by
    intro m
    dsimp [P,U₀,F₁,F₂]
    rw [cornerP_U_replacement,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
      show t-θ=t+(-θ) by ring,←toeplitzPhase_mul_add,←toeplitzPhase_mul_add,mul_pow,mul_pow]
    have he:(toeplitzPhase θ^(m+1)+toeplitzPhase (-θ)^(m+1))=2*((Real.cos (((m:ℝ)+1)*θ):ℝ):ℂ):=by
      simpa only [Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_ofNat] using toeplitzPhase_pair_cos θ (m+1)
    rw [show (((m+1:ℕ):ℤ))=(m:ℤ)+1 by omega]
    linear_combination -(cornerWaveB σ:ℂ)*c (m+1)*toeplitzPhase t^(m+1)*he
  have hS:HasSum (fun m=>P (m+1))
      ((cornerWaveA σ:ℂ)*((∑'m,U₀ m)-c 0)+(cornerWaveB σ:ℂ)*
      ((cornerWaveF δ α β (toeplitzPhase (t+θ))-c 0)+(cornerWaveF δ α β (toeplitzPhase (t-θ))-c 0))):=by
    simp_rw [H]
    exact (hUT.mul_left _).add ((hF₁T.add hF₂T).mul_left _)
  have hEq:=hPT.unique hS
  change (1+2*(∑'m,P m))-(1+2*(∑'m,U₀ m))=
      ((cornerWaveA σ-1:ℝ):ℂ)*((1+2*(∑'m,U₀ m))-1-2*c 0)+_ 
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination 2*hEq

end R587
