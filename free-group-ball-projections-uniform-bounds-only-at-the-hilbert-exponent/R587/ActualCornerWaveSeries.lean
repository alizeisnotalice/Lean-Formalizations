module
public import R587.ActualCornerWaveCoefficients
@[expose] public section
noncomputable section
namespace R587
open Complex Polynomial
open Polynomial.Chebyshev

theorem blaschkeCoeff_linear_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1):
    Summable (fun m:ℕ=>((m:ℝ)+1)*|blaschkeCoeff δ m|):=by
  let r:ℝ:=1-δ
  have hr:0≤r:=by dsimp [r];linarith
  have hr1:r<1:=by dsimp [r];linarith
  have H:Summable (fun m:ℕ=>((m:ℝ)+1)*r^m):=(geometric_succ_first hr hr1).summable
  have H₀:Summable (fun m:ℕ=>r^m):=summable_geometric_of_lt_one hr hr1
  apply (summable_nat_add_iff 1).mp
  have H':Summable (fun m:ℕ=>(1-r^2)*(((m:ℝ)+1)*r^m+r^m)):=(H.add H₀).mul_left _
  convert H' using 1
  funext m
  simp only [blaschkeCoeff,Nat.cast_add,Nat.cast_one,abs_neg,abs_mul]
  change ((m:ℝ)+1+1)*(|1-r^2| * |r^m|)=_
  rw [abs_of_nonneg (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)] :0≤1-r^2),
    abs_of_nonneg (pow_nonneg hr m)]
  ring

theorem cornerWaveCoeff_linear_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Summable (fun m:ℕ=>((m:ℝ)+1)*‖cornerWaveCoeff δ α β m‖):=by
  apply Summable.of_nonneg_of_le (fun _=>by positivity) ?_ ((blaschkeCoeff_linear_summable hδ hδ1).mul_left 2)
  intro m
  exact (mul_le_mul_of_nonneg_left (cornerWaveCoeff_bound δ α β m) (by positivity)).trans_eq (by ring)

def cornerWaveF (δ α β:ℝ)(z:ℂ):ℂ:=
  blaschkeWave δ (toeplitzPhase (-α)*z)+blaschkeWave δ (toeplitzPhase (-β)*z)

theorem cornerWaveF_hasSum {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ){z:ℂ}(hz:‖z‖=1):
    HasSum (fun m=>cornerWaveCoeff δ α β m*z^m) (cornerWaveF δ α β z):=by
  have H:= (blaschke_geometric_coeff hδ hδ1 (z:=toeplitzPhase (-α)*z) (by rw [norm_mul,toeplitzPhase_norm,hz,mul_one])).add
    (blaschke_geometric_coeff hδ hδ1 (z:=toeplitzPhase (-β)*z) (by rw [norm_mul,toeplitzPhase_norm,hz,mul_one]))
  unfold cornerWaveF
  convert H using 1
  funext m
  simp [cornerWaveCoeff,mul_pow]
  ring

theorem cornerWaveP_summable {δ σ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hσ:0≤σ)(hσ1:σ≤1)(α β t:ℝ){x:ℝ}(hx:x∈Set.Icc (-1:ℝ) 1):
    Summable (fun m:ℕ=>cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ)):=by
  apply Summable.of_norm_bounded ((cornerWaveCoeff_linear_summable hδ hδ1 α β).mul_left 2)
  intro m
  rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m hx) (norm_nonneg _)).trans_eq (by ring)

theorem cornerWaveU_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ){x:ℝ}(hx:x∈Set.Icc (-1:ℝ) 1):
    Summable (fun m:ℕ=>cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval x:ℝ):ℂ)):=by
  apply Summable.of_norm_bounded (cornerWaveCoeff_linear_summable hδ hδ1 α β)
  intro m
  rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cornerU_uniform m hx) (norm_nonneg _)).trans_eq (by ring)

def cornerWavePScalar (σ δ α β t x:ℝ):ℂ:=
  1+2*∑'m:ℕ,cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ)

def cornerWaveUScalar (δ α β t x:ℝ):ℂ:=
  1+2*∑'m:ℕ,cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval x:ℝ):ℂ)

theorem cornerU_phase_identity (m:ℕ)(θ:ℝ)(hθ:Real.sin θ≠0):
    (2:ℂ)*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ)=
      (1-Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ))*toeplitzPhase θ^m+
      (1+Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ))*toeplitzPhase (-θ)^m:=by
  have hU:=U_real_cos θ (m:ℤ)
  push_cast at hU
  rw [show ((m:ℝ)+1)*θ=(m:ℝ)*θ+θ by ring,Real.sin_add] at hU
  have hRe (u:ℝ):(toeplitzPhase u).re=Real.cos u:=by simp [toeplitzPhase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hIm (u:ℝ):(toeplitzPhase u).im=Real.sin u:=by
    simp [toeplitzPhase,Complex.exp_im,Complex.mul_re,Complex.mul_im,←Complex.ofReal_sin]
  have hp (u:ℝ):toeplitzPhase u^m=toeplitzPhase ((m:ℝ)*u):=by
    unfold toeplitzPhase
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hp,hp,show (m:ℝ)*(-θ)=-((m:ℝ)*θ) by ring]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,Complex.ofReal_re,Complex.ofReal_im,hRe,hIm,
      Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      Real.cos_neg,Real.sin_neg]
    field_simp
    linear_combination 2*hU
  · simp only [Complex.mul_im,Complex.mul_re,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      hRe,hIm,Complex.add_im,Complex.sub_im,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.I_re,Complex.I_im,Real.cos_neg,Real.sin_neg]
    ring

theorem cornerWaveUScalar_formula {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β t θ:ℝ)(hθ:Real.sin θ≠0):
    cornerWaveUScalar δ α β t (Real.cos θ)=
      1+(1-Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ))*cornerWaveF δ α β (toeplitzPhase (t+θ))+
        (1+Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ))*cornerWaveF δ α β (toeplitzPhase (t-θ)):=by
  have H:=cornerWaveU_summable hδ hδ1 α β t ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩
  let A:ℂ:=1-Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ)
  let B:ℂ:=1+Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ)
  have hPlus:HasSum (fun m=>A*(cornerWaveCoeff δ α β m*toeplitzPhase (t+θ)^m))
      (A*cornerWaveF δ α β (toeplitzPhase (t+θ))):=
    (cornerWaveF_hasSum hδ hδ1 α β (toeplitzPhase_norm _)).mul_left A
  have hMinus:HasSum (fun m=>B*(cornerWaveCoeff δ α β m*toeplitzPhase (t-θ)^m))
      (B*cornerWaveF δ α β (toeplitzPhase (t-θ))):=
    (cornerWaveF_hasSum hδ hδ1 α β (toeplitzPhase_norm _)).mul_left B
  have he:∀m:ℕ,2*(cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ))=
    A*(cornerWaveCoeff δ α β m*toeplitzPhase (t+θ)^m)+B*(cornerWaveCoeff δ α β m*toeplitzPhase (t-θ)^m):=by
    intro m
    rw [show (2:ℂ)*(cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ))=
      cornerWaveCoeff δ α β m*toeplitzPhase t^m*(2*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ)) by ring,
      cornerU_phase_identity m θ hθ,show t-θ=t+(-θ) by ring,←toeplitzPhase_mul_add,←toeplitzPhase_mul_add,mul_pow,mul_pow]
    unfold A B
    ring
  have hSum:=hPlus.add hMinus
  simp_rw [←he] at hSum
  have hE:2*(∑'m:ℕ,cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((U ℝ (m:ℤ)).eval (Real.cos θ):ℝ):ℂ))=
    A*cornerWaveF δ α β (toeplitzPhase (t+θ))+B*cornerWaveF δ α β (toeplitzPhase (t-θ)):=by
    rw [←tsum_mul_left,hSum.tsum_eq]
  unfold cornerWaveUScalar
  rw [hE]
  unfold A B
  ring

end R587
