module
public import R532.ActualCFJLZLocalPairing

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace

theorem iteratedDeriv_conj_real (m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(j:ℕ):
    iteratedDeriv j (fun x=>conj (m x))=fun x=>conj (iteratedDeriv j m x):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext x
    have hd:HasDerivAt (iteratedDeriv j m) (deriv (iteratedDeriv j m) x) x:=
      ((hm.differentiable_iteratedDeriv j (by simp)) x).hasDerivAt
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd).deriv

theorem actual_local_dual_kernel_bound (N:ℕ)(D M:ℝ)(hD:0 ≤ D)(hM:0 ≤ M):
    ∃C:ℝ,0 ≤ C∧∀(φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
      (k t:ℝ)(hk:1 ≤ k)(ht:|t| ≤ k^2)
      (hMD:∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m x‖ ≤ D*k^j)
      (hP:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → |iteratedDeriv j φ x| ≤ M),
      ∀y,(2*Real.pi*|y|)^N*‖𝓕⁻ (localDualPacket φ hφ m hm (0,t)) y‖ ≤ C*k^(2*N):=by
  obtain ⟨B,hB,hq⟩:=actualLocalTestPacket_derivative N D hD
  obtain ⟨C,hC,hKernel⟩:=actual_local_fourier_kernel_bound N B M hB hM
  refine ⟨C,hC,?_⟩
  intro φ hφ m hm k t hk ht hMD hP y
  let m':=fun x=>conj (m x)
  have hm':ContDiff ℝ ∞ m':=Complex.conjCLE.contDiff.comp hm
  have hMD':∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m' x‖ ≤ D*k^j:=by
    intro j hj x hx
    unfold m'
    rw [iteratedDeriv_conj_real m hm,Complex.norm_conj]
    exact hMD j hj x hx
  let q:=actualLocalTestPacket m' hm'
  let g:=fun x=>-(Complex.I)*(φ x:ℂ)
  have hg:ContDiff ℝ ∞ g:=contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)
  have hgI:∀x ∈ Icc (-1:ℝ) 1,(g x).re=0:=by simp [g,Complex.mul_re]
  have hgD:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → ‖iteratedDeriv j g x‖ ≤ M:=by
    intro x hx j hj hjN
    unfold g
    rw [iteratedDeriv_const_mul_field,complex_cast_iterated_deriv _ hφ,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact hP x hx j hj hjN
  have he:∀x,localDualPacket φ hφ m hm (0,t) x=q x*oscMultiplier g t x:=by
    intro x
    rw [localDualPacket_apply,actualLocalTestPacket_apply]
    unfold localDualAmplitude oscMultiplier g m'
    simp only [zero_mul,zero_add]
    congr 2
    push_cast
    ring
  exact hKernel q g hg k t hk ht (actualLocalTestPacket_support _ _) (hq m' hm' k hk hMD') hgI hgD _ he y

/-- Entire legitimate far-region numerical exponent calculation, using
only the true polynomial derivative kernel bound. -/
theorem local_kernel_tail_pointwise {K k e C A L:ℝ}{N:ℕ}
    (hK:1 ≤ K)(hk:1 ≤ k)(hkK:k ≤ K)(he:0<e)(hC:0 ≤ C)(hA:0 ≤ A)(hN:1 ≤ N)
    (hExp:102 ≤ e*((N:ℝ)-1))(hL:K^e*k^2 ≤ L)
    (hBound:L^N*A ≤ C*k^(2*N)):
    L*A ≤ C*K^(-100:ℝ):=by
  have hK0:0<K:=by linarith
  have hk0:0<k:=by linarith
  have hBase:0<K^e*k^2:=by positivity
  have hL0:0<L:=hBase.trans_le hL
  have hN':N-1+1=N:=by omega
  have hPower:(K^e*k^2)^(N-1) ≤ L^(N-1):=pow_le_pow_left₀ hBase.le hL _
  have h1: (K^e*k^2)^(N-1)*(L*A) ≤ C*k^(2*N):=by
    have H:=mul_le_mul_of_nonneg_right hPower (mul_nonneg hL0.le hA)
    calc
      _ ≤ L^(N-1)*(L*A):=H
      _=L^N*A:=by rw [←mul_assoc,←pow_succ,hN']
      _ ≤ _:=hBound
  have h1':L*A ≤ C*k^(2*N)/(K^e*k^2)^(N-1):=(le_div_iff₀ (pow_pos hBase _)).mpr (by simpa [mul_comm] using h1)
  have heq:C*k^(2*N)/(K^e*k^2)^(N-1)=C*k^2*K^(-e*((N:ℝ)-1)):=by
    rw [mul_pow,←Real.rpow_mul_natCast hK0.le]
    have hCast:((N-1:ℕ):ℝ)=(N:ℝ)-1:=by simpa using (Nat.cast_sub (R:=ℝ) hN)
    rw [hCast,show -e*((N:ℝ)-1)= -(e*((N:ℝ)-1)) by ring,Real.rpow_neg hK0.le]
    have he':k^(2*N)=k^2*k^(2*(N-1)):=by rw [←pow_add];congr 1;omega
    rw [he']
    field_simp [hk0.ne',ne_of_gt (Real.rpow_pos_of_pos hK0 (e*((N:ℝ)-1)))]
    ring
  rw [heq] at h1'
  apply h1'.trans
  calc
    _ ≤ C*K^2*K^(-e*((N:ℝ)-1)):=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hkK 2) hC) (Real.rpow_nonneg hK0.le _)
    _=C*K^(2-e*((N:ℝ)-1)):=by rw [show K^2=K^(2:ℝ) by norm_num,mul_assoc C,←Real.rpow_add hK0];congr 2;ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) hC

end R532.CFJLZSelection
