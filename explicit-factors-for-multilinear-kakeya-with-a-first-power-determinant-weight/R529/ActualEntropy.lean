module
public import R529.AxisTailActual

@[expose] public section
namespace R529
open MeasureTheory Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

lemma exists_dyadic_resolution (L:ℝ)(hL:0≤L):∃K:ℕ,1+L≤(2:ℝ)^K ∧ (2:ℝ)^K≤2*(1+L):=by
  classical
  have he:∃k:ℕ,1+L≤(2:ℝ)^k:=by
    obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (1+L) (by norm_num:1<(2:ℝ));exact ⟨k,hk.le⟩
  let K:=Nat.find he
  refine ⟨K,Nat.find_spec he,?_⟩
  by_cases h:K=0
  · rw [h,pow_zero];linarith
  · obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero h
    have H:¬1+L≤(2:ℝ)^j:=Nat.find_min he (by change j < K;omega)
    rw [hj,pow_succ];linarith [lt_of_not_ge H]

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

/-- Literal original Lemma 4.1 in ordinary product coordinates, with an
explicit absolute constant. Finite Walsh bases span the same dyadic step
spaces as Haar bases. No infinite basis or entropy convergence is assumed. -/
theorem actual_tensor_entropy {n:ℕ}(hn:0<n)
    (f:(Fin n→ℝ)→E)(hf:ContDiff ℝ 1 f)(hUnit:∀x∈closedUnitCube n,‖f x‖=1)
    (B:ℝ)(hB:0<B)
    (hCov:∀v:E,‖v‖=1→(∫x in unitCube n,(inner ℝ v (f x))^2)≤B⁻¹):
    B≤((2:ℝ)^19)^n*∏i:Fin n,(1+∫x in unitCube n,axisSpeed f i x):=by
  let L:Fin n→ℝ:=fun i=>∫x in unitCube n,axisSpeed f i x
  have hL(i:Fin n):0≤L i:=integral_nonneg fun _=>norm_nonneg _
  choose K hK hK' using fun i:Fin n=>exists_dyadic_resolution (L i) (hL i)
  obtain ⟨N,_,hM⟩:=boxMean_mass_large hf.continuous hUnit 0
  let q:TensorBits n N→ℝ:=fun a=>‖tensorCoeff (boxMean f) a‖^2
  let M:ℝ:=∑a,q a
  have hM':1/2≤M:=by exact hM.trans_eq (tensor_parseval (boxMean f)).symm
  have hMp:0<M:=by linarith
  let p:TensorBits n N→ℝ:=fun a=>q a/M
  have hp(a:TensorBits n N):0≤p a:=div_nonneg (sq_nonneg _) hMp.le
  have hP:∑a,p a=1:=by
    change ∑a,q a/M=1
    rw [←sum_div];exact div_self hMp.ne'
  have hmax(a:TensorBits n N):p a≤(B*M)⁻¹:=by
    change q a/M≤_
    calc
      _≤B⁻¹/M:=div_le_div_of_nonneg_right (tensorCoeff_covariance hf.continuous hB hCov a) hMp.le
      _=_:=by rw [mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hTail(i:Fin n)(j:ℕ):(∑a:TensorBits n N,if K i+j < bitLevel (a i) then p a else 0)≤4*(1/2:ℝ)^j:=by
    have he(a:TensorBits n N):(if K i+j < bitLevel (a i) then p a else 0)=
        (if K i+j < bitLevel (a i) then q a else 0)/M:=by
      by_cases h:K i+j < bitLevel (a i) <;> simp [h,p]
    simp_rw [he,←sum_div]
    have H:=actual_tensor_marginal_tail (N:=N) hf hUnit i (K i+j)
    have hLK:L i*(dyadicLength (K i))≤1:=by
      change L i*((1/2:ℝ)^K i)≤1
      rw [one_div_pow,one_div]
      apply (mul_inv_le_iff₀ (by positivity:(0:ℝ)<2^K i)).mpr
      linarith [hK i]
    have hH: 2*dyadicLength (K i+j)*L i≤2*(1/2:ℝ)^j:=by
      unfold dyadicLength at *
      rw [pow_add]
      calc
        _=2*(L i*((1/2:ℝ)^K i))*(1/2)^j:=by ring
        _≤_:=by gcongr <;> linarith [hLK]
    calc
      _≤(2*dyadicLength (K i+j)*L i)/M:=div_le_div_of_nonneg_right H hMp.le
      _≤(2*(1/2:ℝ)^j)/M:=div_le_div_of_nonneg_right hH hMp.le
      _≤_:=by
        apply (div_le_iff₀ hMp).mpr
        nlinarith [mul_nonneg (show 0≤(1/2:ℝ)^j by positivity) (show 0≤M-1/2 by linarith)]
  have hEntropy:=tensor_entropy_rank p hp hP K hTail (mul_pos hB hMp) hmax
  have hprod: (∏i:Fin n,(2:ℝ)^(K i+17))≤((2:ℝ)^18)^n*∏i:Fin n,(1+L i):=by
    have he:(∏_i:Fin n,(2:ℝ)^18)=((2:ℝ)^18)^n:=by simp
    rw [←he,←prod_mul_distrib]
    apply prod_le_prod₀
    · intro i hi;positivity
    · intro i hi
      rw [pow_add]
      calc
        _≤(2*(1+L i))*(2:ℝ)^17:=mul_le_mul_of_nonneg_right (hK' i) (by positivity)
        _=_:=by ring
  have hB':B≤2*(((2:ℝ)^18)^n*∏i:Fin n,(1+L i)):=by
    nlinarith [hEntropy.trans hprod,mul_nonneg hB.le (show 0≤M-1/2 by linarith)]
  have hn2:2≤(2:ℝ)^n:=by
    simpa using pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hn
  calc
    B≤2*(((2:ℝ)^18)^n*∏i:Fin n,(1+L i)):=hB'
    _≤(2:ℝ)^n*(((2:ℝ)^18)^n*∏i:Fin n,(1+L i)):=mul_le_mul_of_nonneg_right hn2 (by
      exact mul_nonneg (by positivity) (prod_nonneg (fun i _=>by linarith [hL i])))
    _=_:=by rw [←mul_assoc,←mul_pow];congr 1;norm_num

end
end R529
