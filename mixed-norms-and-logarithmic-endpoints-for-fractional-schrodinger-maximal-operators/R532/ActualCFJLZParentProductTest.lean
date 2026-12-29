module
public import R532.ActualCFJLZLowDimError

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

def cfjlzDerivativeBudget (K:ℝ)(C:ℕ→ℝ)(m:ℝ→ℂ):Prop:=
  ContDiff ℝ ∞ m∧
    (∀j x,‖iteratedDeriv j m x‖≤C j*K^j)∧
    (∀j,Integrable (iteratedDeriv (j+1) m)∧(∫x,‖iteratedDeriv (j+1) m x‖)≤C j*K^j)

theorem cfjlzDerivativeBudget_mono {S K:ℝ}(hS:0≤S)(hSK:S≤K)(C:ℕ→ℝ)(hC:∀j,0≤C j)
    (m:ℝ→ℂ)(hm:cfjlzDerivativeBudget S C m):cfjlzDerivativeBudget K C m:=by
  refine ⟨hm.1,fun j x=>(hm.2.1 j x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hSK _) (hC j)),?_⟩
  intro j
  exact ⟨(hm.2.2 j).1,(hm.2.2 j).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hSK _) (hC j))⟩

theorem cfjlzDerivativeBudget_product (C E:ℕ→ℝ)(hC:∀j,0≤C j)(hE:∀j,0≤E j):
    ∃F:ℕ→ℝ,(∀j,0≤F j)∧∀(K:ℝ),1≤K→∀(m n:ℝ→ℂ),
      cfjlzDerivativeBudget K C m→cfjlzDerivativeBudget K E n→cfjlzDerivativeBudget K F (m*n):=by
  let A:=fun j=>∑i∈Finset.range (j+1),(j.choose i:ℝ)*C i*E (j-i)
  let B:=fun j=>∑i∈Finset.range (j+2),((j+1).choose i:ℝ)*
    (if i=0 then C 0*E j else C (i-1)*E (j+1-i))
  let F:=fun j=>A j+B j
  have hA:∀j,0≤A j:=fun j=>Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hE (j-i)))
  have hB:∀j,0≤B j:=fun j=>Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (by split_ifs;exact mul_nonneg (hC 0) (hE j);exact mul_nonneg (hC (i-1)) (hE (j+1-i))))
  refine ⟨F,fun j=>add_nonneg (hA j) (hB j),?_⟩
  intro K hK m n hm hn
  have hK0:0≤K:=by linarith
  have hP:ContDiff ℝ ∞ (m*n):=hm.1.mul hn.1
  refine ⟨hP,?_,?_⟩
  · intro j x
    rw [iteratedDeriv_mul (hm.1.contDiffAt.of_le (by simp)) (hn.1.contDiffAt.of_le (by simp))]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑i∈Finset.range (j+1),(j.choose i:ℝ)*C i*E (j-i)*K^j:=by
        apply Finset.sum_le_sum
        intro i hi
        have h' : i≤j:=by have:=Finset.mem_range.mp hi;omega
        rw [norm_mul,norm_mul,Complex.norm_natCast]
        calc
          _≤((j.choose i:ℝ)*(C i*K^i))*(E (j-i)*K^(j-i)):=mul_le_mul
            (mul_le_mul_of_nonneg_left (hm.2.1 i x) (Nat.cast_nonneg _)) (hn.2.1 _ _)
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC i) (pow_nonneg hK0 _)))
          _=(j.choose i:ℝ)*C i*E (j-i)*(K^i*K^(j-i)):=by ring
          _=_:=by rw [←pow_add,Nat.add_sub_of_le h']
      _=A j*K^j:=by unfold A;rw [Finset.sum_mul]
      _≤F j*K^j:=mul_le_mul_of_nonneg_right (by unfold F;linarith [hB j]) (pow_nonneg hK0 _)
  · intro j
    let term:=fun i x=>((j+1).choose i:ℂ)*iteratedDeriv i m x*iteratedDeriv (j+1-i) n x
    let coeff:=fun i=>((j+1).choose i:ℝ)*(if i=0 then C 0*E j else C (i-1)*E (j+1-i))
    have hTerm:∀i∈Finset.range (j+2),Integrable (term i)∧(∫x,‖term i x‖)≤coeff i*K^j:=by
      intro i hi
      have hle:i≤j+1:=by have:=Finset.mem_range.mp hi;omega
      have hMeas:Measurable (term i):=by
        unfold term
        exact (measurable_const.mul (hm.1.continuous_iteratedDeriv i (by simp)).measurable).mul
          (hn.1.continuous_iteratedDeriv (j+1-i) (by simp)).measurable
      by_cases hzero:i=0
      · subst i
        have hnI:Integrable (iteratedDeriv (j+1) n):=(hn.2.2 j).1
        have hb:∀x,‖term 0 x‖≤((j+1).choose 0:ℝ)*C 0*‖iteratedDeriv (j+1) n x‖:=by
          intro x
          unfold term
          rw [Nat.sub_zero,norm_mul,norm_mul,Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hm.2.1 0 x) (Nat.cast_nonneg _)) (norm_nonneg _)
        have hJ:Integrable (fun x=>((j+1).choose 0:ℝ)*C 0*‖iteratedDeriv (j+1) n x‖):=hnI.norm.const_mul _
        have hInt:=hJ.mono' hMeas.aestronglyMeasurable (ae_of_all _ hb)
        refine ⟨hInt,?_⟩
        calc
          _≤∫x,((j+1).choose 0:ℝ)*C 0*‖iteratedDeriv (j+1) n x‖:=integral_mono hInt.norm hJ hb
          _=((j+1).choose 0:ℝ)*C 0*(∫x,‖iteratedDeriv (j+1) n x‖):=by rw [integral_const_mul]
          _≤_:=by unfold coeff;rw [if_pos rfl];have H:=mul_le_mul_of_nonneg_left (hn.2.2 j).2 (show 0≤((j+1).choose 0:ℝ)*C 0 from mul_nonneg (Nat.cast_nonneg _) (hC 0));nlinarith only [H]
      · have hi':i-1+1=i:=by omega
        have hmI:Integrable (iteratedDeriv i m):=by rw [←hi'];exact (hm.2.2 (i-1)).1
        have hb:∀x,‖term i x‖≤((j+1).choose i:ℝ)*(E (j+1-i)*K^(j+1-i))*‖iteratedDeriv i m x‖:=by
          intro x
          unfold term
          rw [norm_mul,norm_mul,Complex.norm_natCast]
          have H:=mul_le_mul_of_nonneg_left (hn.2.1 (j+1-i) x) (show 0≤((j+1).choose i:ℝ)*‖iteratedDeriv i m x‖ by positivity)
          convert H using 1 <;> ring
        have hJ:Integrable (fun x=>((j+1).choose i:ℝ)*(E (j+1-i)*K^(j+1-i))*‖iteratedDeriv i m x‖):=hmI.norm.const_mul _
        have hInt:=hJ.mono' hMeas.aestronglyMeasurable (ae_of_all _ hb)
        refine ⟨hInt,?_⟩
        have hmi:(∫x,‖iteratedDeriv i m x‖)≤C (i-1)*K^(i-1):=by rw [←hi'] at *; exact (hm.2.2 (i-1)).2
        calc
          _≤∫x,((j+1).choose i:ℝ)*(E (j+1-i)*K^(j+1-i))*‖iteratedDeriv i m x‖:=integral_mono hInt.norm hJ hb
          _=((j+1).choose i:ℝ)*(E (j+1-i)*K^(j+1-i))*(∫x,‖iteratedDeriv i m x‖):=by rw [integral_const_mul]
          _≤((j+1).choose i:ℝ)*(E (j+1-i)*K^(j+1-i))*(C (i-1)*K^(i-1)):=mul_le_mul_of_nonneg_left hmi (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hE (j+1-i)) (pow_nonneg hK0 _)))
          _=coeff i*(K^(j+1-i)*K^(i-1)):=by unfold coeff;rw [if_neg hzero];ring
          _=coeff i*K^j:=by rw [←pow_add,show (j+1-i)+(i-1)=j by omega]
    have he:iteratedDeriv (j+1) (m*n)=fun x=>∑i∈Finset.range (j+2),term i x:=by
      funext x
      exact iteratedDeriv_mul (hm.1.contDiffAt.of_le (by simp)) (hn.1.contDiffAt.of_le (by simp))
    rw [he]
    have hInt:=integrable_finsetSum (Finset.range (j+2)) (fun i hi=>(hTerm i hi).1)
    refine ⟨hInt,?_⟩
    calc
      _≤∫x,∑i∈Finset.range (j+2),‖term i x‖:=integral_mono hInt.norm (integrable_finsetSum _ (fun i hi=>(hTerm i hi).1.norm)) (fun x=>norm_sum_le _ _)
      _=∑i∈Finset.range (j+2),∫x,‖term i x‖:=integral_finsetSum _ (fun i hi=>(hTerm i hi).1.norm)
      _≤∑i∈Finset.range (j+2),coeff i*K^j:=Finset.sum_le_sum (fun i hi=>(hTerm i hi).2)
      _=B j*K^j:=by unfold B coeff;rw [Finset.sum_mul]
      _≤F j*K^j:=mul_le_mul_of_nonneg_right (by unfold F;linarith [hA j]) (pow_nonneg hK0 _)

end R532.CFJLZSelection
