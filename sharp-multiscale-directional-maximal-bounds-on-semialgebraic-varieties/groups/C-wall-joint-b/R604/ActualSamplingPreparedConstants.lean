module
public import R604.ActualSamplingPreparedCell

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def samplingNearConstant (m n b:ℕ):ℝ:=Classical.choose (actual_near_marker_joint_uniform m n b)
def samplingFarConstant (m n b:ℕ):ℝ:=Classical.choose (actual_far_marker_joint_uniform m n b)

theorem samplingNearConstant_pos (m n b:ℕ):0<samplingNearConstant m n b:=
  (Classical.choose_spec (actual_near_marker_joint_uniform m n b)).1
theorem samplingFarConstant_pos (m n b:ℕ):0<samplingFarConstant m n b:=
  (Classical.choose_spec (actual_far_marker_joint_uniform m n b)).1

def samplingAnalyticConstant (m n s:ℕ)(b:Fin s→ℕ):ℝ:=
  1+∑i:Fin s,(samplingNearConstant m n (b i)+samplingFarConstant m n (b i))

def samplingAnalyticPoly (m n s:ℕ)(b:Fin s→ℕ)(Q:ℕ[X]):ℕ[X]:=
  1+∑i:Fin s,markerConstantBudgetPoly m n (b i) Q

def samplingAnalyticBudget (m n s:ℕ)(b:Fin s→ℕ)(Q:ℕ[X])(E:ℕ):ℝ:=
  samplingAnalyticConstant m n s b*((samplingAnalyticPoly m n s b Q).eval E:ℕ)

theorem samplingAnalyticConstant_ge_one (m n s:ℕ)(b:Fin s→ℕ):
    1≤samplingAnalyticConstant m n s b:=by
  unfold samplingAnalyticConstant
  have H:0≤∑i:Fin s,(samplingNearConstant m n (b i)+samplingFarConstant m n (b i)):=
    Finset.sum_nonneg (fun i _=>add_nonneg (samplingNearConstant_pos _ _ _).le (samplingFarConstant_pos _ _ _).le)
  linarith

theorem samplingAnalyticPoly_ge_one (m n s E:ℕ)(b:Fin s→ℕ)(Q:ℕ[X]):
    1≤(samplingAnalyticPoly m n s b Q).eval E:=by
  simp [samplingAnalyticPoly]

theorem samplingAnalyticBudget_ge_one (m n s E:ℕ)(b:Fin s→ℕ)(Q:ℕ[X]):
    1≤samplingAnalyticBudget m n s b Q E:=
  one_le_mul_of_one_le_of_one_le (samplingAnalyticConstant_ge_one m n s b)
    (by exact_mod_cast samplingAnalyticPoly_ge_one m n s E b Q)

theorem samplingNearConstant_le (m n s E:ℕ)(b:Fin s→ℕ)(Q:ℕ[X])(i:Fin s):
    samplingNearConstant m n (b i)≤samplingAnalyticBudget m n s b Q E:=by
  have H:=Finset.single_le_sum (f:=fun i:Fin s=>samplingNearConstant m n (b i)+samplingFarConstant m n (b i))
    (fun i _=>add_nonneg (samplingNearConstant_pos _ _ _).le (samplingFarConstant_pos _ _ _).le) (Finset.mem_univ i)
  have hC:samplingNearConstant m n (b i)≤samplingAnalyticConstant m n s b:=by
    unfold samplingAnalyticConstant
    linarith [samplingFarConstant_pos m n (b i)]
  apply hC.trans
  unfold samplingAnalyticBudget
  nth_rw 1 [←mul_one (samplingAnalyticConstant m n s b)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast samplingAnalyticPoly_ge_one m n s E b Q)
    (by linarith [samplingAnalyticConstant_ge_one m n s b])

theorem samplingFarConstant_le (m n s E:ℕ)(b:Fin s→ℕ)(Q:ℕ[X])(i:Fin s){K:ℝ}(hK:1≤K)
    (hQ:K≤((Q.eval E:ℕ):ℝ)):
    markerFullConstant (m:=m) (n:=n) (b:=b i) (E:=E) (samplingFarConstant m n (b i)) K≤samplingAnalyticBudget m n s b Q E:=by
  have H:=markerFullConstant_polynomial_bound (m:=m) (n:=n) (b:=b i) Q (samplingFarConstant_pos m n (b i)).le hK hQ
  have Hsum:=Finset.single_le_sum (f:=fun i:Fin s=>samplingNearConstant m n (b i)+samplingFarConstant m n (b i))
    (fun i _=>add_nonneg (samplingNearConstant_pos _ _ _).le (samplingFarConstant_pos _ _ _).le) (Finset.mem_univ i)
  have hC:samplingFarConstant m n (b i)≤samplingAnalyticConstant m n s b:=by
    unfold samplingAnalyticConstant
    linarith [samplingNearConstant_pos m n (b i)]
  have hP:(markerConstantBudgetPoly m n (b i) Q).eval E≤(samplingAnalyticPoly m n s b Q).eval E:=by
    unfold samplingAnalyticPoly
    simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_finsetSum]
    have H:=Finset.single_le_sum (f:=fun j:Fin s=>(markerConstantBudgetPoly m n (b j) Q).eval E)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    omega
  apply H.trans
  unfold samplingAnalyticBudget
  exact (mul_le_mul (by exact_mod_cast hP) hC (samplingFarConstant_pos m n (b i)).le (Nat.cast_nonneg _)).trans_eq (by ring)

end
end R604
