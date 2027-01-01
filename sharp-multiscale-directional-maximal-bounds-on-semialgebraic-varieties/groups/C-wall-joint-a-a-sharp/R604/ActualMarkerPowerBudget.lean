module
public import R604.ActualLemma61FixedDim
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def markerConstantBudgetPoly (m n b:ℕ)(Q:ℕ[X]):ℕ[X]:=
  (1+Polynomial.C (b+1)*cadFarUniformConstantPoly m n)^b*(20*Q)^b

theorem markerFullConstant_polynomial_bound {m n b E:ℕ}(Q:ℕ[X]){C K:ℝ}(hC:0≤C)(hK:1≤K)
    (hQ:K≤((Q.eval E:ℕ):ℝ)):
    markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K≤
      ((markerConstantBudgetPoly m n b Q).eval E:ℕ)*C:=by
  unfold markerFullConstant
  simp [markerConstantBudgetPoly, Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  apply mul_le_mul_of_nonneg_right _ hC
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (show 0≤20*K by linarith) (mul_le_mul_of_nonneg_left hQ (by norm_num)) _
  · positivity

/-- Explicit D^{O(1)} constants and complexity for every fixed
ambient size and every polynomially bounded incoming log derivative
constant. All exponents and coefficients depend only on the fixed
dimensions and the incoming polynomial bound, not on the graph,
parameter, marker, or tested frequency. -/
theorem marker_full_power_budget (m n b:ℕ)(Q:ℕ[X]):
    ∃M:ℕ,1≤M∧∀E:ℕ,
      (cadMarkerFullBudgetPoly m n b).eval E≤M*(E+1)^M∧
      ∀{C K:ℝ},0≤C→1≤K→K≤((Q.eval E:ℕ):ℝ)→
      markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K≤((M*(E+1)^M:ℕ):ℝ)*C:=by
  let P:=cadMarkerFullBudgetPoly m n b+markerConstantBudgetPoly m n b Q+1
  let M:=max 1 (max (P.eval 1) P.natDegree)
  have hM:1≤M:=le_max_left _ _
  refine ⟨M,hM,?_⟩
  intro E
  have hP:P.eval E≤M*(E+1)^M:=
    (actual_nat_polynomial_power_bound P E).trans (Nat.mul_le_mul
      ((le_max_left _ _).trans (le_max_right _ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (le_max_right _ _))))
  have h1:(cadMarkerFullBudgetPoly m n b).eval E≤P.eval E:=by simp [P] <;> omega
  have h2:(markerConstantBudgetPoly m n b Q).eval E≤P.eval E:=by simp [P] <;> omega
  refine ⟨h1.trans hP,?_⟩
  intro C K hC hK hQ
  exact (markerFullConstant_polynomial_bound (m:=m) (n:=n) (b:=b) Q hC hK hQ).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h2.trans hP) hC)

end
end R604
