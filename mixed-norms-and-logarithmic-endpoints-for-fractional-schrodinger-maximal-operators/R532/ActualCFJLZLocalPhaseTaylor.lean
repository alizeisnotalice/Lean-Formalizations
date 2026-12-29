module
public import R532.ActualCFJLZLocalTailL2
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def phaseDomain:Set ℝ:=Ioo (-3) 3

theorem phaseDomain_open:IsOpen phaseDomain:=isOpen_Ioo

theorem phaseDomain_convex:Convex ℝ phaseDomain:=convex_Ioo _ _

theorem phaseDomain_uIcc {a b:ℝ}(ha:a∈phaseDomain)(hb:b∈phaseDomain):
    uIcc a b ⊆ phaseDomain:=by
  intro x hx
  rcases ha with ⟨ha₀,ha₁⟩
  rcases hb with ⟨hb₀,hb₁⟩
  exact ⟨lt_of_lt_of_le (lt_min ha₀ hb₀) hx.1,lt_of_le_of_lt hx.2 (max_lt ha₁ hb₁)⟩

theorem phase_taylorWithin_one {φ:ℝ→ℝ}{a b:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (ha:a∈phaseDomain)(hne:a ≠ b):
    taylorWithinEval φ 1 (uIcc a b) a b=φ a+deriv φ a*(b-a):=by
  have ha':ContDiffAt ℝ 3 φ a:=hf.contDiffAt (phaseDomain_open.mem_nhds ha)
  have hh:iteratedDerivWithin 1 φ (uIcc a b) a=iteratedDeriv 1 φ a:=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (ha'.of_le (by norm_num)) left_mem_uIcc
  rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,hh]
  simp [iteratedDeriv_one,smul_eq_mul,mul_comm]

theorem phase_taylorWithin_two {φ:ℝ→ℝ}{a b:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (ha:a∈phaseDomain)(hne:a ≠ b):
    taylorWithinEval φ 2 (uIcc a b) a b=φ a+deriv φ a*(b-a)+iteratedDeriv 2 φ a*(b-a)^2/2:=by
  have ha':ContDiffAt ℝ 3 φ a:=hf.contDiffAt (phaseDomain_open.mem_nhds ha)
  have hh:iteratedDerivWithin 2 φ (uIcc a b) a=iteratedDeriv 2 φ a:=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (ha'.of_le (by norm_num)) left_mem_uIcc
  rw [show (2:ℕ)=1+1 by rfl,taylorWithinEval_succ,phase_taylorWithin_one hf ha hne,hh]
  norm_num [smul_eq_mul]
  ring

theorem phase_taylor_second {φ:ℝ→ℝ}{M:ℝ}(hM:0 ≤ M)(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M){a b:ℝ}(ha:a∈phaseDomain)(hb:b∈phaseDomain):
    |φ b-φ a-deriv φ a*(b-a)| ≤ M*|b-a|^2:=by
  by_cases h:a=b
  · subst b; simp
  obtain ⟨z,hz,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) h
    ((hf.of_le (by norm_num)).mono (phaseDomain_uIcc ha hb))
  rw [phase_taylorWithin_one hf ha h] at he
  have hz':z∈phaseDomain:=phaseDomain_uIcc ha hb (uIoo_subset_uIcc_self hz)
  rw [show φ b-φ a-deriv φ a*(b-a)=φ b-(φ a+deriv φ a*(b-a)) by ring,he,abs_div,abs_mul,abs_pow]
  norm_num
  have hh:=mul_le_mul_of_nonneg_right (h₂ z hz') (sq_nonneg |b-a|)
  rw [sq_abs] at hh
  nlinarith [mul_nonneg hM (sq_nonneg (b-a))]

theorem phase_taylor_third {φ:ℝ→ℝ}{M:ℝ}(hM:0 ≤ M)(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₃:∀x∈phaseDomain,|iteratedDeriv 3 φ x| ≤ M){a b:ℝ}(ha:a∈phaseDomain)(hb:b∈phaseDomain):
    |φ b-φ a-deriv φ a*(b-a)-iteratedDeriv 2 φ a*(b-a)^2/2| ≤ M*|b-a|^3:=by
  by_cases h:a=b
  · subst b; simp
  obtain ⟨z,hz,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) h
    (hf.mono (phaseDomain_uIcc ha hb))
  rw [phase_taylorWithin_two hf ha h] at he
  have hz':z∈phaseDomain:=phaseDomain_uIcc ha hb (uIoo_subset_uIcc_self hz)
  rw [show φ b-φ a-deriv φ a*(b-a)-iteratedDeriv 2 φ a*(b-a)^2/2=
    φ b-(φ a+deriv φ a*(b-a)+iteratedDeriv 2 φ a*(b-a)^2/2) by ring,he,abs_div,abs_mul,abs_pow]
  norm_num
  have hh:=mul_le_mul_of_nonneg_right (h₃ z hz') (pow_nonneg (abs_nonneg (b-a)) 3)
  nlinarith [mul_nonneg hM (pow_nonneg (abs_nonneg (b-a)) 3)]

theorem phase_slope_lipschitz {φ:ℝ→ℝ}{M:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M){a b:ℝ}(ha:a∈phaseDomain)(hb:b∈phaseDomain):
    |deriv φ b-deriv φ a| ≤ M*|b-a|:=by
  have hd:ContDiffOn ℝ 2 (deriv φ) phaseDomain:=hf.deriv_of_isOpen phaseDomain_open (by norm_num)
  have hd':∀x∈phaseDomain,DifferentiableAt ℝ (deriv φ) x:=
    fun x hx=>(hd.contDiffAt (phaseDomain_open.mem_nhds hx)).differentiableAt (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd' (fun x hx=>by
    simpa [iteratedDeriv_succ,iteratedDeriv_one,Real.norm_eq_abs] using h₂ x hx) phaseDomain_convex ha hb

end
end R532.CFJLZSelection
