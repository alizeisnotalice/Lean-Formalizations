module
public import R532.ActualCFJLZRescaledBroad
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

def oscMultiplier (g:ℝ→ℂ)(t:ℝ)(x:ℝ):ℂ:=Complex.exp ((t:ℂ)*g x)

theorem oscMultiplier_smooth {g:ℝ→ℂ}(hg:ContDiff ℝ (↑(⊤:ℕ∞)) g)(t:ℝ):
    ContDiff ℝ (↑(⊤:ℕ∞)) (oscMultiplier g t):=by
  unfold oscMultiplier; fun_prop

theorem oscMultiplier_norm {g:ℝ→ℂ}(t x:ℝ)(hg:(g x).re=0):
    ‖oscMultiplier g t x‖=1:=by
  simp [oscMultiplier,Complex.norm_exp,Complex.mul_re,hg]

theorem oscMultiplier_deriv {g:ℝ→ℂ}(hg:ContDiff ℝ (↑(⊤:ℕ∞)) g)(t:ℝ):
    deriv (oscMultiplier g t)=fun x=>oscMultiplier g t x*((t:ℂ)*deriv g x):=by
  funext x
  have hd:=((hg.differentiable (by simp)).differentiableAt (x:=x)).hasDerivAt
  have hh:HasDerivAt (fun y:ℝ=>(t:ℂ)*g y) ((t:ℂ)*deriv g x) x:=hd.const_mul _
  exact hh.cexp.deriv

theorem oscMultiplier_iterated_succ {g:ℝ→ℂ}(hg:ContDiff ℝ (↑(⊤:ℕ∞)) g)(t x:ℝ)(n:ℕ):
    iteratedDeriv (n+1) (oscMultiplier g t) x=∑j∈Finset.range (n+1),
      (n.choose j:ℂ)*iteratedDeriv j (oscMultiplier g t) x*((t:ℂ)*iteratedDeriv (n-j+1) g x):=by
  rw [iteratedDeriv_succ',oscMultiplier_deriv hg t]
  have h₁:ContDiffAt ℝ n (oscMultiplier g t) x:=(oscMultiplier_smooth hg t).contDiffAt.of_le (by simp)
  have hd:ContDiff ℝ (↑(⊤:ℕ∞)) (deriv g):=contDiffOn_univ.mp ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ).mp hg.contDiffOn).2
  have h₂:ContDiffAt ℝ n (fun x=>(t:ℂ)*deriv g x) x:=
    (contDiff_const.mul hd).contDiffAt.of_le (by simp)
  rw [show (fun x=>oscMultiplier g t x*((t:ℂ)*deriv g x))=oscMultiplier g t*(fun x=>(t:ℂ)*deriv g x) by rfl,
    iteratedDeriv_mul h₁ h₂]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_succ']

/-- Direct repeated differentiation, with uniform genuine derivative
control of the actual imaginary phase, and exactly polynomial t growth. -/
theorem oscMultiplier_iterated_bound {M:ℝ}(hM:0 ≤ M)(n:ℕ):
    ∃C:ℝ,1 ≤ C ∧ ∀(g:ℝ→ℂ)(t x:ℝ),ContDiff ℝ (↑(⊤:ℕ∞)) g → (g x).re=0 →
      (∀j:ℕ,1 ≤ j → j ≤ n → ‖iteratedDeriv j g x‖ ≤ M) →
      ∀k≤n,‖iteratedDeriv k (oscMultiplier g t) x‖ ≤ C*(1+|t|)^k:=by
  induction n with
  | zero=>
    refine ⟨1,le_rfl,?_⟩
    intro g t x hg hr hb k hk
    have hk':k=0:=Nat.eq_zero_of_le_zero hk
    subst k
    simp [oscMultiplier_norm t x hr]
  | succ n ih=>
    obtain ⟨C,hC,h⟩:=ih
    let D:=C*(1+M)*(2:ℝ)^n
    have hD:C ≤ D:=by
      have hn:1 ≤ (2:ℝ)^n:=one_le_pow₀ (by norm_num)
      unfold D
      have hh:1 ≤ (1+M)*(2:ℝ)^n:=one_le_mul_of_one_le_of_one_le (by linarith) hn
      nlinarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hC)]
    refine ⟨D,hC.trans hD,?_⟩
    intro g t x hg hr hb k hk
    have old:=h g t x hg hr (fun j hj hj' =>hb j hj (hj'.trans (Nat.le_succ _)))
    by_cases hkn:k≤n
    · exact (old k hkn).trans (mul_le_mul_of_nonneg_right hD (by positivity))
    have hkk:k=n+1:=by omega
    subst k
    rw [oscMultiplier_iterated_succ hg t]
    apply (norm_sum_le _ _).trans
    have hn:1 ≤ 1+|t|:=by linarith [abs_nonneg t]
    have hs:∑j∈Finset.range (n+1),(n.choose j:ℝ)*C*M*|t| * (1+|t|)^n ≤ D*(1+|t|)^(n+1):=by
      calc
        _ = C*M*|t| * (1+|t|)^n*∑j∈Finset.range (n+1),(n.choose j:ℝ):=by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
        _ = C*M*|t| * (1+|t|)^n*(2:ℝ)^n:=by
          rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
        _ ≤ _:=by
          unfold D
          rw [pow_succ]
          have hh:M*|t| ≤ (1+M)*(1+|t|):=by nlinarith [abs_nonneg t]
          have hn:=mul_le_mul_of_nonneg_left hh (show 0 ≤ C*(1+|t|)^n*(2:ℝ)^n by positivity)
          nlinarith only [hn]
    apply (Finset.sum_le_sum _).trans hs
    intro j hj
    have hj':j≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hk':1 ≤ n-j+1:=by omega
    have hk'':n-j+1 ≤ n+1:=by omega
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    have hjpow:(1+|t|)^j ≤ (1+|t|)^n:=pow_le_pow_right₀ hn hj'
    have hpre:‖iteratedDeriv j (oscMultiplier g t) x‖ ≤ C*(1+|t|)^n:=(old j hj').trans (mul_le_mul_of_nonneg_left hjpow (zero_le_one.trans hC))
    calc
      _ ≤ (n.choose j:ℝ)*(C*(1+|t|)^n)*(|t| * M):=mul_le_mul
        (mul_le_mul_of_nonneg_left hpre (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (hb _ hk' hk'') (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _:=by ring

end
end R532.CFJLZSelection
