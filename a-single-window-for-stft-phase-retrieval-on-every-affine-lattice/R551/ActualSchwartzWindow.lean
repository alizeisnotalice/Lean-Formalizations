module
public import R551.ActualTemperateWindow
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
@[expose] public section
noncomputable section
namespace R551
open scoped ContDiff
open Function

theorem exp_neg_decay_schwartz {d : ℕ} :
    ∃ w : SchwartzMap (Space d) ℝ, ∀ x, w x = Real.exp (-decay x) := by
  have ht : (fun x : Space d => -decay x).HasTemperateGrowth :=
    decay_temperate.neg
  let w : SchwartzMap (Space d) ℝ :=
    { toFun := fun x => Real.exp (-decay x)
      smooth' := Real.contDiff_exp.comp ht.1
      decay' := by
        intro k n
        obtain ⟨l,C,hC,hC'⟩ := ht.norm_iteratedFDeriv_le_uniform n
        let m := k + l * n
        refine ⟨(n.factorial : ℝ) * (1+C)^n * (2:ℝ)^m *
          ((2*m).factorial : ℝ), fun x => ?_⟩
        have hdec := decay_lower_sqrt_radius x
        have hr : ‖x‖ ≤ radius x := by
          unfold radius
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have h1 : 1 ≤ Real.sqrt (radius x) := by
          apply Real.le_sqrt_of_sq_le
          simpa using radius_ge_one x
        have hh : 1 ≤ decay x := h1.trans hdec
        have hnr : ‖x‖ ≤ decay x ^ 2 := hr.trans (by
          nlinarith [Real.sq_sqrt (radius_pos x).le, Real.sqrt_nonneg (radius x)])
        have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
            ‖iteratedFDeriv ℝ i (fun y : Space d => -decay y) x‖ ≤
              ((1+C)*(1+‖x‖)^l)^i := by
          calc _ ≤ C * (1+‖x‖)^l := hC' i hin x
            _ ≤ (1+C)*(1+‖x‖)^l := by gcongr; linarith
            _ ≤ _ := le_self_pow₀ (by
              exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))) (by omega)
        have he (i : ℕ) (hi : i ≤ n) :
            ‖iteratedFDeriv ℝ i Real.exp (-decay x)‖ ≤ Real.exp (-decay x) := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
          simp [Real.norm_eq_abs, Real.exp_nonneg]
        have hchain := norm_iteratedFDeriv_comp_le
          (g := Real.exp) (f := fun y : Space d => -decay y)
          Real.contDiff_exp ht.1 (mod_cast le_top) x he hd
        have hpower : decay x ^ (2*m) * Real.exp (-decay x) ≤ (2*m).factorial := by
          have h := Real.pow_div_factorial_le_exp (decay x) (show 0 ≤ decay x by linarith) (2*m)
          have h' := (div_le_iff₀ (by positivity : (0:ℝ)<(2*m).factorial)).mp h
          calc _ ≤ (Real.exp (decay x) * (2*m).factorial) * Real.exp (-decay x) := by gcongr
            _ = _ := by rw [Real.exp_neg]; field_simp
        change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ fun y : Space d => -decay y) x‖ ≤ _
        calc _ ≤ ‖x‖^k * ((n.factorial : ℝ) * Real.exp (-decay x) *
            ((1+C)*(1+‖x‖)^l)^n) := by gcongr
          _ ≤ (n.factorial : ℝ) * (1+C)^n *
            ((1+‖x‖)^m * Real.exp (-decay x)) := by
            rw [mul_pow, ← pow_mul]
            have hn' : ‖x‖^k ≤ (1+‖x‖)^k := by gcongr; linarith [norm_nonneg x]
            dsimp [m]
            rw [pow_add]
            calc _ ≤ (1+‖x‖)^k * ((n.factorial : ℝ) * Real.exp (-decay x) *
              ((1+C)^n * (1+‖x‖)^(l*n))) := by gcongr
              _ = _ := by ring
          _ ≤ (n.factorial : ℝ) * (1+C)^n *
            ((2 * decay x ^ 2)^m * Real.exp (-decay x)) := by
            gcongr
            nlinarith
          _ = (n.factorial : ℝ) * (1+C)^n*(2:ℝ)^m *
            (decay x^(2*m)*Real.exp (-decay x)) := by
            rw [mul_pow, ←pow_mul]; ring
          _ ≤ _ := by gcongr }
  exact ⟨w,fun x => rfl⟩

/-- All derivative seminorms, not just pointwise decay. -/
theorem explicitWindow_schwartz {d : ℕ} :
    ∃ w : SchwartzMap (Space d) ℝ, ∀ x, w x = explicitWindow x := by
  obtain ⟨w,hw⟩ := exp_neg_decay_schwartz (d:=d)
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun x : Space d => 2 + Real.cos (phase x)) w,fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply oscillatory_temperate,hw]
  simp [explicitWindow,mul_comm]

end R551
