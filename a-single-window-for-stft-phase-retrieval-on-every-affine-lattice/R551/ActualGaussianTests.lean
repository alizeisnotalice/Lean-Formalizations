module
public import R551.ActualSchwartzWindow
public import R551.ActualSupportedGram
@[expose] public section
noncomputable section
namespace R551
open scoped ContDiff ENNReal
open Function MeasureTheory
theorem exp_neg_temperate_schwartz {d : ℕ} (h : Space d → ℝ)
    (ht0 : h.HasTemperateGrowth) (h1 : ∀ x, 1≤h x)
    (hn : ∀ x, ‖x‖≤h x^2) :
    ∃ w : SchwartzMap (Space d) ℝ, ∀ x, w x = Real.exp (-h x) := by
  have ht : (fun x : Space d => -h x).HasTemperateGrowth :=
    ht0.neg
  let w : SchwartzMap (Space d) ℝ :=
    { toFun := fun x => Real.exp (-h x)
      smooth' := Real.contDiff_exp.comp ht.1
      decay' := by
        intro k n
        obtain ⟨l,C,hC,hC'⟩ := ht.norm_iteratedFDeriv_le_uniform n
        let m := k + l * n
        refine ⟨(n.factorial : ℝ) * (1+C)^n * (2:ℝ)^m *
          ((2*m).factorial : ℝ), fun x => ?_⟩
        have hh : 1 ≤ h x := h1 x
        have hnr : ‖x‖ ≤ h x^2 := hn x
        have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
            ‖iteratedFDeriv ℝ i (fun y : Space d => -h y) x‖ ≤
              ((1+C)*(1+‖x‖)^l)^i := by
          calc _ ≤ C * (1+‖x‖)^l := hC' i hin x
            _ ≤ (1+C)*(1+‖x‖)^l := by gcongr; linarith
            _ ≤ _ := le_self_pow₀ (by
              exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))) (by omega)
        have he (i : ℕ) (hi : i ≤ n) :
            ‖iteratedFDeriv ℝ i Real.exp (-h x)‖ ≤ Real.exp (-h x) := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
          simp [Real.norm_eq_abs, Real.exp_nonneg]
        have hchain := norm_iteratedFDeriv_comp_le
          (g := Real.exp) (f := fun y : Space d => -h y)
          Real.contDiff_exp ht.1 (mod_cast le_top) x he hd
        have hpower : h x ^ (2*m) * Real.exp (-h x) ≤ (2*m).factorial := by
          have hp := Real.pow_div_factorial_le_exp (h x) (show 0 ≤ h x by linarith) (2*m)
          have h' := (div_le_iff₀ (by positivity : (0:ℝ)<(2*m).factorial)).mp hp
          calc _ ≤ (Real.exp (h x) * (2*m).factorial) * Real.exp (-h x) := by gcongr
            _ = _ := by rw [Real.exp_neg]; field_simp
        change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ fun y : Space d => -h y) x‖ ≤ _
        calc _ ≤ ‖x‖^k * ((n.factorial : ℝ) * Real.exp (-h x) *
            ((1+C)*(1+‖x‖)^l)^n) := by gcongr
          _ ≤ (n.factorial : ℝ) * (1+C)^n *
            ((1+‖x‖)^m * Real.exp (-h x)) := by
            rw [mul_pow, ← pow_mul]
            have hn' : ‖x‖^k ≤ (1+‖x‖)^k := by gcongr; linarith [norm_nonneg x]
            dsimp [m]
            rw [pow_add]
            calc _ ≤ (1+‖x‖)^k * ((n.factorial : ℝ) * Real.exp (-h x) *
              ((1+C)^n * (1+‖x‖)^(l*n))) := by gcongr
              _ = _ := by ring
          _ ≤ (n.factorial : ℝ) * (1+C)^n *
            ((2 * h x ^ 2)^m * Real.exp (-h x)) := by
            gcongr
            nlinarith
          _ = (n.factorial : ℝ) * (1+C)^n*(2:ℝ)^m *
            (h x^(2*m)*Real.exp (-h x)) := by
            rw [mul_pow, ←pow_mul]; ring
          _ ≤ _ := by gcongr }
  exact ⟨w,fun x => rfl⟩


def realGaussian {d : ℕ} (x : Space d) : ℝ := Real.exp (-‖x‖^2)

theorem realGaussian_schwartz {d : ℕ} :
    ∃ G : SchwartzMap (Space d) ℝ, ∀ x, G x=realGaussian x := by
  have ht : (fun x : Space d => 1+‖x‖^2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq _)
  obtain ⟨G,hG⟩ := exp_neg_temperate_schwartz (fun x : Space d => 1+‖x‖^2) ht
    (by intro x; nlinarith [sq_nonneg (‖x‖)]) (by intro x; nlinarith [norm_nonneg x,sq_nonneg (‖x‖-1),sq_nonneg (‖x‖^2)])
  refine ⟨(Real.exp 1) • G,fun x => ?_⟩
  rw [SchwartzMap.smul_apply,hG,smul_eq_mul,←Real.exp_add,realGaussian]
  congr 1
  ring

def gaussianSchwartz (d : ℕ) : SchwartzMap (Space d) ℝ :=
  Classical.choose (realGaussian_schwartz (d:=d))

theorem gaussianSchwartz_apply {d : ℕ} (x : Space d) :
    gaussianSchwartz d x = realGaussian x := Classical.choose_spec (realGaussian_schwartz (d:=d)) x

def gaussianTranslate {d : ℕ} (a : Space d) : SchwartzMap (Space d) ℝ :=
  (gaussianSchwartz d).compSubConstCLM ℝ a

theorem gaussianTranslate_apply {d : ℕ} (a x : Space d) :
    gaussianTranslate a x = Real.exp (-‖x-a‖^2) := by
  rw [gaussianTranslate,SchwartzMap.compSubConstCLM_apply,gaussianSchwartz_apply]
  rfl

theorem gaussianTranslate_pos {d : ℕ} (a x : Space d) : 0 < gaussianTranslate a x := by
  rw [gaussianTranslate_apply]
  exact Real.exp_pos _

def gaussianTest {d : ℕ} (a b : Space d) : SchwartzMap (Space d) ℝ :=
  gaussianTranslate a+gaussianTranslate b

theorem gaussianTest_nonneg {d : ℕ} (a b x : Space d) : 0≤gaussianTest a b x :=
  add_nonneg (gaussianTranslate_pos a x).le (gaussianTranslate_pos b x).le

end R551
