module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace YauGap.Moving

variable {X : Type*} [MeasurableSpace X]

/-- One Markov transition separates the first large level increment from the
points which remain outside the next inner level. -/
theorem heat_first_exit_step {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} (hS : ∀ᵐ y ∂μ, y ∈ S) {f g : X → ℝ} (hf : Integrable f μ)
    (hg : Measurable g) {x : X} {b c M H P : ℝ} (hx : b ≤ g x)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hAll : ∀ y ∈ S, f y ≤ M)
    (hGood : ∀ y ∈ S, c ≤ g y → f y ≤ H)
    (hBad : (μ {y | b-c < |g y-g x|}).toReal ≤ P) :
    (∫ y, f y ∂μ) ≤ M*P+H := by
  let B := {y : X | b-c < |g y-g x|}
  have hMeas : Measurable (fun y => |g y-g x|) :=
    continuous_abs.measurable.comp (hg.sub (measurable_const (a := g x)))
  have hB : MeasurableSet B := measurableSet_lt measurable_const hMeas
  have hbad : (∫ y in B, f y ∂μ) ≤ M*P := by
    have hcomp : (∫ y in B, f y ∂μ) ≤ ∫ _ in B, M ∂μ := by
      apply integral_mono_ae hf.restrict (integrable_const M)
      filter_upwards [ae_restrict_of_ae (s := B) hS] with y hy
      exact hAll y hy
    rw [setIntegral_const,smul_eq_mul] at hcomp
    exact hcomp.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hBad hM))
  have hgood : (∫ y in Bᶜ, f y ∂μ) ≤ H := by
    have hcomp : (∫ y in Bᶜ, f y ∂μ) ≤ ∫ _ in Bᶜ, H ∂μ := by
      apply integral_mono_ae hf.restrict (integrable_const H)
      filter_upwards [ae_restrict_of_ae (s := Bᶜ) hS,ae_restrict_mem hB.compl] with y hy hyB
      apply hGood y hy
      have he : |g y-g x| ≤ b-c := le_of_not_gt (show ¬ b-c < |g y-g x| from hyB)
      have hxy := (neg_le_abs (g y-g x)).trans he
      linarith only [hx,hxy]
    rw [setIntegral_const,smul_eq_mul] at hcomp
    apply hcomp.trans
    have hmass := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ (Bᶜ)))
    rw [measure_univ,ENNReal.toReal_one] at hmass
    simpa only [Measure.real,one_mul] using mul_le_mul_of_nonneg_right hmass hH
  rw [← integral_add_compl hB hf]
  exact add_le_add hbad hgood

/-- Finite first-exit expansion for a sequence of heat transitions, ordered
by successively shorter remaining times. Each exceptional transition is
charged only the remaining heat supremum. -/
theorem heat_first_exit_finite {S : Set X} {g : X → ℝ} (hg : Measurable g)
    (μ : ℕ → X → Measure X) (f : ℕ → X → ℝ) {b M P : ℕ → ℝ}
    {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hprob : ∀ k x, x ∈ S → IsProbabilityMeasure (μ k x))
    (hSupp : ∀ k x, x ∈ S → ∀ᵐ y ∂μ k x, y ∈ S)
    (hFi : ∀ k x, x ∈ S → Integrable (f (k+1)) (μ k x))
    (hRec : ∀ k x, x ∈ S → f k x = ∫ y, f (k+1) y ∂μ k x)
    (hM : ∀ k, 0 ≤ M k) (hP : ∀ k, 0 ≤ P k)
    (hF : ∀ k y, y ∈ S → f k y ≤ M k)
    (hTail : ∀ k x, x ∈ S →
      ((μ k x) {y | b k-b (k+1) < |g y-g x|}).toReal ≤ P k)
    (hEnd : ∀ x ∈ S, b N ≤ g x → f N x ≤ R) :
    ∀ x ∈ S, b 0 ≤ g x → f 0 x ≤ (∑ k ∈ Finset.range N, M (k+1)*P k)+R := by
  have main (j : ℕ) (hj : j ≤ N) : ∀ x ∈ S, b j ≤ g x →
      f j x ≤ (∑ k ∈ Finset.Ico j N, M (k+1)*P k)+R := by
    refine Nat.decreasingInduction (motive := fun k _ => ∀ x ∈ S, b k ≤ g x →
      f k x ≤ (∑ j ∈ Finset.Ico k N, M (j+1)*P j)+R) ?_ ?_ hj
    · intro k hkl ih x hx hxb
      let : IsProbabilityMeasure (μ k x) := hprob k x hx
      rw [hRec k x hx]
      have hH : 0 ≤ (∑ j ∈ Finset.Ico (k+1) N, M (j+1)*P j)+R :=
        add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hM (j+1)) (hP j))) hR
      have hstep := heat_first_exit_step (hSupp k x hx) (hFi k x hx) hg hxb
        (hM (k+1)) hH (hF (k+1)) (ih) (hTail k x hx)
      calc
        _ ≤ M (k+1)*P k+((∑ j ∈ Finset.Ico (k+1) N, M (j+1)*P j)+R) := hstep
        _ = _ := by rw [← add_assoc,Finset.sum_eq_sum_Ico_succ_bot hkl]
    · intro x hx hxb
      simpa using hEnd x hx hxb
  intro x hx hb
  simpa only [Nat.Ico_zero_eq_range] using main 0 (Nat.zero_le _) x hx hb

end YauGap.Moving
