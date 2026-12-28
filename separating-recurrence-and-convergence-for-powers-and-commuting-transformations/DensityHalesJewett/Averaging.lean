module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-! Finite averaging and the numerical part of the proof. All expectations here
are finite uniform means; no Ramsey theorem is used. -/
namespace DensityHalesJewett
open scoped BigOperators

noncomputable def mean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

section Mean
variable {ι : Type*} [Fintype ι] [Nonempty ι]

@[simp] theorem mean_const (c : ℝ) : mean (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [mean, Finset.sum_const, nsmul_eq_mul, hn]

theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

omit [Nonempty ι] in
theorem mean_add (f g : ι → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

omit [Nonempty ι] in
theorem mean_sub (f g : ι → ℝ) : mean (fun i => f i - g i) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

omit [Nonempty ι] in
theorem mean_mul (c : ℝ) (f : ι → ℝ) : mean (fun i => c * f i) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Observation 2.2, numerical step: every individual deficit is bounded
by the total deficit. `p` is the vector of word-membership probabilities. -/
theorem nearly_uniform {p : ι → ℝ} {ρ ε a : ℝ}
    (hcap : ∀ i, p i ≤ a) (havg : ρ ≤ mean p)
    (hclose : a ≤ ρ + ε / Fintype.card ι) (i : ι) : ρ - ε ≤ p i := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  have hsum : (∑ j, (a - p j)) = (Fintype.card ι : ℝ) * (a - mean p) := by
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold mean
    rw [mul_sub]
    field_simp
  have hsingle : a - p i ≤ ∑ j, (a - p j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hcap j)) (Finset.mem_univ i)
  have he : (Fintype.card ι : ℝ) * (a - ρ) ≤ ε := by
    have hh := (le_div_iff₀ hn).mp (show a - ρ ≤ ε / Fintype.card ι by linarith)
    simpa [mul_comm] using hh
  have ha : ρ ≤ a := by
    calc ρ ≤ mean p := havg
      _ ≤ mean (fun _ : ι => a) := mean_mono hcap
      _ = a := mean_const a
  have hsum' : (Fintype.card ι : ℝ) * (a - mean p) ≤ ε :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left havg a) hn.le).trans he
  linarith

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

noncomputable def prob (P : ι → Prop) : ℝ := mean fun i => indicator (P i)

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem prob_nonneg (P : ι → Prop) : 0 ≤ prob P := by
  rw [← mean_const (ι := ι) 0]
  exact mean_mono fun i => indicator_nonneg (P i)

theorem prob_le_one (P : ι → Prop) : prob P ≤ 1 := by
  rw [← mean_const (ι := ι) 1]
  exact mean_mono fun i => indicator_le_one (P i)

/-- Elementary finite union bound; the family is allowed to be empty. -/
theorem indicator_exists_le_sum {κ : Type*} [Fintype κ] (P : κ → Prop) :
    indicator (∃ j, P j) ≤ ∑ j, indicator (P j) := by
  classical
  by_cases h : ∃ j, P j
  · obtain ⟨j, hj⟩ := h
    have hsingle := Finset.single_le_sum (f := fun j => indicator (P j))
      (fun j _ => indicator_nonneg (P j)) (Finset.mem_univ j)
    have hex : ∃ k, P k := ⟨j, hj⟩
    simpa [indicator, hj, hex] using hsingle
  · simp [indicator, h]

/-- The arithmetic in the final display: the missing-line bound forces the
line probability to be at most `3 ε / ρ`. -/
theorem line_probability_bound {ρ ε p c : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (hlower : ρ - ε ≤ c) (hupper : c ≤ (ρ + ε) * (1 - p) + ε) :
    p ≤ 3 * ε / ρ := by
  apply (le_div_iff₀ hρ).2
  nlinarith [mul_nonneg hε hp]

/-- The final contradiction, with the smaller-alphabet density bound, the
union bound, and the missing-line estimate as explicit hypotheses. -/
theorem final_contradiction {ρ ε a l e : ℝ}
    (_hρ : 0 < ρ) (_hε : 0 ≤ ε) (_hl : 0 ≤ l)
    (hchoice : a + ε * (1 + 3 * l / ρ) < ρ)
    (hlower : ρ - ε ≤ e) (hupper : e ≤ a + l * (3 * ε / ρ)) : False := by
  have heq : ε * (1 + 3 * l / ρ) = ε + l * (3 * ε / ρ) := by ring
  rw [heq] at hchoice
  linarith

omit [Nonempty ι] in
/-- Changing the sample space by a bijection preserves the finite mean. -/
theorem mean_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (f : κ → ℝ) :
    mean (fun i => f (e i)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

omit [Nonempty ι] in
/-- Fubini for finite uniform sampling, in product form. -/
theorem mean_prod {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun ij : ι × κ => f ij.1 ij.2) = mean (fun i => mean (f i)) := by
  unfold mean
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type', div_eq_mul_inv, ← Finset.sum_mul]
  rw [mul_inv_rev]
  ring

omit [Nonempty ι] in
/-- Fubini for two independently sampled variables. -/
theorem mean_comm {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  unfold mean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

omit [Nonempty ι] in
/-- Linearity through a finite sum. -/
theorem mean_sum {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => ∑ j, f i j) = ∑ j, mean (fun i => f i j) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Finite union bound in probability form. -/
theorem prob_exists_le_sum {κ : Type*} [Fintype κ] (P : ι → κ → Prop) :
    prob (fun i => ∃ j, P i j) ≤ ∑ j, prob (fun i => P i j) := by
  unfold prob
  rw [← mean_sum]
  exact mean_mono fun i => indicator_exists_le_sum (P i)

omit [Nonempty ι] in
/-- Uniform probability agrees exactly with cardinality density. -/
theorem prob_eq_card (P : ι → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card ι := by
  unfold prob mean indicator
  congr 1
  rw [← Finset.sum_boole (R := ℝ) P Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [hi]

/-- Averaging the deterministic missing-line inequality. -/
theorem average_missing {c m : ι → ℝ} {τ ε : ℝ}
    (h : ∀ i, c i ≤ τ * (1 - m i) + ε) : mean c ≤ τ * (1 - mean m) + ε := by
  calc
    mean c ≤ mean (fun i => τ * (1 - m i) + ε) := mean_mono h
    _ = _ := by rw [mean_add, mean_mul, mean_sub, mean_const, mean_const]

end Mean
end DensityHalesJewett
