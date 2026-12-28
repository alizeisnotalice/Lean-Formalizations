module
public import DensityHalesJewett.Sections

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance {X : Type*} : DecidableEq X := Classical.decEq X

/-- Sum over the range of an injection. The summation on the right counts each
point of the range exactly once, including when the domain is empty. -/
theorem sum_range_indicator {X Y : Type*} [Fintype X] [Fintype Y]
    (f : Y → X) (hf : Function.Injective f) (P : X → Prop) :
    (∑ x, indicator (P x ∧ ∃ y, f y = x)) = ∑ y, indicator (P (f y)) := by
  classical
  let S := Finset.univ.image f
  have hmem (x : X) : x ∈ S ↔ ∃ y, f y = x := by simp [S]
  calc
    _ = ∑ x ∈ S, indicator (P x ∧ ∃ y, f y = x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      have hn : ¬ ∃ y, f y = x := fun he => hx ((hmem x).2 he)
      simp [indicator, hn]
    _ = ∑ x ∈ S, indicator (P x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [indicator, (hmem x).1 hx]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hf h)

/-- Numerical tiling argument: `K` indexes tiles, `U` their equally-sized
parameter cubes, and the injective map `f` enumerates the covered points. -/
theorem tiling_bound {X K U : Type*} [Fintype X] [Nonempty X]
    [Fintype K] [Fintype U] [Nonempty U]
    (f : K × U → X) (hf : Function.Injective f) (C M : X → Prop)
    {τ ε : ℝ} (hτ : 0 ≤ τ)
    (hdisj : ∀ x, C x → ¬ M x)
    (hconstant : ∀ t : K, (∀ u, M (f (t,u))) ∨ (∀ u, ¬ M (f (t,u))))
    (hlocal : ∀ t : K, mean (fun u : U => indicator (C (f (t,u)))) ≤ τ)
    (herror : prob (fun x => ¬ ∃ z, f z = x) ≤ ε) :
    prob C ≤ τ * (1 - prob M) + ε := by
  classical
  let R (x : X) : Prop := ∃ z, f z = x
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  have hsum (t : K) : (∑ u : U, indicator (C (f (t,u)))) ≤
      τ * ∑ u : U, indicator (¬ M (f (t,u))) := by
    rcases hconstant t with hm | hm
    · have hc (u : U) : ¬ C (f (t,u)) := fun h => hdisj _ h (hm u)
      simp [indicator, hc, hm]
    · have hlocal' := (div_le_iff₀ hn).mp (hlocal t)
      simpa [indicator, hm, nsmul_eq_mul, mul_comm] using hlocal'
  have hmass : prob (fun x => C x ∧ R x) ≤ τ * prob (fun x => ¬ M x ∧ R x) := by
    unfold prob mean
    change (∑ x, indicator (C x ∧ ∃ z, f z = x)) / _ ≤
      τ * ((∑ x, indicator (¬ M x ∧ ∃ z, f z = x)) / _)
    rw [sum_range_indicator f hf C, sum_range_indicator f hf (fun x => ¬ M x)]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hsum t
  have hrem : prob (fun x => ¬ R x) ≤ ε := herror
  have hsplit : prob C ≤ prob (fun x => C x ∧ R x) + prob (fun x => ¬ R x) := by
    unfold prob
    rw [← mean_add]
    apply mean_mono
    intro x
    by_cases hc : C x <;> by_cases hr : R x <;> simp [indicator, hc, hr]
  have hcover : prob (fun x => ¬ M x ∧ R x) ≤ 1 - prob M := by
    have heq : prob (fun x => ¬ M x) = 1 - prob M := by
      unfold prob
      rw [← mean_const (ι := X) 1, ← mean_sub]
      congr 1
      funext x
      by_cases h : M x <;> simp [indicator, h]
    rw [← heq]
    apply mean_mono
    intro x
    by_cases hm : M x <;> by_cases hr : R x <;> simp [indicator, hm, hr]
  exact hsplit.trans ((add_le_add hmass hrem).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hcover hτ) ε))

variable {α κ η K : Type*} [Fintype α] [Fintype κ]
  [Fintype η] [Fintype K]

/-- A finite family of disjoint subspaces covering all but `ε` of the cube.
The family may be empty; its index type is finite. -/
structure Partition (T : K → Subspace η (Option α) κ) (ε : ℝ) : Prop where
  injective : Function.Injective (fun z : K × Word (Option α) η => T z.1 z.2)
  error : prob (fun x : Word (Option α) κ => ¬ ∃ z : K × Word (Option α) η, T z.1 z.2 = x) ≤ ε

end DensityHalesJewett
