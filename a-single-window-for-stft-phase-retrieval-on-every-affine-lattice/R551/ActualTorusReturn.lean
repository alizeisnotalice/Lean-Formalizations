module
public import R551.ActualExplicitTheorem
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Card
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set
open scoped BigOperators

theorem fractional_bucket_lt (x : ℝ) (M : ℕ) (hM : 0<M) :
    ⌊(M:ℝ)*Int.fract x⌋₊ < M := by
  apply Nat.floor_lt (by positivity : 0≤(M:ℝ)*Int.fract x) |>.mpr
  exact mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one _)

theorem fractional_bucket_bound (x y : ℝ) (M : ℕ) (hM : 0<M)
    (h : ⌊(M:ℝ)*Int.fract x⌋₊ = ⌊(M:ℝ)*Int.fract y⌋₊) :
    |Int.fract x-Int.fract y| ≤ (M:ℝ)⁻¹ := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hxf := Nat.floor_le (show 0≤(M:ℝ)*Int.fract x from mul_nonneg hm.le (Int.fract_nonneg _))
  have hyf := Nat.floor_le (show 0≤(M:ℝ)*Int.fract y from mul_nonneg hm.le (Int.fract_nonneg _))
  have hxt := Nat.lt_floor_add_one ((M:ℝ)*Int.fract x)
  have hyt := Nat.lt_floor_add_one ((M:ℝ)*Int.fract y)
  rw [h] at hxf hxt
  rw [abs_le]
  constructor
  · rw [←one_div,←neg_div, div_le_iff₀ hm]
    linarith
  · rw [←one_div, le_div_iff₀ hm]
    linarith

/-- Pigeonhole return to the integer grid, with a positive integer time index
bounded independently of the chosen return displacement. -/
theorem actual_torus_return {n : ℕ} (u : Fin n → ℝ) (M : ℕ) (hM : 0<M) :
    ∃ (l : ℕ) (k : Fin n → ℤ), 1≤l ∧ l≤M^n ∧
      ‖(l:ℝ) • u - integerCoordinates n k‖ ≤ (M:ℝ)⁻¹ := by
  let N := M^n
  let color (j : Fin (N+1)) (i : Fin n) : Fin M :=
    ⟨⌊(M:ℝ)*Int.fract ((j.val:ℝ)*u i)⌋₊,fractional_bucket_lt _ M hM⟩
  have hninj : ¬Function.Injective color := Fintype.not_injective_of_card_lt color (by simp [N])
  have hex : ∃ j j' : Fin (N+1), j<j' ∧ color j=color j' := by
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨j,j',he,hne⟩ := hninj
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨j,j',h,he⟩
    · exact ⟨j',j,h,he.symm⟩
  obtain ⟨j,j',hj,he⟩ := hex
  let l := j'.val-j.val
  let k (i : Fin n) : ℤ := ⌊(j'.val:ℝ)*u i⌋-⌊(j.val:ℝ)*u i⌋
  have hlj : (l:ℝ)=(j'.val:ℝ)-(j.val:ℝ) := by
    exact Nat.cast_sub (by exact le_of_lt hj)
  refine ⟨l,k,by dsimp [l]; omega,by dsimp [l]; omega,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤(M:ℝ)⁻¹)).mpr
  intro i
  have hbucket := congrArg Fin.val (congrFun he i)
  have hb := fractional_bucket_bound ((j'.val:ℝ)*u i) ((j.val:ℝ)*u i) M hM hbucket.symm
  change ‖(l:ℝ)*u i-(k i:ℝ)‖≤_
  rw [Real.norm_eq_abs,hlj,show (k i:ℝ)=((⌊(j'.val:ℝ)*u i⌋:ℤ):ℝ)-
    ((⌊(j.val:ℝ)*u i⌋:ℤ):ℝ) by simp [k]]
  convert hb using 1
  congr 1
  unfold Int.fract
  ring

end R551
