module
public import R532.DW24.Dichotomy
public import R532.ActualRWNiceUniformAllC

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section

/-- Exact genuine original strengthened DW24 / WW3.8 all-scale
dichotomy, with its previously separate full RW theorem supplied. -/
theorem actual_DW54_WW38 {s₀ ν ηcap:ℝ}
    (hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hCap:0 < ηcap):
    ∃η:ℝ,0 < η ∧ η ≤ ηcap ∧ η ≤ 1 ∧ 
      ∀T:ℕ,0 < T → ∀C₀:ℕ,1 ≤ C₀ → ∃m₀:ℕ,∀m ≥ m₀,∀s C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ C → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig (T*m) s ((delta (T*m))^(-η)) C M,
      (∀j ≤ m,branchUniformAt D.P (T*j)) → 
      (∀j ≤ m,(delta (T*j))^(-s)*(delta (T*m))^η ≤ ((branchNodes T m D.P j).card:ℝ)) → 
      (D.P.card:ℝ) ≤ (delta (T*m))^(s-ν)*((D.U.card:ℝ)/M)^2∨DWHighSuffix T m s η D.P :=
  actual_DW54_WW38_of_RW hs₀ hs₁ hν hCap
    (fun ε hε=>actual_RW_nice_uniform_all_C hs₀ hs₁ hε)

end
end R532.OS29
