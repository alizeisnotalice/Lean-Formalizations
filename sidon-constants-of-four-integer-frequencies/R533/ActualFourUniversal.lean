module
public import R533.ActualFourNormalization
public import R533.ActualAccumulationSet

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

theorem normalizedSidonValues_all_frequency_sets:
    normalizedSidonValues={s:ℝ|∃n:Fin 4→ℤ,Function.Injective n∧sidonConstant n=s}:=by
  ext s
  constructor
  · rintro ⟨A,B,H,hn,hs⟩
    exact ⟨fourTuple A B H,fourTuple_injective hn.1 hn.2.1 hn.2.2.1,hs⟩
  · rintro ⟨n,hn,hs⟩
    obtain ⟨A,B,H,hN,hS,_⟩:=actual_four_universal_normalization n hn
    exact ⟨A,B,H,hN,hS.symm.trans hs⟩

theorem actual_four_universal_threshold (n:Fin 4→ℤ)(hn:Function.Injective n):
    (¬repeatedDifference n→sidonConstant n<Real.sqrt 2)∧
    (repeatedDifference n→Real.sqrt 2≤sidonConstant n):=by
  obtain ⟨A,B,H,hN,hS,hR⟩:=actual_four_universal_normalization n hn
  rw[hS,hR]
  exact ⟨actual_distinct_strict hN,actual_repeated_sidon_lower hN⟩

end
end R533.Actual
