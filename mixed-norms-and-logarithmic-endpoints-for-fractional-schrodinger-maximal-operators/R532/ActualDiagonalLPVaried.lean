module
public import R532.ActualDiagonalLPWeightCutoff
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section

theorem diagonalVariedSymbol_near (χ ψ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)(hSupp':FractionalAnnularSupport ψ){i j:ℕ}{ξ:ℝ}
    (hi:diagonalDyadicSymbol χ i ξ≠0)(hj:diagonalDyadicSymbol ψ j ξ≠0): j ≤ i + 2 := by
  have hi':=diagonalDyadicSymbol_band χ hSupp i hi
  have hj':=diagonalDyadicSymbol_band ψ hSupp' j hj
  by_contra H
  have Hpow:(2:ℝ)^(i+3)≤2^j:=pow_le_pow_right₀ (by norm_num) (by omega)
  rw[pow_add] at Hpow
  norm_num at Hpow
  nlinarith [pow_pos (by norm_num:0<(2:ℝ)) i]

theorem diagonalVariedSymbol_overlap (n:ℕ)(χ:Fin n→ℝ→ℂ)(hSupp:∀i,FractionalAnnularSupport (χ i))
    (D:ℝ)(hD:0≤D)(hB:∀i ξ,‖χ i ξ‖≤D)(ξ:ℝ):
    (∑i:Fin n,‖diagonalDyadicSymbol (χ i) i.val ξ‖ₑ^(2:ℝ))≤3*(ENNReal.ofReal D)^(2:ℝ):=by
  let S:Finset (Fin n):=Finset.univ.filter (fun i=>diagonalDyadicSymbol (χ i) i.val ξ≠0)
  have he:(∑i:Fin n,‖diagonalDyadicSymbol (χ i) i.val ξ‖ₑ^(2:ℝ))=
      ∑i∈S,‖diagonalDyadicSymbol (χ i) i.val ξ‖ₑ^(2:ℝ):=by
    rw[Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:diagonalDyadicSymbol (χ i) i.val ξ=0 <;> simp[h]
  have hcard:S.card≤3:=by
    by_cases hS:S.Nonempty
    · let a:=S.min' hS
      have ha:a∈S:=S.min'_mem hS
      have hA:diagonalDyadicSymbol (χ a) a.val ξ≠0:=(Finset.mem_filter.mp ha).2
      apply (Finset.card_le_card_of_injOn (fun i:Fin n=>i.val-a.val)
        (t:=Finset.range 3) ?_ ?_).trans_eq (Finset.card_range 3)
      · intro i hi
        have HH:=diagonalVariedSymbol_near (χ a) (χ i) (hSupp a) (hSupp i) hA (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by change i.val-a.val<3;omega)
      · intro i hi j hj h
        have hi' : a ≤ i := S.min'_le _ hi
        have hj' : a ≤ j := S.min'_le _ hj
        apply Fin.ext
        change a.val ≤ i.val at hi'
        change a.val ≤ j.val at hj'
        dsimp at h
        omega
    · simp[Finset.not_nonempty_iff_eq_empty.mp hS]
  rw[he]
  calc
    _≤∑i∈S,(ENNReal.ofReal D)^(2:ℝ):=by
      apply Finset.sum_le_sum
      intro i hi
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw[←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB i _)
    _=(S.card:ℝ≥0∞)*(ENNReal.ofReal D)^(2:ℝ):=by simp
    _≤_:=mul_le_mul' (by exact_mod_cast hcard) le_rfl

end
end R532
