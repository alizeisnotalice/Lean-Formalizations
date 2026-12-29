module
public import R532.ActualDiagonalLPFamily
public import R532.ActualAnnularFractionalSum
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section

def diagonalDyadicSymbol (χ:ℝ→ℂ)(j:ℕ)(ξ:ℝ):ℂ:=χ (ξ/(2:ℝ)^j)

theorem diagonalDyadicSymbol_band (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)(j:ℕ){ξ:ℝ}
    (h:diagonalDyadicSymbol χ j ξ≠0):
    (2:ℝ)^j/2≤|ξ| ∧ |ξ|≤2*(2:ℝ)^j:=by
  have H:1/2≤|ξ/(2:ℝ)^j|∧|ξ/(2:ℝ)^j|≤2:=by
    by_contra H
    exact h (hSupp _ H)
  rw[abs_div,abs_of_pos (by positivity:(0:ℝ)<2^j)] at H
  exact ⟨by linarith[(le_div_iff₀ (by positivity:(0:ℝ)<2^j)).mp H.1],
    (div_le_iff₀ (by positivity:(0:ℝ)<2^j)).mp H.2⟩

theorem diagonalDyadicSymbol_near (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ){i j:ℕ}{ξ:ℝ}
    (hi:diagonalDyadicSymbol χ i ξ≠0)(hj:diagonalDyadicSymbol χ j ξ≠0): j ≤ i + 2 := by
  have hi':=diagonalDyadicSymbol_band χ hSupp i hi
  have hj':=diagonalDyadicSymbol_band χ hSupp j hj
  by_contra H
  have Hpow:(2:ℝ)^(i+3)≤2^j:=pow_le_pow_right₀ (by norm_num) (by omega)
  rw[pow_add] at Hpow
  norm_num at Hpow
  nlinarith [pow_pos (by norm_num:0<(2:ℝ)) i]

theorem diagonalDyadicSymbol_overlap (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(n:ℕ)(ξ:ℝ):
    (∑i:Fin n,‖diagonalDyadicSymbol χ i.val ξ‖ₑ^(2:ℝ))≤3*(ENNReal.ofReal D)^(2:ℝ):=by
  let S:Finset (Fin n):=Finset.univ.filter (fun i=>diagonalDyadicSymbol χ i.val ξ≠0)
  have he:(∑i:Fin n,‖diagonalDyadicSymbol χ i.val ξ‖ₑ^(2:ℝ))=
      ∑i∈S,‖diagonalDyadicSymbol χ i.val ξ‖ₑ^(2:ℝ):=by
    rw[Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:diagonalDyadicSymbol χ i.val ξ=0 <;> simp[h]
  have hcard:S.card≤3:=by
    by_cases hS:S.Nonempty
    · let a:=S.min' hS
      have ha:a∈S:=S.min'_mem hS
      have hA:diagonalDyadicSymbol χ a.val ξ≠0:=(Finset.mem_filter.mp ha).2
      apply (Finset.card_le_card_of_injOn (fun i:Fin n=>i.val-a.val)
        (t:=Finset.range 3) ?_ ?_).trans_eq (Finset.card_range 3)
      · intro i hi
        have HH:=diagonalDyadicSymbol_near χ hSupp hA (Finset.mem_filter.mp hi).2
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
      exact ENNReal.ofReal_le_ofReal (hB _)
    _=(S.card:ℝ≥0∞)*(ENNReal.ofReal D)^(2:ℝ):=by simp
    _≤_:=mul_le_mul' (by exact_mod_cast hcard) le_rfl

theorem diagonalDyadicSymbol_smooth (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(j:ℕ):
    ContDiff ℝ ∞ (diagonalDyadicSymbol χ j):=hs.comp (contDiff_id.div_const _)
theorem diagonalDyadicSymbol_compact (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)(j:ℕ):
    HasCompactSupport (diagonalDyadicSymbol χ j):=by
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-2*(2:ℝ)^j) (2*(2:ℝ)^j)) isCompact_Icc
  intro ξ hξ
  have H:= (diagonalDyadicSymbol_band χ hSupp j hξ).2
  exact ⟨by linarith [(neg_abs_le ξ)],(le_abs_self ξ).trans H⟩

theorem diagonalDyadicSymbol_kernel (χ:ℝ→ℂ)(j:ℕ):
    (∫x,‖𝓕⁻ (diagonalDyadicSymbol χ j) x‖)=(∫x,‖𝓕⁻ χ x‖):=by
  let r:ℝ:=2^j
  have hr:0<r:=by dsimp[r];positivity
  change (∫x,‖𝓕⁻ (fun ξ=>χ (ξ/r)) x‖)=_
  simp_rw[lineInv_dilate χ hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  rw[integral_const_mul,Measure.integral_comp_mul_left (fun x=>‖𝓕⁻ χ x‖) r,
    abs_of_pos (inv_pos.mpr hr),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

end
end R532
