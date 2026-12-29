module
public import R532.ActualDiagonalExpandedCell
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_eLpNorm_rpow {f:ℝ→ℂ}{r:ℝ}(hr:0<r):
    eLpNorm' f r volume ^r=∫⁻x,‖f x‖ₑ^r:=by
  rw[eLpNorm'_eq_lintegral_eNorm,←ENNReal.rpow_mul,one_div_mul_cancel hr.ne',ENNReal.rpow_one]

def diagonalNearSum (L l:ℝ)(I:Finset ℤ)(f:ℤ→ℝ→ℂ)(y:ℝ):ℂ:=
  ∑i∈I,(diagonalExpandedCell L l i).indicator (f i) y
def diagonalFarSum (L l:ℝ)(I:Finset ℤ)(f:ℤ→ℝ→ℂ)(y:ℝ):ℂ:=
  ∑i∈I,(diagonalExpandedCell L l i)ᶜ.indicator (f i) y

theorem diagonalNearFar_sum (L l:ℝ)(I:Finset ℤ)(f:ℤ→ℝ→ℂ)(y:ℝ):
    diagonalNearSum L l I f y+diagonalFarSum L l I f y=∑i∈I,f i y:=by
  unfold diagonalNearSum diagonalFarSum
  rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases H:y∈diagonalExpandedCell L l i <;> simp[H]

theorem diagonalNear_norm {L:ℝ}(hL:0≤L){r:ℝ}(hr:1≤r):
    ∃C≥0,∀l>0,∀(I:Finset ℤ)(f:ℤ→ℝ→ℂ),(∀i∈I,Measurable (f i))→
      (∀i∈I,eLpNorm' (f i) r volume≠⊤)→
      eLpNorm' (diagonalNearSum L l I f) r volume≠⊤∧
      (eLpNorm' (diagonalNearSum L l I f) r volume).toReal^r≤
        C*∑i∈I,(eLpNorm' (f i) r volume).toReal^r:=by
  obtain ⟨C,hC,H⟩:=diagonalNear_sum_power hL hr
  refine ⟨C,hC,?_⟩
  intro l hl I f hf hFin
  have hr0:=zero_lt_one.trans_le hr
  have Hpow:eLpNorm' (diagonalNearSum L l I f) r volume ^r≤
      ENNReal.ofReal C*∑i∈I,eLpNorm' (f i) r volume ^r:=by
    simp_rw[diagonal_eLpNorm_rpow hr0]
    calc
      _≤∫⁻y,ENNReal.ofReal C*∑i∈I,‖f i y‖ₑ^r:=by
        apply lintegral_mono
        intro y
        simp_rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        have he:∑i∈I,ENNReal.ofReal (‖f i y‖^r)=ENNReal.ofReal (∑i∈I,‖f i y‖^r):=by
          clear hf hFin
          induction I using Finset.induction_on with
          | empty=>simp
          | @insert i I hi IH=>
            rw[Finset.sum_insert hi,Finset.sum_insert hi,IH,ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Finset.sum_nonneg fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)]
        rw[he,←ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (H l hl I f y)
      _=_:=by
        rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum]
        exact fun i hi=>(hf i hi).enorm.pow_const _
  have hRFin:ENNReal.ofReal C*∑i∈I,eLpNorm' (f i) r volume ^r≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun i hi=>
      ENNReal.rpow_ne_top_of_nonneg hr0.le (hFin i hi)))
  have hNFin:eLpNorm' (diagonalNearSum L l I f) r volume≠⊤:=by
    intro h
    rw[h,ENNReal.top_rpow_of_pos hr0] at Hpow
    exact hRFin (top_le_iff.mp Hpow)
  refine ⟨hNFin,?_⟩
  have Hreal:=ENNReal.toReal_mono hRFin Hpow
  rw[←ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,ENNReal.toReal_sum
    (fun i hi=>ENNReal.rpow_ne_top_of_nonneg hr0.le (hFin i hi))] at Hreal
  simpa only[←ENNReal.toReal_rpow] using Hreal
end
end R532
