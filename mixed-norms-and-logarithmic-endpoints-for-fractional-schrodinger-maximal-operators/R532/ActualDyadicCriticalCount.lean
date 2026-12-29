module
public import R532.ActualKernelRows
public import R532.ActualUniformDistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- The actual two-sided critical scale, with arbitrary positive
spatial mass L. No assumption on the location of its maximizing index. -/
def actualCriticalScale (L:ℝ)(j:ℕ):ℝ:=min ((2:ℝ)^j*L) (((2:ℝ)^j*L)⁻¹)

theorem actualCriticalScale_nonneg {L:ℝ}(hL:0<L)(j:ℕ):0≤actualCriticalScale L j:=
  actualScaleMin_nonneg (by positivity)

theorem actualCriticalScale_le_one {L:ℝ}(hL:0<L)(j:ℕ):actualCriticalScale L j≤1:=
  actualScaleMin_le_one (by positivity)

/-- Quantitative count of every dyadic index where the remainder
exceeds the stated threshold. The width is independent of L. -/
theorem actualCriticalScale_count {L e z:ℝ}(hL:0<L)(he:0<e)(hz:0<z)(hz1:z≤1):
    ∃bad:Finset ℕ,
      (∀j,j∈bad↔z<(actualCriticalScale L j)^e)∧
      (bad.card:ℝ)≤2*(-Real.log z)/(e*Real.log 2)+1:=by
  let w:ℝ:=(-Real.log z)/(e*Real.log 2)
  let v:ℝ:=Real.log L/Real.log 2
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hw:0≤w:=div_nonneg (neg_nonneg.mpr (Real.log_nonpos hz.le hz1)) (mul_pos he h2).le
  have hLocal(j:ℕ)(hj:z<(actualCriticalScale L j)^e): -w<(j:ℝ)+v∧(j:ℝ)+v<w:=by
    let X:ℝ:=2^j*L
    have hX:0<X:=by dsimp[X];positivity
    have hXa:0<actualCriticalScale L j:=lt_min hX (inv_pos.mpr hX)
    have h₁:z<X^e:=hj.trans_le (Real.rpow_le_rpow hXa.le (min_le_left _ _) he.le)
    have h₂:z<(X⁻¹)^e:=hj.trans_le (Real.rpow_le_rpow hXa.le (min_le_right _ _) he.le)
    have hlogX:Real.log X=(j:ℝ)*Real.log 2+Real.log L:=by
      dsimp[X];rw [Real.log_mul (by positivity) hL.ne',Real.log_pow]
    have hLog₁:=Real.log_lt_log hz h₁
    have hLog₂:=Real.log_lt_log hz h₂
    rw [Real.log_rpow hX,hlogX] at hLog₁
    rw [Real.log_rpow (inv_pos.mpr hX),Real.log_inv,hlogX] at hLog₂
    have hDen:0<e*Real.log 2:=mul_pos he h2
    constructor
    · change -((-Real.log z)/(e*Real.log 2)) < (j:ℝ)+Real.log L/Real.log 2
      rw [←neg_div]
      apply (div_lt_iff₀ hDen).2
      field_simp [h2.ne']
      nlinarith only [hLog₁,mul_lt_mul_of_pos_right hLog₁ h2]
    · change (j:ℝ)+Real.log L/Real.log 2<(-Real.log z)/(e*Real.log 2)
      apply (lt_div_iff₀ hDen).2
      field_simp [h2.ne']
      nlinarith only [hLog₂,mul_lt_mul_of_pos_right hLog₂ h2]
  let M:ℕ:=⌈max (w-v) 0⌉₊
  let bad:Finset ℕ:=(range M).filter (fun j=>z<(actualCriticalScale L j)^e)
  have hMem:∀j,j∈bad↔z<(actualCriticalScale L j)^e:=by
    intro j
    constructor
    · exact fun h=>(mem_filter.mp h).2
    · intro h
      apply mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ((Nat.lt_ceil).2 ?_),h⟩
      have hJ: (j:ℝ)<w-v:=by linarith [(hLocal j h).2]
      exact hJ.trans_le (le_max_left _ _)
  refine ⟨bad,hMem,?_⟩
  by_cases hb:bad.Nonempty
  · let m:=bad.min' hb
    have hm:m∈bad:=bad.min'_mem hb
    have hml:=hLocal m ((hMem m).mp hm)
    let f(j:ℕ):ℕ:=j-m
    have hMap:MapsTo f (bad:Set ℕ) (Finset.range (⌈2*w⌉₊):Set ℕ):=by
      intro j hj
      have hj':j∈bad:=hj
      have hMj:m≤j:=bad.min'_le _ hj'
      have hJl:=hLocal j ((hMem j).mp hj')
      apply Finset.mem_range.mpr
      apply (Nat.lt_ceil).2
      change ((j-m:ℕ):ℝ)<2*w
      rw [Nat.cast_sub hMj]
      linarith [hml.1,hJl.2]
    have hInj:InjOn f (bad:Set ℕ):=by
      intro j hj k hk heq
      have hj':m≤j:=bad.min'_le _ hj
      have hk':m≤k:=bad.min'_le _ hk
      dsimp[f] at heq
      omega
    have hCard:=card_le_card_of_injOn f hMap hInj
    rw [card_range] at hCard
    have hCard':(bad.card:ℝ)≤(⌈2*w⌉₊:ℕ):=by exact_mod_cast hCard
    have hCeil:=Nat.ceil_lt_add_one (show 0≤2*w by positivity)
    exact (hCard'.trans hCeil.le).trans_eq (by dsimp[w];ring)
  · have hEmpty:bad=∅:=not_nonempty_iff_eq_empty.mp hb
    rw [hEmpty, Finset.card_empty,Nat.cast_zero]
    exact (show (0:ℝ)≤2*w+1 by positivity).trans_eq (by dsimp[w];ring)

end
end R532
