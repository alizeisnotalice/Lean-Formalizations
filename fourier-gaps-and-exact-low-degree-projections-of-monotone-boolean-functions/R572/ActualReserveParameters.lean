module
public import R572.ActualComparableCount
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem real_nat_pow_exp {x:ℝ} (hx:0<x) (k:ℕ) : x^k=Real.exp ((k:ℝ)*Real.log x) := by
  rw [Real.exp_natCast_mul,Real.exp_log hx]

theorem actual_reserve_geometry :
    ∀ ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧ ∃N:ℕ,∀n≥N,∀d:ℕ,1≤d →
    (d:ℝ)^2*Real.log ((n:ℝ)+1)≤δ*n →
      ∃ D:ReserveSystem n d,
      Real.exp (-(Real.log 2/2+ε)*n)≤regionFraction (comparableRegion D.points) ∧
      regionFraction (comparableRegion D.points)≤Real.exp (-(Real.log 2/2-ε)*n) := by
  intro ε hε
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  let δ:=min (Real.log 2/100) (ε/100)
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_gt (max 4 (Real.log 2/ε))
  refine ⟨δ,hδ,N,?_⟩
  intro n hn d hd hBound
  have hNn:(N:ℝ)≤n:=by exact_mod_cast hn
  have hN4:4≤n := by exact_mod_cast (show (4:ℝ)≤n from (le_max_left _ _).trans (hN.le.trans hNn))
  have hnR:0≤(n:ℝ):=by positivity
  have hD:1≤(d:ℝ):=by exact_mod_cast hd
  have hδ1:δ≤Real.log 2/100:=min_le_left _ _
  have hδ2:δ≤ε/100:=min_le_right _ _
  have hL:Real.log 2≤Real.log ((n:ℝ)+1):=Real.log_le_log (by norm_num) (by
    have hh:(4:ℝ)≤n:=by exact_mod_cast hN4
    linarith)
  have hLL:0≤Real.log ((n:ℝ)+1):=hLog.le.trans hL
  have hD2:(d:ℝ)≤(d:ℝ)^2:=by nlinarith
  have hDlog:(d:ℝ)^2*Real.log 2≤Real.log 2/100*n :=
    (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (hBound.trans (mul_le_mul_of_nonneg_right hδ1 hnR))
  have h100:100*(d:ℝ)^2≤n := by
    apply (le_of_mul_le_mul_right ?_ hLog)
    nlinarith only [hDlog]
  have hd6:6*d≤n := by
    have h:(6:ℝ)*(d:ℝ)≤n:=by nlinarith only [hD2,h100,show 0≤(d:ℝ) by positivity]
    exact_mod_cast h
  have hCard:=Nat.mul_le_mul (reserveDirection_card_bound hN4 hd (by omega : d≤n))
    (reserve_hamming_card_bound hd hd6)
  rw [←pow_add] at hCard
  have hPow:(n+1)^(12*d^2+(7*d^2))≤2^(n/2) := by
    have hR:((n:ℝ)+1)^(12*d^2+(7*d^2))≤(2:ℝ)^(n/2:ℕ) := by
      rw [real_nat_pow_exp (by positivity),real_nat_pow_exp (by norm_num : (0:ℝ)<2)]
      apply Real.exp_le_exp.mpr
      have hFloor:(n:ℝ)/4≤(n/2:ℕ) := by
        have he:(n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n≤2*(n/2)+1 by omega)
        have hn4:(4:ℝ)≤n:=by exact_mod_cast hN4
        linarith
      have hδ3:19*δ≤Real.log 2/4 := by linarith
      have hB1:=mul_le_mul_of_nonneg_right hδ3 hnR
      have hB2:=mul_le_mul_of_nonneg_right hFloor hLog.le
      push_cast
      nlinarith only [hBound,hB1,hB2]
    exact_mod_cast hR
  obtain ⟨D⟩:=exists_reserveSystem (by omega : 3*d≤n) (hCard.trans hPow)
  refine ⟨D,?_,?_⟩
  · have hC:=comparableRegion_lower D.points D.points_nonempty
    unfold regionFraction
    calc
      _ ≤ ((2:ℝ)^(n/2:ℕ))/(2:ℝ)^n := by
        rw [real_nat_pow_exp (by norm_num : (0:ℝ)<2),real_nat_pow_exp (by norm_num : (0:ℝ)<2),←Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have hFloor:(n:ℝ)/2-1≤(n/2:ℕ) := by
          have he:(n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n≤2*(n/2)+1 by omega)
          linarith
        have hL1:Real.log 2/ε≤(n:ℝ):=(le_max_right _ _).trans (hN.le.trans hNn)
        have hL2:= (div_le_iff₀ hε).mp hL1
        nlinarith only [mul_le_mul_of_nonneg_right hFloor hLog.le,hL2]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)
  · have hCardD:=D.points_card
    have hP:=reservePoint_card_bound hN4 hd (by omega : d≤n)
    rw [←hCardD] at hP
    have hUpper: (comparableRegion D.points).card≤(n+1)^(14*d^2)*2^(n/2+3*d+2) :=
      (reserve_comparable_upper D).trans (Nat.mul_le_mul_right _ hP)
    unfold regionFraction
    calc
      _ ≤ (((n:ℝ)+1)^(14*d^2)*(2:ℝ)^(n/2+3*d+2:ℕ))/(2:ℝ)^n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hUpper) (by positivity)
      _ ≤ _ := by
        rw [real_nat_pow_exp (by positivity : 0<(n:ℝ)+1),real_nat_pow_exp (by norm_num : (0:ℝ)<2),real_nat_pow_exp (by norm_num : (0:ℝ)<2),←Real.exp_add,←Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have hFloor:((n/2:ℕ):ℝ)≤(n:ℝ)/2 := by
          have he:2*((n/2:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*(n/2)≤n by omega)
          linarith
        have hDsq:3*(d:ℝ)+2≤5*(d:ℝ)^2 := by nlinarith
        have hG: (3*(d:ℝ)+2)*Real.log 2≤5*(d:ℝ)^2*Real.log ((n:ℝ)+1) :=
          mul_le_mul hDsq hL hLog.le (by positivity)
        have hδ3:19*δ≤ε:=by linarith
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hFloor hLog.le,hG,hBound,mul_le_mul_of_nonneg_right hδ3 hnR]

end R572
