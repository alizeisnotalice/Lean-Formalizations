module
public import R532.ActualWWGridShadeScale

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual polynomial and uniformization losses can be paid from
any prescribed positive terminal-scale exponent. Block width is
chosen first, then the dimensionless constants of the local proof;
these constants do not constrain the exponent. -/
theorem ww_actual_loss_ledger {τ ζ:ℝ}(hτ:0 < τ)(hζ:0 < ζ):
    ∃w₀:ℕ,∀w≥w₀,∀A:ℝ,0 ≤ A → ∀p:ℕ,∃N₀:ℕ,
      ∀N≥N₀,∀b < N,τ*(N:ℝ) ≤ (N:ℝ)-b → 
      A*(((w*N:ℕ):ℝ)+3)^p*(2*(2*w+1):ℝ)^(N-b+1)  ≤  (delta (w*(N-b)))^(-ζ):=by
  obtain ⟨w₀,Hw⟩:=dyadic_poly_eventual (show 0 < ζ/4 by positivity) 8 (by norm_num) 1
  refine ⟨max 1 w₀,?_⟩
  intro w hw A hA p
  have hw1:1 ≤ w:=(le_max_left _ _).trans hw
  have hwpos:0 < (w:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  obtain ⟨N₀,H⟩:=dyadic_poly_eventual (show 0 < ζ*τ/2 by positivity) A hA p
  refine ⟨N₀,?_⟩
  intro N hN b hb hLen
  have hWN:N ≤ w*N:=by simpa using Nat.mul_le_mul_right N hw1
  have hPoly:=H (w*N) (hN.trans hWN)
  have hBranch':(2*(2*w+1):ℝ) ≤ (delta w)^(-ζ/4):=by
    have H':=Hw w ((le_max_right _ _).trans hw)
    simp only [pow_one] at H'
    rw[show -(ζ/4) = -ζ/4 by ring] at H'
    exact (by nlinarith : (2*(2*w+1):ℝ) ≤ 8*((w:ℝ)+3)).trans H'
  have hLen':τ*((w*N:ℕ):ℝ) ≤ (w*(N-b):ℕ):=by
    have H':=(mul_le_mul_of_nonneg_left hLen hwpos.le)
    push_cast at *
    rw[Nat.cast_sub hb.le]
    nlinarith only [H']
  have hP:(delta (w*N))^(-ζ*τ/2) ≤ (delta (w*(N-b)))^(-ζ/2):=by
    rw[delta_rpow,delta_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H':=mul_le_mul_of_nonneg_left hLen' (show 0 ≤ ζ/2 by positivity)
    push_cast at *
    nlinarith only [H']
  have hPower:(2*(2*w+1):ℝ)^(N-b+1)  ≤  (delta (w*(N-b)))^(-ζ/2):=by
    calc
      _ ≤ ((delta w)^(-ζ/4))^(N-b+1):=pow_le_pow_left₀ (by positivity) hBranch' _
      _ ≤ _:=by
        rw[←Real.rpow_natCast,←Real.rpow_mul (delta_pos _).le,delta_rpow,delta_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hN':(1:ℝ) ≤ (N-b:ℕ):=by exact_mod_cast (show 1 ≤ N-b by omega)
        have H':=(mul_le_mul_of_nonneg_left (show ((N-b:ℕ):ℝ)+1 ≤ 2*(N-b:ℕ) by linarith) (show 0 ≤ ζ*(w:ℝ)/4 by positivity))
        push_cast at *
        nlinarith only [H']
  calc
    _ ≤ (delta (w*(N-b)))^(-ζ/2) * (delta (w*(N-b)))^(-ζ/2) :=
      mul_le_mul (hPoly.trans (by rw[show -(ζ*τ/2) = -ζ*τ/2 by ring]; exact hP)) hPower (by positivity) (Real.rpow_nonneg (delta_pos _).le _)
    _ = _ := by rw[←Real.rpow_add (delta_pos _)]; congr 1; ring

theorem ww_actual_fixed_loss {τ ζ:ℝ}(hτ:0 < τ)(hζ:0 < ζ)(w:ℕ)(hw:0 < w)(A:ℝ)(hA:0 ≤ A)(p:ℕ):
    ∃N₀:ℕ,∀N≥N₀,∀b < N,τ*(N:ℝ) ≤ (N:ℝ)-b → 
      A*(((w*N:ℕ):ℝ)+3)^p ≤ (delta (w*(N-b)))^(-ζ):=by
  obtain ⟨N₀,H⟩:=dyadic_poly_eventual (show 0 < ζ*τ by positivity) A hA p
  refine ⟨N₀,?_⟩
  intro N hN b hb hLen
  have hh:N ≤ w*N:=by simpa using Nat.mul_le_mul_right N (show 1 ≤ w by omega)
  refine (H (w*N) (hN.trans hh)).trans ?_
  rw[delta_rpow,delta_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have H':=mul_le_mul_of_nonneg_left hLen (show 0 ≤ ζ*(w:ℝ) by positivity)
  push_cast
  rw[Nat.cast_sub hb.le]
  nlinarith only [H']

end
end R532.OS29
