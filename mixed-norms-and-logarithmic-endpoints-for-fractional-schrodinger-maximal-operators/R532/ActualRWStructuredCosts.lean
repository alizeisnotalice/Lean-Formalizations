module
public import R532.ActualRWStructuredRatios

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem rwMulti_base_exp_eq {T c d:ℕ}(hcd:c ≤ d)(ε:ℝ):
    (1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))=(delta (T*(d-c)))^(-ε):=by
  calc
    _ = ((2:ℝ)^(-(T:ℝ)))^(-ε*((d:ℝ)-c)):=by
      rw [Nat.cast_pow,one_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] <;> norm_num
    _ = (2:ℝ)^(-(T:ℝ)*(-ε*((d:ℝ)-c))):=(Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    _ = _:=by rw [delta_rpow,Nat.cast_mul,Nat.cast_sub hcd];congr 1;ring

/-- Exact small-power loss control for each real selected interval; the
constant 2^(2T) arises only from genuine dyadic interpolation. -/
theorem rwMulti_actual_structured_costs {T N c d l:ℕ}{γ ell εb τ:ℝ}
    (hγ:0 < γ)(hell:0 ≤ ell)(hT:0 < T)(hcd:c ≤ d)(hLen:τ*(N:ℝ) ≤ (d:ℝ)-c)
    (hBig:8/γ ≤ τ*N)(hεb:εb ≤ γ/4)
    (hLoss:ell*((12^(l+1):ℕ):ℝ) ≤ γ*τ/4)
    (hRow:ell*((1+7*l:ℕ):ℝ) ≤ γ*τ/4):
    let n:=T*(d-c)
    let K:=(delta (T*N))^(-ell)
    let a:=(1/((2^T:ℕ):ℝ))^(-εb*((d:ℝ)-c))*(2:ℝ)^(2*T)
    K^(12^(l+1)) ≤ (delta n)^(-γ) ∧ a^2 ≤ (delta n)^(-γ) ∧
      a*K^(12^(l+1)) ≤ (delta n)^(-γ) ∧ K^(1+7*l) ≤ (delta n)^(-γ):=by
  intro n K a
  have hN:0 ≤ (N:ℝ):=Nat.cast_nonneg _
  have hLen':τ*N ≤ ((d-c:ℕ):ℝ):=by rw [Nat.cast_sub hcd];exact hLen
  have hExp (m:ℕ)(hm:ell*m ≤ γ*τ/4):K^m ≤ (delta n)^(-γ/4):=by
    dsimp [K,n]
    rw [delta_rpow_nat_pow,delta_rpow,delta_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have H1:=mul_le_mul_of_nonneg_right hm hN
    have H2:=mul_le_mul_of_nonneg_left hLen' (show 0 ≤ γ/4 by positivity)
    have H12:ell*m*N ≤ γ/4*((d-c:ℕ):ℝ):=by nlinarith only [H1,H2]
    have H3:=mul_le_mul_of_nonneg_left H12 (Nat.cast_nonneg (α:=ℝ) T)
    nlinarith only [H3]
  have hK:=hExp (12^(l+1)) hLoss
  have hKrow:=hExp (1+7*l) hRow
  have h2:(2:ℝ)^(2*T) ≤ (delta n)^(-γ/4):=by
    rw [←Real.rpow_natCast,delta_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [n]
    push_cast
    have H:= (div_le_iff₀ hγ).mp (hBig.trans hLen')
    have H':2 ≤ γ*((d-c:ℕ):ℝ)/4:=by linarith
    have H'' :=mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg (α:=ℝ) T)
    nlinarith only [H'']
  have ha:a ≤ (delta n)^(-γ/2):=by
    dsimp only [a]
    rw [rwMulti_base_exp_eq hcd]
    change (delta n)^(-εb)*2^(2*T) ≤ _
    calc
      _ ≤ (delta n)^(-γ/4)*(delta n)^(-γ/4):=mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : -γ/4 ≤ -εb)) h2 (by positivity) (Real.rpow_nonneg (delta_pos n).le _)
      _=(delta n)^(-γ/2):=by rw [←Real.rpow_add (delta_pos n)];congr 1;ring
  have hA:0 ≤ a:=by dsimp[a];positivity
  have hK0:0 ≤ K^(12^(l+1)):=by dsimp[K];exact pow_nonneg (Real.rpow_nonneg (delta_pos _).le _) _
  refine ⟨hK.trans (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : -γ ≤ -γ/4)),?_,?_,hKrow.trans (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : -γ ≤ -γ/4))⟩
  · calc
      _ ≤ ((delta n)^(-γ/2))^2:=pow_le_pow_left₀ hA ha 2
      _=(delta n)^(-γ):=by rw [←Real.rpow_natCast,←Real.rpow_mul (delta_pos n).le];congr 1;ring
  · calc
      _ ≤ (delta n)^(-γ/2)*(delta n)^(-γ/4):=mul_le_mul ha hK hK0 (Real.rpow_nonneg (delta_pos n).le _)
      _=(delta n)^(-(3*γ/4)):=by rw [←Real.rpow_add (delta_pos n)];congr 1;ring
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : -γ ≤ -(3*γ/4))

end
end R532.OS29
