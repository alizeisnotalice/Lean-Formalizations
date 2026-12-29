module
public import R532.ActualWWGlobalCCompose

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem wwGlobal_suffix_depth (n w N u j:ℕ){η:ℝ}(hw:3 ≤ w)(hTotal:n+w=w*N)(hu:u<N)
    (hη:0<η)(hη1:η ≤ 1)(hTail:Real.sqrt η*(N:ℝ) ≤ (N-u:ℕ))
    (hLarge:2*(w:ℝ) ≤ Real.sqrt η*n)
    (hj:j=min n (w*(N-u)-(w-3))):
    0<j ∧ j ≤ n ∧ j ≤ w*(N-u) ∧ delta j ≤ (delta n)^(Real.sqrt η/2):=by
  have hS:0<Real.sqrt η:=Real.sqrt_pos.2 hη
  have hS1:Real.sqrt η ≤ 1:=by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt hη1
  have hLen:Real.sqrt η*(n+w) ≤ (w*(N-u):ℕ):=by
    have H:=mul_le_mul_of_nonneg_left hTail (Nat.cast_nonneg (α:=ℝ) w)
    have hEq:(n:ℝ)+w=(w:ℝ)*N:=by exact_mod_cast hTotal
    push_cast
    rw [hEq]
    convert H using 1 <;> ring
  let m:=w*(N-u)
  have hM:j ≤ m:=by rw [hj];exact (min_le_right _ _).trans (Nat.sub_le _ _)
  have hJ:j ≤ n:=by rw [hj];exact min_le_left _ _
  have hJlow:Real.sqrt η*n/2 ≤ (j:ℝ):=by
    by_cases h:n ≤ m-(w-3)
    · rw [hj,min_eq_left h]
      have H:=mul_le_mul_of_nonneg_right hS1 (Nat.cast_nonneg (α:=ℝ) n)
      linarith
    · have hM0:w ≤ m:=by unfold m;exact (by simpa using Nat.mul_le_mul_left w (show 1 ≤ N-u by omega))
      have hMcast:(w:ℝ) ≤ m:=by exact_mod_cast hM0
      have hW3:w-3 ≤ m:=by omega
      rw [hj,min_eq_right (le_of_not_ge h),Nat.cast_sub hW3,Nat.cast_sub hw]
      change Real.sqrt η*n/2 ≤ (m:ℝ)-((w:ℝ)-3)
      have H:0 ≤ Real.sqrt η*(w:ℝ):=by positivity
      change Real.sqrt η*(↑n+↑w) ≤ (m:ℝ) at hLen
      nlinarith only [hLen,hLarge,H]
  have hj0:0<j:=by
    have H:0<Real.sqrt η*n/2:=by
      have hn:0<(n:ℝ):=by
        by_contra! h
        have H:=mul_nonpos_of_nonneg_of_nonpos hS.le h
        have hwp:0<(w:ℝ):=by exact_mod_cast (show 0<w by omega)
        linarith
      positivity
    exact_mod_cast H.trans_le hJlow
  have hp:delta j ≤ (delta n)^(Real.sqrt η/2):=by
    rw [show delta j=(2:ℝ)^(-(j:ℝ)) by unfold delta; rw [←Real.rpow_intCast]; push_cast <;> rfl,
      show delta n=(2:ℝ)^(-(n:ℝ)) by unfold delta; rw [←Real.rpow_intCast]; push_cast <;> rfl,←Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  exact ⟨hj0,hJ,hM,hp⟩

def wwGlobalCBlockGain (n w:ℕ)(c C' η:ℝ):ℝ:=
  c*(delta w)^η/(64*(2*C'+1)*(2*((n+w:ℕ):ℝ)+1))

/-- The local layer size and logarithm bounds give one common density
product at the actual suffix; the global proof can choose g from
this expression before any local block choice. -/
theorem wwGlobal_C_block_gain (n w m j k k':ℕ){s η ε c C':ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hη:0 ≤ η)(hη1:η ≤ 1)(he:0 ≤ ε)(he1:ε ≤ 1)
    (hc:0<c)(hC:0 ≤ C')(hj:j ≤ m)(hkEq:(k:ℝ)=(delta n)^(-s))
    (hLo:(delta (n+w))^(-s+η) ≤ (k':ℝ))(hHi:(k':ℝ) ≤ (delta (n+w))^(-s-η)):
    2*wwGlobalCBlockGain n w c C' η*(delta n)^η*(delta j)^(-1+ε)*k ≤
      c/(32*(2*C'+1)*((Nat.log 2 k':ℝ)+1))*(delta m)^(-1+ε)*k':=by
  have hNw:0<delta (n+w):=delta_pos _
  have hNw1:delta (n+w) ≤ 1:=delta_le_one _
  have hK:0<(k:ℝ):=hkEq ▸ (Real.rpow_pos_of_pos (delta_pos n) _)
  have hHi':(k':ℝ) ≤ (2:ℝ)^(2*(n+w)):=by
    have H:=hHi.trans (Real.rpow_le_rpow_of_exponent_ge hNw hNw1 (show -2 ≤ -s-η by linarith))
    have hEq: (delta (n+w))^(-2:ℝ)=(2:ℝ)^(2*(n+w)):=by
      rw [show delta (n+w)=(2:ℝ)^(-((n+w:ℕ):ℝ)) by unfold delta; rw [←Real.rpow_intCast]; push_cast <;> rfl,
        ←Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2),←Real.rpow_natCast]
      congr 1;push_cast;ring
    exact H.trans_eq hEq
  have hLog:Nat.log 2 k' ≤ 2*(n+w):=(Nat.log_mono_right (by exact_mod_cast hHi')).trans_eq (Nat.log_pow (by norm_num) _)
  have hLg:((Nat.log 2 k':ℝ)+1) ≤ 2*((n+w:ℕ):ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hLog
  have hCoeff: c/(32*(2*C'+1)*(2*((n+w:ℕ):ℝ)+1)) ≤ c/(32*(2*C'+1)*((Nat.log 2 k':ℝ)+1)):=by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact mul_le_mul_of_nonneg_left hLg (by positivity)
  have hLow:(delta w)^η*(delta n)^η*k ≤ (k':ℝ):=by
    apply (le_trans ?_ hLo)
    rw [delta_add,Real.mul_rpow (delta_pos n).le (delta_pos w).le,hkEq,Real.rpow_add (delta_pos n),Real.rpow_add (delta_pos w)]
    have hW:1 ≤ (delta w)^(-s):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos w) (delta_le_one _) (by linarith)
    calc
      _ ≤ ((delta w)^η*(delta n)^η*(delta n)^(-s))*(delta w)^(-s):=le_mul_of_one_le_right (by positivity [delta_pos n,delta_pos w]) hW
      _=_:=by ring
  have hDelta:delta m ≤ delta j:=by
    rw [show m=j+(m-j) by omega]
    exact delta_add_le_left _ _
  have hPow:(delta j)^(-1+ε) ≤ (delta m)^(-1+ε):=Real.rpow_le_rpow_of_nonpos (delta_pos _) hDelta (by linarith)
  calc
    _ = (c/(32*(2*C'+1)*(2*((n+w:ℕ):ℝ)+1)))*((delta j)^(-1+ε))*((delta w)^η*(delta n)^η*k):=by
      unfold wwGlobalCBlockGain;field_simp [show 2*C'+1≠0 by positivity,show 2*((n+w:ℕ):ℝ)+1≠0 by positivity] <;> ring
    _ ≤ _:=mul_le_mul (mul_le_mul hCoeff hPow (Real.rpow_nonneg (delta_pos _).le _) (by positivity)) hLow (by positivity [delta_pos n,delta_pos w]) (by positivity [delta_pos m])

end
end R532.OS29
