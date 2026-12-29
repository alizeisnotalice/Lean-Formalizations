module
public import R532.ActualRWMiddleMultiples

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

def RWNicelyMiddle (s t ε:ℝ):Prop:=
  ∃a:ℝ,0 < a∧∀C:ℝ,1 ≤ C→∃c:ℝ,0 < c∧∃N₀:ℕ,∀n ≥ N₀,∀M:ℕ,0 < M→
    ∀D:NiceConfig n s ((delta n)^(-a)) C M,
    pointNC (delta n) t ((delta n)^(-a)) D.P →
    c*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M

/-- Actual all-scale middle-regime normalized ratio, conditional only on
the separate true AD-local estimate. Padding is literal injective label
lift with unchanged point/row/tube cardinalities. -/
theorem rw_actual_nice_middle_of_AD {s t ε:ℝ}
    (hs:0 < s)(hst:s < t)(htu:t < 2-s)(hε:0 < ε)
    (hAD:∀u > 0,RWADInput s u):RWNicelyMiddle s t ε:=by
  let ε₀:=min ε ((s+t)/4)
  have hε₀:0 < ε₀:=lt_min hε (by linarith)
  have hε₀le:ε₀ ≤ ε:=min_le_left _ _
  have hε₀st:ε₀ ≤ (s+t)/4:=min_le_right _ _
  obtain ⟨a,ha,T,hT,H⟩:=rw_actual_nice_middle_multiples_of_AD hs hst htu hε₀ hAD
  let b:=a/2
  have hb:0 < b:=by positivity
  refine ⟨b,hb,?_⟩
  intro C hC
  obtain ⟨c,hc,N₀,H₀⟩:=H (C*(2:ℝ)^T) (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)))
  obtain ⟨N₁,H₁⟩:=dyadic_poly_eventual (show 0 < a/2 by positivity) ((2:ℝ)^(2*(T+1))) (by positivity) 0
  refine ⟨c,hc,max N₁ (T*N₀+1),?_⟩
  intro n hn M hM D hNC
  let m:=n/T+1
  let d:=T*m-n
  have hm:N₀ ≤ m:=by
    have hn1:T*N₀+1 ≤ n:=(le_max_right _ _).trans hn
    have h:=Nat.div_mul_le_self n T
    have h':=Nat.mod_lt n hT
    have h'' :=Nat.mod_add_div n T
    dsimp[m]
    by_contra! hbad
    have hh:T*(n/T+1) ≤ T*N₀:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at hh
    nlinarith
  have hnM:n ≤ T*m:=by
    have h:=Nat.mod_add_div n T
    have h':=Nat.mod_lt n hT
    dsimp[m]
    rw [Nat.mul_add]
    omega
  have hEq:n+d=T*m:=by dsimp[d];omega
  have hd:d ≤ T:=by
    have h:T*(n/T) ≤ n:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self n T
    dsimp[d,m];rw [Nat.mul_add];omega
  have hL:(2:ℝ)^(2*(T+1)) ≤ (delta n)^(-a/2):=by
    simpa only [pow_zero,mul_one,neg_div] using H₁ n ((le_max_left _ _).trans hn)
  have hA:0 ≤ (delta n)^(-b):=Real.rpow_nonneg (delta_pos n).le _
  have hA':(2:ℝ)^(2*(T+1))*(delta n)^(-b) ≤ (delta (n+d))^(-a):=by
    calc
      _ ≤ (delta n)^(-a/2)*(delta n)^(-b):=mul_le_mul_of_nonneg_right hL hA
      _=(delta n)^(-a):=by rw [←Real.rpow_add (delta_pos n)];congr 1;dsimp[b];ring
      _ ≤ _:=by
        rw [delta_rpow,delta_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith [show 0 ≤ a*(d:ℝ) by positivity]
  have hs1:s ≤ 2:=by linarith
  let D':NiceConfig (n+d) s ((delta (n+d))^(-a)) (C*(2:ℝ)^T) M:=
    (D.padDepth hd hs.le hs1 hA (by linarith)).enlarge hA'
  have hD'P:D'.P=D.P.image (padLabel d):=rfl
  have hD'U:D'.U=D.U.image (padLabel d):=rfl
  have hNC':pointNC (delta (n+d)) t ((delta (n+d))^(-a)) D'.P:=by
    rw [hD'P]
    exact pointNC_enlarge (delta_pos _) hA' (pad_pointNC hd (hs.le.trans hst.le) (by linarith) hA hNC)
  let E:NiceConfig (T*m) s ((delta (T*m))^(-a)) (C*(2:ℝ)^T) M:=(D'.castDepth hEq).enlarge (by rw [hEq])
  have heP:E.P=D'.P:=by dsimp only [E];change (D'.castDepth hEq).P=D'.P;exact NiceConfig.castDepth_P D' hEq
  have heU:E.U=D'.U:=by dsimp only [E];change (D'.castDepth hEq).U=D'.U;exact NiceConfig.castDepth_U D' hEq
  have hE:pointNC (delta (T*m)) t ((delta (T*m))^(-a)) E.P:=by rw [heP,←hEq];exact hNC'
  have hG:=H₀ m hm M hM E hE
  rw [heU,hD'U,padLabel_card] at hG
  apply le_trans (mul_le_mul_of_nonneg_left _ hc.le) hG
  calc
    _ ≤ (delta n)^(-(s+t)/2+ε₀):=Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith)
    _ ≤ _:=by
      rw [delta_rpow,delta_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnM':(n:ℝ) ≤ (T*m:ℕ):=by exact_mod_cast hnM
      have H:=mul_le_mul_of_nonneg_left hnM' (show 0 ≤ (s+t)/2-ε₀ by linarith)
      nlinarith only [H]

end
end R532.OS29
