module
public import R532.OS29.BranchPad

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- The actual all-dyadic-scale weak Furstenberg gain in normalized
ratio form. No regularity, uniform tree, product cover, incidence
gain or projection theorem is assumed on top of the stated
finite nonconcentration hypotheses. -/
theorem actual_nice_weak_ratio {s t C:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2)(hC:1 ≤ C):
    ∃e:ℝ,0 < e∧∃N:ℕ,∀n ≥ N,∀M:ℕ,0 < M→
      ∀D:NiceConfig n s ((delta n)^(-e)) C M,
      pointNC (delta n) t ((delta n)^(-e)) D.P→
      (delta n)^(-s-e) < (D.U.card:ℝ)/M:=by
  obtain ⟨v,hv,ell,g,hEll,hg,hMulti⟩:=actual_nice_weak_ratio_multiples hs hs1 hst ht2
  let w:=2*v
  have hw:0 < w:=by dsimp [w];omega
  obtain ⟨m₀,hM⟩:=hMulti (C*(2:ℝ)^w) (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)))
  let e:=min (ell/4) (g/4)
  have he:0 < e:=lt_min (by positivity) (by positivity)
  have heEll:e ≤ ell/4:=min_le_left _ _
  have heg:e ≤ g/4:=min_le_right _ _
  obtain ⟨N₀,hN₀⟩:=dyadic_poly_eventual (show 0 < ell/2 by positivity) ((2:ℝ)^(2*(w+1))) (by positivity) 0
  refine ⟨e,he,max N₀ (w*m₀+1),?_⟩
  intro n hn M hMp D hNC
  have hn₀:N₀ ≤ n:=(le_max_left _ _).trans hn
  have hn1:w*m₀+1 ≤ n:=(le_max_right _ _).trans hn
  let m:=n/w+1
  let d:=w*m-n
  have hm:m₀ ≤ m:=by
    have h:=Nat.div_mul_le_self n w
    have h':=Nat.mod_lt n hw
    have h'' :=Nat.mod_add_div n w
    dsimp [m]
    by_contra! hbad
    have hh: w*(n/w+1) ≤ w*m₀:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at hh
    nlinarith
  have hnM:n ≤ w*m:=by
    have h:=Nat.mod_add_div n w
    have h':=Nat.mod_lt n hw
    dsimp [m]
    rw [Nat.mul_add]
    omega
  have hEq:n+d=w*m:=by dsimp [d];omega
  have hd:d ≤ w:=by
    have h:w*(n/w) ≤ n:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self n w
    dsimp [d,m]
    rw [Nat.mul_add]
    omega
  have hL:(2:ℝ)^(2*(w+1)) ≤ (delta n)^(-ell/2):=by
    have hh:=hN₀ n hn₀
    simpa only [pow_zero,mul_one,neg_div] using hh
  have hA:0 ≤ (delta n)^(-e):=Real.rpow_nonneg (delta_pos _).le _
  have hA':(2:ℝ)^(2*(w+1))*(delta n)^(-e) ≤ (delta (n+d))^(-ell):=by
    calc
      _ ≤ (delta n)^(-ell/2)*(delta n)^(-e):=mul_le_mul_of_nonneg_right hL hA
      _ = (delta n)^(-(ell/2+e)):=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
      _ ≤ (delta n)^(-ell):=delta_loss_mono (by linarith)
      _ ≤ _:=by rw [delta_rpow,delta_rpow];apply Real.rpow_le_rpow_of_exponent_le (by norm_num);push_cast;nlinarith
  let D':NiceConfig (n+d) s ((delta (n+d))^(-ell)) (C*(2:ℝ)^w) M:=
    (D.padDepth hd hs.le (by linarith) hA (by linarith)).enlarge hA'
  have hD'P:D'.P=D.P.image (padLabel d):=rfl
  have hD'U:D'.U=D.U.image (padLabel d):=rfl
  have hNC':pointNC (delta (n+d)) t ((delta (n+d))^(-ell)) D'.P:=by
    rw [hD'P]
    exact pointNC_enlarge (delta_pos _) hA' (pad_pointNC hd (hs.le.trans hst.le) ht2 hA hNC)
  let E:NiceConfig (w*m) s ((delta (w*m))^(-ell)) (C*(2:ℝ)^w) M:=(D'.castDepth hEq).enlarge (by rw [hEq])
  have heP:E.P=D'.P:=by dsimp only [E];change (D'.castDepth hEq).P=D'.P;exact NiceConfig.castDepth_P D' hEq
  have heU:E.U=D'.U:=by dsimp only [E];change (D'.castDepth hEq).U=D'.U;exact NiceConfig.castDepth_U D' hEq
  have hE:pointNC (delta (w*m)) t ((delta (w*m))^(-ell)) E.P:=by rw [heP,←hEq];exact hNC'
  have hG:=hM m hm M hMp E hE
  rw [heU,hD'U,padLabel_card] at hG
  apply lt_of_le_of_lt _ hG
  rw [delta_rpow,delta_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hnM':(n:ℝ) ≤ (w*m:ℕ):=by exact_mod_cast hnM
  have h1:=mul_le_mul_of_nonneg_right (show s+e ≤ s+g/2 by linarith) (Nat.cast_nonneg (α:=ℝ) n)
  have h2:=mul_le_mul_of_nonneg_left hnM' (show 0 ≤ s+g/2 by positivity)
  nlinarith only [h1,h2]

end
end R532.OS29
