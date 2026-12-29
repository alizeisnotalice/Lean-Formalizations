module
public import R532.OS29.RegularUniformAllC

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def NiceConfig.enlarge_inc {n M:ℕ}{s A C K C':ℝ}(D:NiceConfig n s A C M)(hA:A ≤ K)(hC:C ≤ C'):
    NiceConfig n s K C' M:=
  {P:=D.P,U:=D.U,rows:=D.rows,P_pos:=D.P_pos,P_box:=D.P_box,row_sub:=D.row_sub,row_card:=D.row_card,
    row_nc:=fun p hp=>slopeNC_enlarge (delta_pos n) hA (D.row_nc p hp),
    row_inc:=fun p hp T hT=>⟨(D.row_inc p hp T hT).1.trans (mul_le_mul_of_nonneg_right hC (delta_pos n).le),(D.row_inc p hp T hT).2⟩}

theorem pointNC_lower_dimension {d s u A:ℝ}{P:Finset GridPoint}(hd:0 < d)(hs:0 ≤ s)(hsu:s ≤ u)(hA:1 ≤ A)
    (h:pointNC d u A P):pointNC d s A P:=by
  intro p r hr
  by_cases hr1:r ≤ 1
  · exact (h p r hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hd.trans_le hr) hr1 hsu) (by linarith)) (by positivity))
  · have h':1 ≤ A*r^s:=one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (le_of_not_ge hr1) hs)
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((P.filter (fun z=>gridDist d p z ≤ r)).card:ℝ) ≤ P.card).trans
      (by simpa using mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg P.card))

theorem nice_ratio_normal {n M:ℕ}{s A B C K ε:ℝ}{a b:ℕ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hA:1 ≤ A)(hC:1 ≤ C)(hK:2 ≤ K)(hM:0 < M)
    (hAa:A ≤ K^a)(hBb:B ≤ K^b*(delta n)^(-ε))(hB:0 ≤ B)
    (hKC:8*C ≤ K)(hKn:(n+1:ℝ) ≤ K)
    (D:NiceConfig n s A C M)(hP:pointNC (delta n) s B D.P):
    (delta n)^(-s+ε)/K^(a+b+3) ≤ (D.U.card:ℝ)/M:=by
  let d:=delta n
  have hd:=delta_pos n
  have hK1:1 ≤ K:=by linarith
  have hKp:0 < K:=by linarith
  have hMp:0 < (M:ℝ):=by exact_mod_cast hM
  have h:=actual_A5 n hs le_rfl hA hB hC hMp.le hMp.le D.P D.P_pos D.U D.rows hP
    (fun p hp q hq=>box_dist_le_one (D.P_box p hp) (D.P_box q hq)) D.row_sub D.row_nc
    (fun p hp=>by rw [D.row_card p hp]; exact ⟨le_rfl,le_rfl⟩) D.row_inc
  have hCpow:(8*C)^s ≤ K:=loss_rpow_le hK1 (by linarith) hKC hs1
  have h2:(2:ℝ)^s ≤ K:=loss_rpow_le hK1 (by norm_num) hK hs1
  have hCoef:A*(8*C*d)^s*((n+1:ℝ)*B*2^s) ≤ K^(a+b+3)*d^(s-ε):=by
    rw [Real.mul_rpow (by positivity : 0 ≤ 8*C) hd.le]
    calc
      _ ≤ K^a*(K*d^s)*(K*(K^b*d^(-ε))*K):=by gcongr
      _ = _:=by rw [Real.rpow_sub hd,pow_add,pow_add,Real.rpow_neg hd.le]; ring
  have h1:(M:ℝ)^2 ≤ (D.U.card:ℝ)*(K^(a+b+3)*d^(s-ε))*M:=by
    calc
      _ ≤ _:=h
      _ = (D.U.card:ℝ)*(A*(8*C*d)^s*((n+1:ℝ)*B*2^s))*M:=by ring
      _ ≤ _:=by gcongr
  have hM':(M:ℝ) ≤ (D.U.card:ℝ)*(K^(a+b+3)*d^(s-ε)):=
    (mul_le_mul_iff_left₀ hMp).mp (by simpa [pow_two] using h1)
  apply (le_div_iff₀ hMp).2
  apply (mul_le_mul_iff_left₀ (show 0 < K^(a+b+3)*d^(s-ε) by positivity)).mp
  have hi:d^(-s+ε)*d^(s-ε)=1:=by rw [←Real.rpow_add hd,show -s+ε+(s-ε)=0 by ring,Real.rpow_zero]
  calc
    _ = (M:ℝ):=by field_simp [hKp.ne']; nlinarith only [hi]
    _ ≤ _:=hM'

/-- Actual loss exponent for the verified multiscale selection.
All growth depends on the finite number of selected scales. -/
def branchLossExp (j a:ℕ):ℕ:=(j+1)*a+2*j*j+8*j

theorem branch_rw_loss_bound {K B:ℝ}(hK:4 ≤ K)(hB:1 ≤ B){a:ℕ}(hBa:B ≤ K^a)(j:ℕ):
    rwMultiLoss K j B ≤ K^(branchLossExp j a):=by
  have hK1:1 ≤ K:=by linarith
  have hKp:0 < K:=by linarith
  induction j generalizing B a with
  |zero=>simpa [rwMultiLoss,branchLossExp] using hBa
  |succ j ih=>
    have h1:1 ≤ 2*B*K^3:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
    have h2:2*B*K^3 ≤ K^(a+4):=by
      calc
        _ ≤ K*K^a*K^3:=by gcongr; linarith
        _ = _:=by rw [pow_add]; ring
    have h3:2*B*K^5 ≤ K^(a+6):=by
      calc
        _ ≤ K*K^a*K^5:=by gcongr; linarith
        _ = _:=by rw [pow_add]; ring
    rw [rwMultiLoss]
    calc
      _ ≤ K^(branchLossExp j (a+4))*K^(a+6):=mul_le_mul (ih h1 h2) h3 (by positivity) (by positivity)
      _ = _:=by rw [←pow_add]; congr 1; unfold branchLossExp; ring
     
theorem branch_rw_loss_fixed {K:ℝ}(hK:4 ≤ K){j L:ℕ}(hJL:j ≤ L):
    rwMultiLoss K j 1 ≤ K^(10*(L+1)^2):=by
  have hK1:1 ≤ K:=by linarith
  apply (branch_rw_loss_bound (a:=0) hK le_rfl (by simp) j).trans
  apply pow_le_pow_right₀ hK1
  have h1:j*j ≤ L*L:=Nat.mul_le_mul hJL hJL
  unfold branchLossExp
  nlinarith

end
end R532.OS29
