module
public import R532.DW24.LowCase

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact independently proved RW local input, parameter loss before
the arbitrary fixed physical tolerance. -/
def DWNiceAllC (s₀ ε:ℝ):Prop:=
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,DWNiceLocal s₀ ε a c C₀ N₀

/-- Actual finite-grid strengthened DW24 Thm5.4 / WW Thm3.8.
The arbitrary extra η cap permits the stated very small choice.
The result uses the actual full RW incidence theorem only, not any
assumption of the desired dichotomy or geometric multiscale lemma. -/
theorem actual_DW54_WW38_of_RW {s₀ ν ηcap:ℝ}
    (hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hCap:0 < ηcap)
    (hRW:∀ε>0,DWNiceAllC s₀ ε):
    ∃η:ℝ,0 < η ∧ η ≤ ηcap ∧ η ≤ 1 ∧ 
      ∀T:ℕ,0 < T → ∀C₀:ℕ,1 ≤ C₀ → ∃m₀:ℕ,∀m ≥ m₀,∀s C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ C → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig (T*m) s ((delta (T*m))^(-η)) C M,
      (∀j ≤ m,branchUniformAt D.P (T*j)) → 
      (∀j ≤ m,(delta (T*j))^(-s)*(delta (T*m))^η ≤ ((branchNodes T m D.P j).card:ℝ)) → 
      (D.P.card:ℝ) ≤ (delta (T*m))^(s-ν)*((D.U.card:ℝ)/M)^2∨DWHighSuffix T m s η D.P:=by
  let r:=min (s₀/16) (min (ν/64) (1/16:ℝ))
  have hr:0 < r:=lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hrs:r ≤ s₀/16:=min_le_left _ _
  have hrν:r ≤ ν/64:=(min_le_right _ _).trans (min_le_left _ _)
  have hr1:r ≤ 1/16:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨J,hJ⟩:=exists_nat_gt (3/r+1)
  have hJ0:0 < J:=by exact_mod_cast (show 0 < (J:ℝ) by linarith [div_pos (show 0 < (3:ℝ) by norm_num) hr])
  let h:ℝ:=3/J
  have hh:0 < h:=div_pos (by norm_num) (by exact_mod_cast hJ0)
  have hhr:h ≤ r:=by
    have hh':3/r ≤ (J:ℝ):=by linarith
    apply (div_le_iff₀ (show 0 < (J:ℝ) by exact_mod_cast hJ0)).mpr
    nlinarith only [(div_le_iff₀ hr).mp hh']
  let κ:=r/(4*(J:ℝ))
  have hκ:0 < κ:=div_pos hr (by positivity [show 0 < (J:ℝ) by exact_mod_cast hJ0])
  have hJκ:(J:ℝ)*κ=r/4:=by dsimp [κ];field_simp [show (J:ℝ)≠0 by exact_mod_cast hJ0.ne']
  let l:=2*J+1
  let F:=branchFixedLoss l
  have hF:0 < F:=by dsimp [F,branchFixedLoss];omega
  obtain ⟨a,ha,hLocal⟩:=hRW r hr
  let η:=min ηcap (min 1 (min (r^4) (min ((r/4)^2) (min (r*h/4) (min (a*κ/(2*(F:ℝ))) (ν/(56*(l:ℝ))))))))
  have hη:0 < η:=by dsimp [η];positivity [show 0 < (F:ℝ) by exact_mod_cast hF,show 0 < (l:ℝ) by dsimp [l];positivity]
  have hηcap:η ≤ ηcap:=min_le_left _ _
  have hη1:η ≤ 1:=(min_le_right _ _).trans (min_le_left _ _)
  have hη4:η ≤ r^4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη2:η ≤ (r/4)^2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηh:η ≤ r*h/4:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηF:η ≤ a*κ/(2*(F:ℝ)):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hηl:η ≤ ν/(56*(l:ℝ)):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hRoot4:η^(1/4:ℝ) ≤ r:=by
    refine (Real.rpow_le_rpow hη.le hη4 (by norm_num)).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
    norm_num
  have hRoot2:Real.sqrt η ≤ r/4:=(Real.sqrt_le_sqrt hη2).trans_eq (Real.sqrt_sq (by positivity))
  have hηh':η/h ≤ r/4:=(div_le_iff₀ hh).mpr (by nlinarith only [hηh])
  let loss:=η/h+Real.sqrt η+J*κ
  have hLoss:loss ≤ r:=by dsimp [loss];linarith only [hηh',hRoot2,hJκ,hr]
  have hηF':η*(F:ℝ) ≤ a*κ:=by
    have hh:0 < 2*(F:ℝ):=mul_pos (by norm_num) (by exact_mod_cast hF)
    have H:η*(2*(F:ℝ)) ≤ a*κ:=(le_div_iff₀ hh).mp hηF
    nlinarith only [H,mul_nonneg hη.le (show 0 ≤ (F:ℝ) by positivity)]
  have hηl':14*(l:ℝ)*η ≤ ν/4:=by
    have H:η*(56*(l:ℝ)) ≤ ν:=(le_div_iff₀ (by dsimp [l];positivity)).mp hηl
    nlinarith only [H]
  have hErr:2*(4*r+2*loss+h/2) ≤ ν/4:=by linarith only [hLoss,hhr,hrν,hν]
  refine ⟨η,hη,hηcap,hη1,?_⟩
  intro T hT C₀ hC₀
  let Cmax:=C₀+4*l
  obtain ⟨c₀,hc₀,N₀,hRW₀⟩:=hLocal Cmax (by dsimp [Cmax];omega)
  let c:=min c₀ 1
  have hc:0 < c:=lt_min hc₀ zero_lt_one
  have hc1:c ≤ 1:=min_le_right _ _
  have hRW':DWNiceLocal s₀ r a c Cmax N₀:=by
    intro n hn s t A C hs hs' ht ht' hA hA' hC M hM D hNC
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (delta_pos _).le _)).trans
      (hRW₀ n hn s t A C hs hs' ht ht' hA hA' hC M hM D hNC)
  let Cpoly:ℝ:=25*((2:ℝ)^T)^2+4+12+3*(2*(C₀:ℝ)+1)+1
  have hPoly:0 ≤ Cpoly:=by dsimp [Cpoly];positivity
  obtain ⟨Npoly,hNpoly⟩:=dyadic_poly_eventual hη Cpoly hPoly 1
  obtain ⟨Nν,hNν⟩:=dyadic_poly_eventual (show 0 < ν/4 by positivity) (c^(2*J))⁻¹ (by positivity) 0
  obtain ⟨H,hH⟩:=exists_nat_gt ((N₀:ℝ)/κ+1)
  refine ⟨max H (max Npoly Nν),?_⟩
  intro m hm s C hs hs1 hC0 hC M hM D hU hCover
  let n:=T*m
  let K:=(delta n)^(-η)
  have hT1:1 ≤ T:=by omega
  have hmn:m ≤ n:=by dsimp [n];simpa using Nat.mul_le_mul_right m hT1
  have hHbound:(H:ℝ) ≤ m:=by exact_mod_cast (le_max_left _ _).trans hm
  have hm0:0 < m:=by exact_mod_cast (show (0:ℝ) < m by linarith [div_nonneg (show 0 ≤ (N₀:ℝ) by positivity) hκ.le])
  have hNpoly':Npoly ≤ n:=((le_max_left _ _).trans (le_max_right _ _)).trans (hm.trans hmn)
  have hNν':Nν ≤ n:=((le_max_right _ _).trans (le_max_right _ _)).trans (hm.trans hmn)
  have hKpoly:Cpoly*((n:ℝ)+3) ≤ K:=by simpa only [pow_one] using hNpoly n hNpoly'
  have hKc:Cpoly ≤ K:=by
    have h1:1 ≤ (n:ℝ)+3:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (le_mul_of_one_le_right hPoly h1).trans hKpoly
  have hK:4 ≤ K:=(by dsimp [Cpoly];linarith [sq_nonneg ((2:ℝ)^T),Nat.cast_nonneg (α:=ℝ) C₀] : (4:ℝ) ≤ Cpoly).trans hKc
  have hGeom:25*((2:ℝ)^T)^2 ≤ K:=(by dsimp [Cpoly];linarith [sq_nonneg ((2:ℝ)^T),Nat.cast_nonneg (α:=ℝ) C₀] : 25*((2:ℝ)^T)^2 ≤ Cpoly).trans hKc
  have hKJ:(12*(n:ℕ):ℝ)+1 ≤ K:=by
    have hcp:12 ≤ Cpoly:=by dsimp [Cpoly];linarith [sq_nonneg ((2:ℝ)^T),Nat.cast_nonneg (α:=ℝ) C₀]
    have h1:=mul_le_mul_of_nonneg_right hcp (show 0 ≤ (n:ℝ)+3 by positivity)
    linarith only [hKpoly,h1]
  have hRow:3*(2*C+1) ≤ K:=(by dsimp [Cpoly];linarith [sq_nonneg ((2:ℝ)^T),hC] : 3*(2*C+1) ≤ Cpoly).trans hKc
  have hKpow:K ≤ (2:ℝ)^n:=delta_inv_pow_le_base n hη1
  have hCs:C+4*l+2 ≤ Cmax:=by dsimp [Cmax];push_cast;linarith only [hC]
  have hScale:∀d:ℕ,κ*(m:ℝ) ≤ d → N₀ ≤ T*d ∧ K^F ≤ (delta (T*d))^(-a):=by
    intro d hd
    have hN₀:(N₀:ℝ) ≤ κ*m:=by
      have hh:(N₀:ℝ)/κ ≤ m:=by linarith only [hH,hHbound]
      nlinarith only [(div_le_iff₀ hκ).mp hh]
    have hN₀':N₀ ≤ T*d:=by
      have h:(N₀:ℝ) ≤ d:=hN₀.trans hd
      exact (by exact_mod_cast h : N₀ ≤ d).trans (by simpa using Nat.mul_le_mul_right d hT1)
    have hPow:η*(F:ℝ)*(m:ℝ) ≤ a*d:=by
      have h1:=mul_le_mul_of_nonneg_right hηF' (show 0 ≤ (m:ℝ) by positivity)
      have h2:=mul_le_mul_of_nonneg_left hd ha.le
      nlinarith only [h1,h2]
    refine ⟨hN₀',?_⟩
    dsimp [K,n]
    rw [delta_rpow_nat_pow,delta_rpow,delta_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hPow (show 0 ≤ (T:ℝ) by positivity)]
  have hνB:(c^(2*J))⁻¹ ≤ (delta n)^(-ν/4):=by
    simpa only [pow_zero,mul_one,neg_div] using hNν n hNν'
  have hBudget:K^(14*l) ≤ c^(2*J)*(delta n)^(-ν+2*(4*r+2*loss+h/2)):=by
    have hcJ:0 < c^(2*J):=pow_pos hc _
    have h1:K^(14*l)*(c^(2*J))⁻¹ ≤ (delta n)^(-ν+2*(4*r+2*loss+h/2)):=by
      calc
        _ ≤ K^(14*l)*(delta n)^(-ν/4):=mul_le_mul_of_nonneg_left hνB (by positivity)
        _=(delta n)^(-(η*(14*(l:ℝ))+ν/4)):=by dsimp [K];rw [delta_rpow_nat_pow,←Real.rpow_add (delta_pos _)];push_cast;congr 1;ring
        _ ≤ _:=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith only [hErr,hηl',hν])
    calc
      K^(14*l)=c^(2*J)*(K^(14*l)*(c^(2*J))⁻¹):=by field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left h1 hcJ.le
  let τ:=2-s+η^(1/4:ℝ)
  have hτ:0 ≤ τ:=by dsimp [τ];linarith [Real.rpow_nonneg hη.le (1/4:ℝ)]
  have hτ2:τ+h ≤ 2:=by dsimp [τ];linarith only [hs,hrs,hRoot4,hhr,hs₀]
  obtain ⟨q,hq,hqLow,hqUp⟩:=dw_threshold_round hJ0 hτ (by linarith)
  by_cases hTail:Real.sqrt η*(m:ℝ) ≤ (m:ℝ)-dwBinStart J m (dwProfile T m D.P) q
  · exact Or.inr (dw_high_suffix_of_contact hT hm0 hη hτ (by linarith only [hτ2,hh]) D.P_pos hU hqLow hGeom hTail)
  · exact Or.inl (actual_dw_low_case hT hm0 hJ0 hq hs₀ hs hs1 hη.le hκ hr (by linarith only [hs,hrs,hs₀]) hhr hRoot4 hqUp hτ2
      hC0 hK hKJ hKpow hRow hGeom hM (by dsimp [l];omega) hc hc1 hCs hRW' hScale hBudget D hU hCover (le_of_lt (lt_of_not_ge hTail)))

end
end R532.OS29
