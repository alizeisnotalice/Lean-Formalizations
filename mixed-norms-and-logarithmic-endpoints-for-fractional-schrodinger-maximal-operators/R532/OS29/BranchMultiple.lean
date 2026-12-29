module
public import R532.OS29.BranchProductGain
public import R532.OS29.RegularUniformAllC

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

def branchFixedLoss (l:ℕ):ℕ:=1+7*l+10*(l+1)^2+4

theorem delta_loss_mono {n:ℕ}{a b:ℝ}(h:a ≤ b):
    (delta n)^(-a) ≤ (delta n)^(-b):=
  Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith)

theorem delta_loss_strict {n:ℕ}{a b:ℝ}(hn:0 < n)(h:a < b):
    (delta n)^(-a) < (delta n)^(-b):=by
  rw [delta_rpow,delta_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact mul_lt_mul_of_pos_right (by simpa using h) (by exact_mod_cast hn))

theorem delta_loss_mul (n:ℕ)(a b:ℝ):
    (delta n)^(-a)*(delta n)^(-b)=(delta n)^(-(a+b)):=by
  rw [←Real.rpow_add (delta_pos n)]; congr 1; ring

def NiceConfig.restrictUsed {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M):NiceConfig n s A C M:=
  {P:=D.P,U:=D.used,rows:=D.rows,P_pos:=D.P_pos,P_box:=D.P_box,
    row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩,
    row_card:=D.row_card,row_nc:=D.row_nc,row_inc:=D.row_inc}

theorem nice_used_card {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M):
    D.used.card ≤ (2^n:ℕ)^2*M:=by
  calc
    _ ≤ ∑p∈D.P,(D.rows p).card:=Finset.card_biUnion_le
    _ = D.P.card*M:=by rw [Finset.sum_congr rfl (fun p hp=>D.row_card p hp)]; simp
    _ ≤ _:=Nat.mul_le_mul_right M (gridBox_card n D.P D.P_box)

theorem branch_actual_multiple_fixed {s t α ε τ ζ ρ ell g C:ℝ}{v m l Nreg:ℕ}
    (hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2)
    (hα:0 < α)(hα1:α ≤ 1)(hε:0 < ε)(hεs:ε ≤ s)(hεg:ε ≤ α*(t-s)/512)
    (hεα:ε ≤ α/8)(hτ:0 < τ)(hτ1:τ ≤ 1)(hζ:0 < ζ)
    (hρ:0 < ρ)(hell:0 < ell)(hellρ:ell ≤ ρ)(hell1:ell ≤ 1)
    (hρζ:2*ρ ≤ ζ)(hρt:2*ρ ≤ (t-s)/2)
    (hellE:ell*branchFixedLoss l ≤ α*τ/16)
    (hg:0 < g)(hg':g ≤ α*(t-s)/128)
    (hellg:ell*((branchFixedLoss l+7)*l:ℕ) ≤ g/4)
    (hv:0 < v)(hm:0 < m)(hC:1 ≤ C)
    (hL:2/τ+1 ≤ (l:ℝ))
    (hUniform:∀f:ℝ→ℝ,LipschitzWith 2 f→f 0=0→
      (∀x∈Icc (0:ℝ) 1,s*x-ζ ≤ f x)→∃D:BranchDecomposition f s (ε/4),∀i,τ ≤ D.b i-D.a i)
    (hReg:∀n ≥ Nreg,∀u∈Icc ((3*s+t)/4) 2,∀M:ℕ,0 < M→
      ∀D:NiceConfig (n+n) s ((delta n)^(-α)) (C+4*l) M,
      pointNC (delta (n+n)) u ((delta n)^(-α)) D.P→
      ((D.P.image (coarseLabel n)).card:ℝ) ≤ (delta n)^(-α)*(delta n)^(-u)→
      (delta n)^(-α)*(delta (n+n))^(-s) < (D.U.card:ℝ)/M)
    (hWeight:(2*(2*(2*v)+1):ℕ) ≤ (delta (2*v))^(-ρ))
    (hRound1:4/(m:ℝ) ≤ τ)(hRound2:32/(m:ℝ) ≤ ε*τ)
    (hRound3:2/((m:ℝ)*τ) ≤ 3*ε/4)(hRound4:2/((m:ℝ)*τ) ≤ (t-s)/32)
    (hRegMin:(Nreg:ℝ) ≤ v*(τ/2*m))
    (hPoly:max (25*((2:ℝ)^(2*v))^2) (max (8*(C+4*l)) (max (3*(2*C+1)) (12*(2*v*m:ℕ)+1))) ≤
      (delta (2*v*m))^(-ell))
    {M:ℕ}(hM:0 < M)(D:NiceConfig (2*v*m) s ((delta (2*v*m))^(-ell)) C M)
    (hNC:pointNC (delta (2*v*m)) t ((delta (2*v*m))^(-ell)) D.P):
    (delta (2*v*m))^(-s-g/2) < (D.U.card:ℝ)/M:=by
  let w:=2*v
  let n:=w*m
  let K:=(delta n)^(-ell)
  let E:=branchFixedLoss l
  let tmid:=(3*s+t)/4
  have hn:0 < n:=Nat.mul_pos (by dsimp [w]; omega) hm
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have hKp:0 < K:=Real.rpow_pos_of_pos (delta_pos n) _
  have hK4:4 ≤ K:=by
    have h2:8*(C+4*l) ≤ K:=(le_max_left _ _).trans ((le_max_right _ _).trans hPoly)
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hK1:1 ≤ K:=by linarith
  have hKC:8*(C+4*l) ≤ K:=(le_max_left _ _).trans ((le_max_right _ _).trans hPoly)
  have hGeom:25*((2:ℝ)^w)^2 ≤ K:=(le_max_left _ _).trans hPoly
  have hRow:3*(2*C+1) ≤ K:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hPoly))
  have hJ: (2*(6*n)+1:ℝ) ≤ K:=by
    have h:= (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hPoly))
    change 12*(n:ℝ)+1 ≤ K at h
    push_cast
    linarith
  have hKn:(n:ℝ)+1 ≤ K:=by push_cast at hJ; linarith
  obtain ⟨P,hP,hP0,hMass,hU⟩:=actual_branch_uniform_tree w m D.P D.P_pos
  have hMassR:(D.P.card:ℝ) ≤ (delta n)^(-ρ)*P.card:=by
    have h:(D.P.card:ℝ) ≤ ((2*(2*w+1):ℕ):ℝ)^m*P.card:=by exact_mod_cast hMass
    apply h.trans
    have hh:=pow_le_pow_left₀ (show 0 ≤ ((2*(2*w+1):ℕ):ℝ) by positivity) hWeight m
    have he:((delta (2*v))^(-ρ))^m=(delta n)^(-ρ):=by
      rw [delta_rpow_nat_pow,delta_rpow,delta_rpow]
      congr 1
      dsimp [n,w];push_cast;ring
    rw [he] at hh
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hPNC:pointNC (delta n) t ((delta n)^(-(ell+ρ))) P:=by
    have h:=pointNC_subset hP hKp.le (fun r hr=>(delta_pos n).le.trans hr) hMassR hNC
    rw [delta_loss_mul] at h
    exact h
  have hBox:∀p∈P,inBox n p:=fun p hp=>D.P_box p (hP hp)
  let f:=branchNormalizedProfile w m hm P
  have hProf:=branch_profile_actual (w:=w) (m:=m) (by dsimp [w];omega) hm hP0 hBox hU
    (Real.rpow_pos_of_pos (delta_pos n) (-(ell+ρ))) (le_refl _) hPNC
  change LipschitzWith 2 f ∧ f 0=0 ∧ (∀x∈Icc (0:ℝ) 1,t*x-(ell+ρ) ≤ f x) at hProf
  obtain ⟨hLip,hF0,hF⟩:=hProf
  have hLow:∀x∈Icc (0:ℝ) 1,s*x-ζ ≤ f x:=by
    intro x hx
    have hh:=hF x hx
    have h:=mul_le_mul_of_nonneg_right hst.le hx.1
    linarith
  obtain ⟨B,hB⟩:=hUniform f hLip hF0 hLow
  have hBsize:=B.size_le hτ hB
  have hEnd:(s+t)/2 ≤ f 1-f 0:=by
    have hh:=hF 1 (by simp)
    linarith
  have hεsmall:ε/4 ≤ ((s+t)/2-s)/24:=by
    have hh:=mul_le_mul_of_nonneg_right hα1 (sub_nonneg.mpr hst.le)
    linarith
  have hGood:=branch_good_length hs.le (show s < (s+t)/2 by linarith) (show (s+t)/2 ≤ 2 by linarith)
      (show 0 ≤ ε/4 by positivity) hεsmall hLip hEnd B
  have htmid:(s+(s+t)/2)/2=tmid:=by dsimp [tmid];ring
  rw [htmid] at hGood
  obtain ⟨R,hSize,hLength,hTotal,hGoodR⟩:=actual_round_branch hLip hs.le (by linarith) hε hτ hτ1 hm hRound1 hRound2 B hB
  have hTotalR:(1-ε)*m ≤ ∑i,((R.b i:ℝ)-R.a i):=by
    rw [←Finset.sum_div] at hTotal
    apply (le_div_iff₀ hm').mp
    linarith
  have hGoodR':((t-s)/32)*m ≤ ∑i∈Finset.univ.filter (fun i=>branchHigh R tmid i),((R.b i:ℝ)-R.a i):=by
    have hh:=hGoodR tmid
    rw [←Finset.sum_div] at hh
    apply (le_div_iff₀ hm').mp
    unfold branchHigh
    calc
      (t-s)/32 ≤ ((s+t)/2-s)/8-2/((m:ℝ)*τ):=by linarith only [hRound4]
      _ ≤ (∑i∈Finset.univ.filter (fun i=>B.good i=true∧tmid ≤ B.u i),(B.b i-B.a i))-2/((m:ℝ)*τ):=sub_le_sub_right hGood _
      _ ≤ _:=hh
      _ = _:=by
        congr 1
        apply Finset.sum_congr
        · ext i; simp
        · intros; rfl
  obtain ⟨S⟩:=branch_schedule_of_rounded R
  have hLL:2*(1/τ)+1 ≤ (l:ℝ):=by rw [show 2*(1/τ)=2/τ by ring];exact hL
  have hBnonneg:0 ≤ (B.size:ℝ):=by positivity
  have hSize':R.size ≤ l:=by
    rw [hSize]
    exact_mod_cast (show (B.size:ℝ) ≤ l by linarith)
  have hLen:S.L.length ≤ l:=by
    apply S.length.trans
    simp only [Finset.card_univ,Fintype.card_fin]
    rw [hSize]
    exact_mod_cast (show (2*B.size+1:ℝ) ≤ l by linarith)
  let L:=S.L.map (w*·)
  have hLEq:rwMultiTotal L=n:=branch_schedule_total R S w
  let D₀:NiceConfig (rwMultiTotal L) s K C M:=((rwMultiRestrictNice D.restrictUsed P hP hP0).castDepth hLEq.symm)
  have hD₀:D₀.P=P:=by dsimp only [D₀];rw [NiceConfig.castDepth_P];rfl
  have hD₀U:D₀.U=D.used:=by dsimp only [D₀];rw [NiceConfig.castDepth_U];rfl
  have hPcard:D₀.P.card ≤ 2^(6*n):=by
    rw [hD₀]
    exact (gridBox_card n P hBox).trans (by rw [←pow_mul];exact pow_le_pow_right₀ (by decide) (by omega))
  have hMbound:(M:ℝ) ≤ (2:ℝ)^(2*n):=by
    have h:=nice_row_absolute (show 0 ≤ C by linarith) D
    have hK2:K ≤ (2:ℝ)^n:=delta_inv_pow_le_base n hell1
    calc
      _ ≤ 3*(2*C+1)/delta n:=h
      _ ≤ (2:ℝ)^n/delta n:=div_le_div_of_nonneg_right (hRow.trans hK2) (delta_pos n).le
      _ = _:=by rw [div_eq_mul_inv,←Real.rpow_neg_one,delta_inv_base,←pow_add]; congr 1; omega
  have hUcard:D₀.U.card ≤ 2^(6*n):=by
    rw [hD₀U]
    have hMnat:M ≤ 2^(2*n):=by exact_mod_cast hMbound
    apply (nice_used_card D).trans
    calc
      _ ≤ (2^n:ℕ)^2*2^(2*n):=Nat.mul_le_mul_left _ hMnat
      _ = 2^(4*n):=by rw [←pow_mul,←pow_add];congr 1;omega
      _ ≤ _:=pow_le_pow_right₀ (by decide) (by omega)
  have hBox₀:∀p∈P,inBox (rwMultiTotal L) p:=by rw [hLEq];exact hBox
  obtain ⟨W⟩:=rw_actual_prop67_uniform L (6*n) hs.le hs1.le hK4 (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hJ) hK1
    (show 0 ≤ C by linarith) (show 1 ≤ (1:ℝ) by norm_num) hM D₀ hPcard hUcard P
    (by rw [hD₀]) hBox₀ (by rw [hD₀];simp) (branch_schedule_uniform R S w P hU)
  have hReg':∀i,branchHigh R tmid i→∀M':ℕ,0 < M'→
      ∀H:NiceConfig (v*(R.b i-R.a i)+v*(R.b i-R.a i)) s ((delta (v*(R.b i-R.a i)))^(-α)) (C+4*l) M',
      pointNC (delta (v*(R.b i-R.a i)+v*(R.b i-R.a i))) (R.u i) ((delta (v*(R.b i-R.a i)))^(-α)) H.P→
      ((H.P.image (coarseLabel (v*(R.b i-R.a i)))).card:ℝ) ≤ (delta (v*(R.b i-R.a i)))^(-α)*(delta (v*(R.b i-R.a i)))^(-R.u i)→
      (delta (v*(R.b i-R.a i)))^(-α)*(delta (v*(R.b i-R.a i)+v*(R.b i-R.a i)))^(-s) < (H.U.card:ℝ)/M':=by
    intro i hi
    have hLi:= (le_div_iff₀ hm').mp (hLength i)
    have hBi: (Nreg:ℝ) ≤ (v*(R.b i-R.a i):ℕ):=by
      push_cast [Nat.cast_sub (R.bounds i).1.le]
      exact hRegMin.trans (mul_le_mul_of_nonneg_left hLi (by positivity))
    exact hReg _ (by exact_mod_cast hBi) _ ⟨hi.2,(R.slopes i).2⟩
  have hLoss:∀i,branchHigh R tmid i→K^E*(delta (w*(R.b i-R.a i)))^(-ε) ≤ (delta (v*(R.b i-R.a i)))^(-α):=by
    intro i hi
    have hLi:= (le_div_iff₀ hm').mp (hLength i)
    have hΔ:0 ≤ (R.b i:ℝ)-R.a i:=sub_nonneg.mpr (by exact_mod_cast (R.bounds i).1.le)
    have hE:ell*E ≤ α*τ/16:=hellE
    have h1:=mul_le_mul_of_nonneg_right hE hm'.le
    have h2:=mul_le_mul_of_nonneg_left hLi (show 0 ≤ α/8 by positivity)
    have h3:=mul_le_mul_of_nonneg_right hεα hΔ
    dsimp [K]
    rw [delta_rpow_nat_pow,delta_rpow,delta_rpow,delta_rpow,←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast [Nat.cast_sub (R.bounds i).1.le]
    dsimp [n,w]
    push_cast
    have hh:ell*(E:ℝ)*m+ε*((R.b i:ℝ)-R.a i) ≤ α*((R.b i:ℝ)-R.a i)/2:=by nlinarith only [h1,h2,h3,hΔ,hα]
    -- use exact 2ε in exponent
    have hh':ell*(E:ℝ)*m+ε*((R.b i:ℝ)-R.a i) ≤ α*((R.b i:ℝ)-R.a i)/2:=hh
    nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (2:ℝ)*v by positivity)]
  have hBlock:=actual_branch_all_block_ratios hs hs1 (show s < tmid by dsimp [tmid];linarith)
    (show tmid ≤ 2 by dsimp [tmid];linarith) hε.le hv hm hK4 hC le_rfl hKC hKn hGeom hM hP0 hU R S hLen D₀ hD₀ W hα hReg' hLoss
  have hProd:∏j∈Finset.range S.L.length,W.ratio j ≤ K^(7*l)*((D.U.card:ℝ)/M):=by
    have hU:((D₀.U.card:ℝ)/M) ≤ D.U.card/M:=by
      rw [hD₀U]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card D.used_subset) (by positivity)
    calc
      _ ≤ K^(7*S.L.length)*((D₀.U.card:ℝ)/M):=by simpa [L] using W.product
      _ ≤ _:=mul_le_mul (pow_growth hK1 (Nat.mul_le_mul_left 7 hLen)) hU (by positivity) (by positivity)
  have hBlock':∀i,(delta (w*(R.b i-R.a i)))^(-branchBlockExponent R tmid α i)/K^E ≤ W.ratio (S.index i):=by
    intro i
    have he:-branchBlockExponent R tmid α i=-s+ε-(if branchHigh R tmid i then α/2 else 0):=by unfold branchBlockExponent;ring
    rw [he]
    exact hBlock i
  have hGain:=branch_product_gain hK1 (show 0 ≤ (D.U.card:ℝ)/M by positivity) hεs hα.le R S hLen hSize' W.ratio
    (fun j hj=>W.ratio_one j (by simpa [L] using hj)) hProd hBlock' hTotalR hGoodR'
  have hExponent:s+g ≤ (s-ε)*(1-ε)+(α/2)*((t-s)/32):=by
    have h1:=mul_le_mul_of_nonneg_right hs1.le hε.le
    nlinarith only [h1,hεg,hg',sq_nonneg ε,hε.le,mul_pos hα (sub_pos.mpr hst)]
  have hh: (delta n)^(-(s+g)) ≤ K^((E+7)*l)*((D.U.card:ℝ)/M):=
    (delta_loss_mono hExponent).trans hGain
  have hKK:K^((E+7)*l) ≤ (delta n)^(-g/4):=by
    dsimp [K]
    rw [delta_rpow_nat_pow]
    apply Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _)
    change -g/4 ≤ -ell*((branchFixedLoss l+7)*l:ℕ)
    linarith only [hellg]
  have hQQ:(delta n)^(-(s+3*g/4)) ≤ (D.U.card:ℝ)/M:=by
    have hKpos:0 < (delta n)^(-g/4):=Real.rpow_pos_of_pos (delta_pos _) _
    apply (mul_le_mul_iff_left₀ hKpos).mp
    calc
      _ = (delta n)^(-(s+g)):=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
      _ ≤ (delta n)^(-g/4)*((D.U.card:ℝ)/M):=hh.trans (mul_le_mul_of_nonneg_right hKK (by positivity))
      _ = _:=by ring
  rw [show -s-g/2=-(s+g/2) by ring]
  exact (delta_loss_strict hn (show s+g/2 < s+3*g/4 by linarith)).trans_le hQQ

end
end R532.OS29
