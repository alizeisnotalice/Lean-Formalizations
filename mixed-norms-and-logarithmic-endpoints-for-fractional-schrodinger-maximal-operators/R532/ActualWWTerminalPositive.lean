module
public import R532.ActualRWNiceUniformAllC
public import R532.ActualWWAnisotropicQuantity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- True absolute KT carries to the exact dyadic blocks in the
positive-s theorem, including after swapping actual dual axes. -/
theorem ww_actual_KT_swap_block {n:ℕ}{t K:ℝ}(P:Finset GridPoint)
    (hKT:wwPointKT (delta n) t K P):
    ∀j  ≤  n,∀q:GridPoint,(((P.image rwMultiSwap)∩R532.wwGridBlock (2^(n-j)) q).card:ℝ)  ≤ 
      K*((((2:ℕ)^(n-j):ℕ):ℝ)^t):=by
  intro j hj q
  let W:ℕ:=2^(n-j)
  let Q:=rwMultiSwap ( (W:ℤ)*q.1,(W:ℤ)*q.2 )
  let V:=P.filter (fun p=>gridDist (delta n) Q p ≤ delta n*W)
  have hSub:(P.image rwMultiSwap)∩R532.wwGridBlock W q⊆V.image rwMultiSwap:=by
    intro z hz
    obtain ⟨hzP,hzB⟩:=Finset.mem_inter.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hzP
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩:=Finset.mem_product.mp hzB |>.imp Finset.mem_Ico.mp Finset.mem_Ico.mp
    have hxR:((W:ℤ)*q.1:ℝ) ≤ p.2 ∧ (p.2:ℝ) ≤ (W:ℤ)*(q.1+1):=by exact_mod_cast And.intro hx hx'.le
    have hyR:((W:ℤ)*q.2:ℝ) ≤ p.1 ∧ (p.1:ℝ) ≤ (W:ℤ)*(q.2+1):=by exact_mod_cast And.intro hy hy'.le
    apply Finset.mem_image.mpr
    refine ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,rfl⟩
    unfold gridDist gridX gridY
    dsimp[Q,rwMultiSwap]
    push_cast at *
    apply max_le
    · exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left hyR.2 (delta_pos n).le],
      by nlinarith only [mul_le_mul_of_nonneg_left hyR.1 (delta_pos n).le, mul_nonneg (delta_pos n).le (Nat.cast_nonneg (α:=ℝ) W)]⟩
    · exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left hxR.2 (delta_pos n).le],
      by nlinarith only [mul_le_mul_of_nonneg_left hxR.1 (delta_pos n).le,mul_nonneg (delta_pos n).le (Nat.cast_nonneg (α:=ℝ) W)]⟩
  have hW:1 ≤ (W:ℝ):=by dsimp[W];exact_mod_cast Nat.one_le_pow (n-j) 2 (by norm_num)
  have hRad:delta n ≤ delta n*W:=by nlinarith [(delta_pos n).le,mul_nonneg (delta_pos n).le (sub_nonneg.mpr hW)]
  have H:=hKT Q (delta n*W) hRad
  have he:delta n*W/delta n=(W:ℝ):=by field_simp [(delta_pos n).ne']
  rw[he] at H
  exact ((by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le : (((P.image rwMultiSwap)∩R532.wwGridBlock W q).card:ℝ) ≤ V.card)).trans H

theorem ww_actual_terminal_quantity {d s t ζ M Γ P:ℝ}(hd:0 < d)(hd1:d ≤ 1)
    (hΓ:1 ≤ Γ)(hM:0 ≤ M)(hP:0 ≤ P)(hζ:0 ≤ ζ)
    (hMup:M ≤ d^(-s-ζ))(hGamma:M*d^(min t (2-t)) ≤ Γ):
    wwIncidenceQuantity d t Γ M P ≤ d^(t-rwFurstenbergExponent s t-ζ/2)*M*P:=by
  let u:=rwFurstenbergExponent s t
  have hΓp:0 < Γ:=zero_lt_one.trans_le hΓ
  have hS:wwIncidenceQuantity d t Γ M P=M*Real.sqrt (M*d^t/Γ)*P:=by
    unfold wwIncidenceQuantity
    rw[show M^3*d^t/Γ=M^2*(M*d^t/Γ) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM]
  have hA:Real.sqrt (M*d^t/Γ) ≤ d^((t-s-ζ)/2):=by
    have H₁:M*d^t/Γ ≤ d^(-s-ζ)*d^t:=((div_le_self (by positivity) hΓ)).trans (mul_le_mul_of_nonneg_right hMup (Real.rpow_nonneg hd.le _))
    have H₂:=Real.sqrt_le_sqrt H₁
    rw[←Real.rpow_add hd] at H₂
    conv_rhs at H₂ => rw[Real.sqrt_eq_rpow,←Real.rpow_mul hd.le]
    convert H₂ using 1 <;> ring
  have hB:Real.sqrt (M*d^t/Γ) ≤ d^((t-min t (2-t))/2):=by
    have hdp:0 < d^(min t (2-t)):=Real.rpow_pos_of_pos hd _
    have HH:M/Γ ≤ 1/d^(min t (2-t)):=by
      apply (div_le_div_iff₀ hΓp hdp).mpr
      simpa only [one_mul] using hGamma
    have H₁:M*d^t/Γ ≤ d^(t-min t (2-t)):=by
      rw[Real.rpow_sub hd]
      convert mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hd.le t) using 1 <;> ring
    have H₂:=Real.sqrt_le_sqrt H₁
    conv_rhs at H₂ => rw[Real.sqrt_eq_rpow,←Real.rpow_mul hd.le]
    convert H₂ using 1 <;> ring
  have hExp:t-u-ζ/2 ≤ max ((t-s-ζ)/2) ((t-min t (2-t))/2):=by
    dsimp[u,rwFurstenbergExponent]
    rcases le_total t (2-t) with h|h
    · rw[min_eq_left h];rcases le_total t (min ((s+t)/2) 1) with h1|h1
      · rw[min_eq_left h1];apply le_max_of_le_right;linarith
      · rw[min_eq_right h1];rcases le_total ((s+t)/2) 1 with h2|h2
        · rw[min_eq_left h2];apply le_max_of_le_left;linarith
        · rw[min_eq_right h2];apply le_max_of_le_right;linarith
    · rw[min_eq_right h];rcases le_total t (min ((s+t)/2) 1) with h1|h1
      · rw[min_eq_left h1];apply le_max_of_le_right;linarith
      · rw[min_eq_right h1];rcases le_total ((s+t)/2) 1 with h2|h2
        · rw[min_eq_left h2];apply le_max_of_le_left;linarith
        · rw[min_eq_right h2];apply le_max_of_le_right;linarith
  have hR:Real.sqrt (M*d^t/Γ) ≤ d^(t-u-ζ/2):=by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_ge hd hd1 hExp)
    rcases le_total ((t-s-ζ)/2) ((t-min t (2-t))/2) with H|H
    · rw[max_eq_right H];exact hB
    · rw[max_eq_left H];exact hA
  rw[hS]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hM) hP).trans_eq (by ring)

/-- Actual terminal positive-s WW branch for the same NiceConfig.
All geometric correction and KT transfer are genuine. -/
theorem ww_actual_terminal_positive {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀J:ℕ,1 ≤ J → ∃c:ℝ,0 < c∧∃N,∀n≥N,∀s t A C K Γ:ℝ,
      s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 0 ≤ C → C+2 ≤ J → 1 ≤ A → A ≤ (delta n)^(-a) → 
      1 ≤ K → K ≤ (delta n)^(-a) → 1 ≤ Γ → ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
      wwPointKT (delta n) t K D.P → (M:ℝ) ≤ (delta n)^(-s-ε) → (M:ℝ)*(delta n)^(min t (2-t)) ≤ Γ → 
      c*(delta n)^(2*ε)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ (D.U.card:ℝ):=by
  obtain ⟨a,c,ha,hc,N,H⟩:=actual_WW_positive_KT hs₀ hs₁ (show 0 < ε/2 by positivity)
  let b:=a/2
  have hb:0 < b:=by dsimp[b];positivity
  refine ⟨b,hb,?_⟩
  intro J hJ
  let L:ℝ:=rwMultiCorrectionLoss J
  have hL:0 < L:=by dsimp[L,rwMultiCorrectionLoss];positivity
  obtain ⟨N',HN'⟩:=dyadic_poly_eventual hb (2*L) (by positivity) 0
  refine ⟨c/L^2,by positivity,max N N',?_⟩
  intro n hn s t A C K Γ hs hs1 ht ht2 hC hCJ hA hAb hK hKb hΓ M hM D hKT hMup hGamma
  have hδ:=delta_pos n
  have hδ1:=delta_le_one n
  obtain ⟨m,hm,R,hMloss,hCount,hInc,hSlope,hDeg,hRow⟩:=rwMultiCorrected_configuration (hs₀.le.trans hs) hs1 (zero_le_one.trans hA) hCJ hM D
  let P:=D.P.image rwMultiSwap
  have hPc:P.card=D.P.card:=Finset.card_image_of_injective D.P rwMultiSwap_inj
  have hBox:P⊆R532.wwGridBlock (2^n) 0:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have HB:=rwMulti_swap_box (D.P_box q hq)
    simp only [R532.wwGridBlock,Finset.mem_product,Finset.mem_Ico,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add,mul_one]
    simpa [inBox,gridBase,and_assoc] using HB
  have hK':K ≤ (delta n)^(-a):=hKb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp[b];linarith))
  have hL1:1≤2*A*L:=by
    have hL0:1≤L:=by dsimp[L,rwMultiCorrectionLoss];exact_mod_cast (by omega:1≤2*(2*J+1))
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hL0)]
  have hBnd:2*L ≤ (delta n)^(-b):=by simpa only [pow_zero,mul_one] using HN' n ((le_max_right _ _).trans hn)
  have hA':2*A*L ≤ (delta n)^(-a):=by
    calc
      _=(2*L)*A:=by ring
      _ ≤ (delta n)^(-b)*(delta n)^(-b):=mul_le_mul hBnd hAb (zero_le_one.trans hA) (Real.rpow_nonneg hδ.le _)
      _=_:=by rw[←Real.rpow_add hδ];congr 1;dsimp[b];ring
  have HH:=H n ((le_max_left _ _).trans hn) s t K (2*A*L) hs hs1 ht ht2 hK hK' hL1 hA'
    P (D.P_pos.image _) hBox (ww_actual_KT_swap_block D.P hKT) R m hm hInc hSlope hDeg hRow
  have hMlossR:(M:ℝ) ≤ L*(m:ℝ):=by dsimp[L];exact_mod_cast hMloss
  rw[hPc] at HH
  have hMain:c/L^2*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(M:ℝ)*D.P.card ≤ (D.U.card:ℝ):=by
    have H' := HH.trans hCount
    apply (mul_le_mul_iff_of_pos_right hL).mp
    calc
      _=(c/L)*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(M:ℝ)*D.P.card:=by field_simp [hL.ne'] <;> ring
      _ ≤ (c/L)*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(L*m)*D.P.card:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMlossR (mul_nonneg (div_nonneg hc.le hL.le) (Real.rpow_nonneg hδ.le _))) (Nat.cast_nonneg _)
      _ ≤ _:=by
        have H'' : c*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(m:ℝ)*D.P.card ≤ L*(D.U.card:ℝ):=H'
        calc
          _=c*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(m:ℝ)*D.P.card:=by field_simp [hL.ne'] <;> ring
          _ ≤ _:=H''.trans_eq (by ring)
  have hQ:=ww_actual_terminal_quantity hδ hδ1 hΓ (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) D.P.card) hε.le hMup hGamma
  calc
    _ ≤ c/L^2*(delta n)^(2*ε)*((delta n)^(t-rwFurstenbergExponent s t-ε/2)*(M:ℝ)*D.P.card):=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg (div_nonneg hc.le (sq_nonneg L)) (Real.rpow_nonneg hδ.le _))
    _ ≤ _:=by
      have hExp:(delta n)^(2*ε)*(delta n)^(t-rwFurstenbergExponent s t-ε/2) ≤ (delta n)^(t-rwFurstenbergExponent s t+ε/2):=by
        rw[←Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (div_nonneg hc.le (sq_nonneg L))) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) D.P.card))
      calc
        _ = (c/L^2*((delta n)^(2*ε)*(delta n)^(t-rwFurstenbergExponent s t-ε/2)))*((M:ℝ)*D.P.card):=by ring
        _ ≤ c/L^2*(delta n)^(t-rwFurstenbergExponent s t+ε/2)*(M:ℝ)*D.P.card:=hh.trans_eq (by ring)
        _ ≤ _:=hMain


end
end R532.OS29
