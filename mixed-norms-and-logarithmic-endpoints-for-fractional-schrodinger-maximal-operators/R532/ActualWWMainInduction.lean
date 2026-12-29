module
public import R532.ActualWWPaddedStep

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 18000000

theorem ww_actual_pad_index (n w:ℕ)(hw:0 < w):
    ∃N a:ℕ,n+a=w*N  ∧  a < w:=by
  let q:=n/w
  let r:=n%w
  have hE:r+w*q=n:=Nat.mod_add_div _ _
  have hr:r < w:=Nat.mod_lt _ hw
  by_cases h:r=0
  · exact ⟨q,0,by omega,hw⟩
  · refine ⟨q+1,w-r,?_,by omega⟩
    rw[Nat.mul_add,mul_one]
    omega

/-- Unconditional actual WW grid incidence estimate for every t in
(0,2), every positive fixed two-ends exponent and every positive
loss. All recursive invocations are strictly smaller original grid
indices, even after padding. -/
theorem actual_WW_grid_internal {t e β:ℝ}(ht:0 < t)(ht2:t < 2)(he:0 < e)(he1:e ≤ 1)
    (hβ:0 < β)(hβ1:β ≤ 1):
    ∃ηg L c:ℝ,0 < ηg ∧ ηg ≤ 1 ∧ 3 ≤ L ∧ 0 < c ∧ ∀n:ℕ,WWGridInternalAt n t ηg β e L c:=by
  let s₀:=e/100
  let ε:=e/10
  have hs₀:0 < s₀:=by dsimp[s₀];positivity
  have hs₁:s₀ ≤ 1:=by dsimp[s₀];linarith
  have hε:0 < ε:=by dsimp[ε];positivity
  obtain ⟨aT,haT,HT⟩:=ww_actual_terminal_positive hs₀ hs₁ hε
  let ηg:=min (aT/100) (e/100)
  have hηg:0 < ηg:=lt_min (by positivity) (by positivity)
  have hηg1:ηg ≤ 1:=(min_le_right _ _).trans (by linarith)
  let γ:=min (ηg*β/4) (min (aT/100) (e/100))
  have hγ:0 < γ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγβ:γ ≤ ηg*β/4:=min_le_left _ _
  have hγa:γ ≤ aT/100:=(min_le_right _ _).trans (min_le_left _ _)
  have hγe:γ ≤ e/100:=(min_le_right _ _).trans (min_le_right _ _)
  let L:=max 3 (1+1/γ)
  have hL:3 ≤ L:=le_max_left _ _
  have hLg:1 ≤ γ*(L-1):=by
    have H:1+1/γ ≤ L:=le_max_right _ _
    have H':(1/γ)*γ ≤ (L-1)*γ:=mul_le_mul_of_nonneg_right (by linarith) hγ.le
    rw[one_div, inv_mul_cancel₀ hγ.ne'] at H'
    exact H'.trans_eq (by ring)
  let ν:=e/20
  have hν:0 < ν:=by dsimp[ν];positivity
  have hν1:ν/4 ≤ 1:=by dsimp[ν];linarith
  obtain ⟨η,hη,hηcap,hη1,Hprep⟩:=ww_actual_broad_preparation_at hs₀ hs₁ hν (show 0 < (e/100)^2 by positivity)
  let η₁:=min (η/100) (aT/100)
  have hη₁:0 < η₁:=lt_min (by positivity) (by positivity)
  have hη₁η:η₁ ≤ η/100:=min_le_left _ _
  have hη₁a:η₁ ≤ aT/100:=min_le_right _ _
  have hη₁1:η₁ ≤ 1/4:=hη₁η.trans (by linarith)
  let ζ:=min (η₁*e/(100*(30*L+100))) (min (aT/100) (e/100))
  have hLpos:0<L:=by linarith
  have hζ:0 < ζ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hζa:ζ ≤ aT/100:=(min_le_right _ _).trans (min_le_left _ _)
  have hζe:ζ ≤ e/100:=(min_le_right _ _).trans (min_le_right _ _)
  have hζ1:ζ ≤ 1:=hζe.trans (by linarith)
  have hζcap:ζ*(30*L+100) ≤ η₁*e/100:=by
    have H:ζ ≤ η₁*e/(100*(30*L+100)):=min_le_left _ _
    apply (le_div_iff₀ (show 0 < 30*L+100 by positivity)).mp
    simpa only [div_div] using H
  let τ:=η₁^(⌈1/η₁⌉₊+1)
  have hτ:0 < τ:=by dsimp[τ];positivity
  let ξ:=τ*ζ/16
  have hξ:0 < ξ:=by dsimp[ξ];positivity
  have hξ':ξ ≤ τ*ζ/8:=by dsimp[ξ];nlinarith [mul_nonneg hτ.le hζ.le]
  have hLossSparse:4*ζ+γ+ηg+(ζ+s₀)/2 ≤ e:=by
    have H:ηg ≤ e/100:=min_le_right _ _
    dsimp[s₀];linarith
  have hLossPos:3*ζ+2*ε ≤ e:=by dsimp[ε];linarith
  have hLossSlope:ζ+η₁+ηg ≤ aT:=by
    have H:ηg ≤ aT/100:=min_le_left _ _
    linarith
  have hLossKT:ζ+γ ≤ aT:=by linarith
  obtain ⟨wU,HU⟩:=ww_actual_grid_shade_uniform hξ
  obtain ⟨wP,HP⟩:=Hprep ξ hξ
  obtain ⟨wM,HM⟩:=ww_actual_master_losses hτ hζ hξ.le hξ'
  let w:=max 3 (max wU (max wP wM))
  have hw:3 ≤ w:=le_max_left _ _
  have hwU:wU ≤ w:= (le_max_left _ _).trans (le_max_right _ _)
  have hwP:wP ≤ w:= (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hwM:wM ≤ w:= (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Cmax:=8*(2:ℝ)^w
  have hCmax:0 ≤ Cmax:=by dsimp[Cmax];positivity
  obtain ⟨C₀,hC₀⟩:=exists_nat_gt ((Cmax+2)*(2:ℝ)^w+2)
  obtain ⟨JN,hJN⟩:=exists_nat_gt (2*Cmax+3)
  obtain ⟨JT,hJT⟩:=exists_nat_gt (Cmax+2)
  have hC₀1:1 ≤ C₀:=by exact_mod_cast (show (1:ℝ) ≤ C₀ by nlinarith [(one_le_pow₀ (by norm_num:1≤(2:ℝ)) : 1≤(2:ℝ)^w),mul_nonneg hCmax (show (0:ℝ)≤2^w by positivity)])
  have hJT1:1 ≤ JT:=by exact_mod_cast (show (1:ℝ) ≤ JT by linarith)
  obtain ⟨cLocal,hcLocal,Nmin,hPrep⟩:=HP w hwP C₀ hC₀1
  obtain ⟨cT,hcT,NT,hTerm⟩:=HT JT hJT1
  obtain ⟨b₀,hLogs⟩:=ww_actual_finite_logs hCmax
  obtain ⟨z,hz,hZ⟩:=ww_actual_fixedVals_bound w JN b₀ Cmax ξ η ν cLocal e L
  obtain ⟨NM,hMaster⟩:=HM w hwM z (zero_le_one.trans hz)
  let F:ℝ:=2*((w:ℝ)+2)/(η₁*τ*w)+4*((w:ℝ)+1)/(Real.sqrt η*τ*w)+(Nmin:ℝ)/τ+1
  have hFw:0 < (w:ℝ):=by exact_mod_cast (show 0 < w by omega)
  have hF0:0 < F:=by dsimp[F];positivity [Real.sqrt_pos.2 hη]
  obtain ⟨NF,hNF⟩:=exists_nat_gt F
  let Nbig:=max 1 (max NM (max NT NF))
  obtain ⟨Ng,hNg⟩:=dyadic_poly_eventual hγ 2 (by norm_num) 0
  let cap₀:=max (w*Nbig) Ng
  let c:=min (min 1 cT) (delta cap₀)
  have hc:0 < c:=lt_min (lt_min (by norm_num) hcT) (delta_pos _)
  have hc1:c ≤ 1:=(min_le_left _ _).trans (min_le_left _ _)
  have hcT':c ≤ cT:=(min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ηg,L,c,hηg,hηg1,hL,hc,?_⟩
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap IH =>
    apply ww_actual_internal_correction hc.le hL
    intro C K B Γ ρ hC hC8 hK hB hΓ hρ hρcap M hM D hKT hAbs hRel
    by_cases hCap0:cap ≤ cap₀
    · exact ww_actual_internal_easy (γ:=γ) hC hK hB hΓ ht.le ht2.le he.le (by linarith) hc.le hc1 hM D hKT hAbs
        (Or.inl ((min_le_right _ _).trans (ww_actual_delta_antitone hCap0)))
    by_cases hBig:(delta cap)^(-γ) ≤ C^4*K*B
    · exact ww_actual_internal_easy (γ:=γ) hC hK hB hΓ ht.le ht2.le he.le (by linarith) hc.le hc1 hM D hKT hAbs
        (Or.inr ⟨hγ,hLg,hBig⟩)
    have hPsmall:C^4*K*B ≤ (delta cap)^(-γ):=le_of_not_ge hBig
    have hKOrig:K ≤ (delta cap)^(-γ):= (by
      have H:1 ≤ C^4:=one_le_pow₀ hC
      nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ K by linarith),mul_le_mul_of_nonneg_left hB (show 0 ≤ C^4*K by positivity)] : K ≤ C^4*K*B).trans hPsmall
    have hBOrig:B ≤ (delta cap)^(-γ):= (by
      have H:1 ≤ C^4*K:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hK
      simpa only [one_mul] using mul_le_mul_of_nonneg_right H (show 0 ≤ B by positivity) : B ≤ C^4*K*B).trans hPsmall
    obtain ⟨N,pad,hIdx,hpad⟩:=ww_actual_pad_index cap w (by omega)
    have hcap:cap ≤ w*N:=by omega
    have hcap1:w*N < cap+w:=by omega
    have hNbig:Nbig ≤ N:=by
      by_contra! HH
      have H:w*N < w*Nbig:=Nat.mul_lt_mul_of_pos_left HH (by omega)
      dsimp[cap₀] at hCap0
      omega
    have hN:0 < N:=by dsimp[Nbig] at hNbig;omega
    have hNM:NM ≤ N:=(le_max_left _ _).trans ((le_max_right _ _).trans hNbig)
    have hNT:NT ≤ w*N:=by
      have H:NT ≤ N:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNbig))
      exact H.trans (by simpa using Nat.mul_le_mul_right N (show 1 ≤ w by omega))
    have hNFN:NF ≤ N:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNbig))
    have hF:F < (N:ℝ):=hNF.trans_le (by exact_mod_cast hNFN)
    obtain ⟨D',hP',hU',hKT',hAbs',hRel'⟩:=ww_actual_pad_config (a:=pad) hC (zero_le_one.trans hK) (zero_le_one.trans hΓ) ht.le ht2.le
      (le_min ht.le (by linarith)) D hKT hAbs hRel
    let C':=C*(2:ℝ)^pad
    let K':=4*K
    let E:NiceConfig (w*N) 0 1 C' M:=
      {P:=D'.P,U:=D'.U,rows:=D'.rows,P_pos:=D'.P_pos,P_box:=by rw[←hIdx];exact D'.P_box,
        row_sub:=D'.row_sub,row_card:=D'.row_card,row_inc:=by rw[←hIdx];exact D'.row_inc,row_nc:=by rw[←hIdx];exact D'.row_nc}
    have hC':1 ≤ C':=one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
    have hC'0:C' ≤ Cmax:=mul_le_mul hC8 (pow_le_pow_right₀ (by norm_num) hpad.le) (by positivity) (by norm_num)
    have hK':1 ≤ K':=by dsimp[K'];linarith
    have hK'' : K' ≤ 4*(delta cap)^(-γ):=mul_le_mul_of_nonneg_left hKOrig (by norm_num)
    have hEKT:wwPointKT (delta (w*N)) t K' E.P:=by simpa only [E,hIdx] using hKT'
    have hERow:∀p ∈ E.P,wwRowKT (delta (w*N)) (min t (2-t)) Γ (E.rows p):=by simpa only [E,hIdx] using hAbs'
    have hERel:∀p ∈ E.P,wwRowCoarse ρ (delta (w*N)) β B (E.rows p):=by simpa only [E,hIdx] using hRel'
    obtain ⟨H,hMass⟩:=HU w hwU N M hM 0 1 C' (zero_le_one.trans hC') E
    have hMass':(M:ℝ)*E.P.card ≤ (3*(2*C'+1)*(delta (w*N))^(-ξ))*(wwLeafProduct H.g N:ℝ)*H.P.card:=by convert hMass using 1 <;> ring
    have hβg:0 ≤ min t (2-t):=le_min ht.le (by linarith)
    have hβg1:min t (2-t) ≤ 1:=by by_cases h:t ≤ 1 <;> linarith [min_le_left t (2-t),min_le_right t (2-t)]
    obtain ⟨b,hb,hLen,hSlope,hS0,hS1,hLocal⟩:=ww_actual_grid_shade_scale (show 0 < w by omega) hN H hη₁ (by linarith :η₁≤1) hβg hβg1 (zero_le_one.trans hΓ) hERow
    have hLen':τ*(w:ℝ)*N ≤ (w*(N-b):ℕ):=by
      push_cast
      rw[Nat.cast_sub hb.le]
      nlinarith only [mul_le_mul_of_nonneg_left hLen (Nat.cast_nonneg (α:=ℝ) w)]
    have hLarge:2*((w:ℝ)+2) ≤ η₁*(w*(N-b):ℕ):=by
      have hh:2*((w:ℝ)+2)/(η₁*τ*w) ≤ F:=by
        dsimp[F]
        have H1:0≤4*((w:ℝ)+1)/(Real.sqrt η*τ*w):=by positivity [Real.sqrt_pos.2 hη]
        have H2:0≤(Nmin:ℝ)/τ:=by positivity
        linarith
      have H:= (div_le_iff₀ (by positivity :0 < η₁*τ*w)).mp (hh.trans hF.le)
      nlinarith only [H,mul_le_mul_of_nonneg_left hLen' hη₁.le]
    have hLargeC:4*((w:ℝ)+1) ≤ Real.sqrt η*(w*(N-b):ℕ):=by
      have hh:4*((w:ℝ)+1)/(Real.sqrt η*τ*w) ≤ F:=by
        dsimp[F]
        have H1:0≤2*((w:ℝ)+2)/(η₁*τ*w):=by positivity
        have H2:0≤(Nmin:ℝ)/τ:=by positivity
        linarith
      have H:= (div_le_iff₀ (by positivity [Real.sqrt_pos.2 hη] :0 < Real.sqrt η*τ*w)).mp (hh.trans hF.le)
      nlinarith only [H,mul_le_mul_of_nonneg_left hLen' (Real.sqrt_nonneg η)]
    have hNmin':Nmin ≤ N-b+1:=by
      have hh:(Nmin:ℝ)/τ ≤ F:=by
        dsimp[F]
        have H1:0≤2*((w:ℝ)+2)/(η₁*τ*w):=by positivity
        have H2:0≤4*((w:ℝ)+1)/(Real.sqrt η*τ*w):=by positivity [Real.sqrt_pos.2 hη]
        linarith
      have H:= (div_le_iff₀ hτ).mp (hh.trans hF.le)
      have H':(Nmin:ℝ) ≤ ((N-b:ℕ):ℝ):=by rw[Nat.cast_sub hb.le];linarith only [H,hLen]
      exact (by exact_mod_cast H' : Nmin ≤ N-b).trans (by omega)
    have hSmall:B*((delta cap)^ηg)^β ≤ 1/2:=by
      have hNgCap:Ng ≤ cap:=by dsimp[cap₀] at hCap0;omega
      have Hγ:2 ≤ (delta cap)^(-γ):=by simpa only [pow_zero,mul_one] using hNg cap hNgCap
      have hγ2:(delta cap)^γ ≤ 1/2:=by
        rw[Real.rpow_neg (delta_pos _).le,←one_div] at Hγ
        apply (le_div_iff₀ (by norm_num:0 < (2:ℝ))).2
        have HH:2*(delta cap)^γ ≤ 1:=(le_div_iff₀ (Real.rpow_pos_of_pos (delta_pos _) _)).mp Hγ
        linarith
      calc
        _ ≤ (delta cap)^(-γ)*((delta cap)^ηg)^β:=mul_le_mul_of_nonneg_right hBOrig (Real.rpow_nonneg (Real.rpow_nonneg (delta_pos _).le _) _)
        _=(delta cap)^(ηg*β-γ):=by rw[←Real.rpow_mul (delta_pos _).le,←Real.rpow_add (delta_pos _)];congr 1;ring
        _ ≤ (delta cap)^γ:=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by nlinarith only [hγβ,hγ.le])
        _ ≤ _:=hγ2
    obtain ⟨hPoly,hBranch,hFine⟩:=hMaster N hNM b hb hLen
    have HP:=ww_actual_padded_selected E H hw hN hb hM ht ht2 hC' hC'0 hK' hB hΓ hβ.le hβ1 he he1 (by linarith) hc hc1 hcT hcT'
      hηg.le hηg1 hs₀ hs₁ hν hν1 hη hη1 hξ.le hη₁ hη₁1 hζ hζ1 hγ.le hε.le hηcap le_rfl hη₁η hζcap hLossSparse hLossPos hLossSlope hLossKT hcLocal
      hcap hcap1 hLarge hLargeC hNmin' hNT
      ((by gcongr : (C'+2)*(2:ℝ)^w+2 ≤ (Cmax+2)*(2:ℝ)^w+2).trans hC₀.le)
      ((by linarith only [hC'0] :2*C'+3 ≤ 2*Cmax+3).trans hJN.le)
      ((by linarith only [hC'0] :C'+2 ≤ Cmax+2).trans hJT.le)
      hρ hρcap hSmall hK'' IH hEKT hERow hERel hMass'
      (fun p hp=>(hLocal p hp).1) (fun p hp=>(hLocal p hp).2) hSlope hS0 hS1 hPrep hTerm hz hZ hPoly hBranch hFine
      (hLogs (w*N) M 0 1 C' (zero_le_one.trans hC') hC'0 E)
    let J:=(delta (w*(N-b)))^(-ζ)
    have hzJ:z ≤ J:=by
      have HH:z ≤ (delta (w*(N-b)))^(-ζ/8):=(show z≤z*(((w*N:ℕ):ℝ)+3)^4 by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (w*N)] :1≤((w*N:ℕ):ℝ)+3) : 1 ≤ (((w*N:ℕ):ℝ)+3)^4) (zero_le_one.trans hz)).trans hPoly
      exact HH.trans (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith))
    have hReserve:(4:ℝ)^L*(delta pad)^(-(4*L+e+t/2)) ≤ J:=by
      calc
        _ ≤ (4:ℝ)^L*(delta w)^(-(4*L+e+1)):=mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_nonpos (delta_pos w) (ww_actual_delta_antitone hpad.le) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_ge (delta_pos w) (delta_le_one w) (by linarith))) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ z:=hZ _ (by simp[wwFixedVals])
        _ ≤ J:=hzJ
    have HP':J*(c*((C*(2:ℝ)^pad)^4*(4*K)*B)^(-L))*(delta (cap+pad))^e*
      wwIncidenceQuantity (delta (cap+pad)) t Γ M D.P.card ≤ D.U.card:=by
      simpa only [E,C',K',←hIdx,hP',hU'] using HP
    have HFinal:=ww_actual_pad_transport ht.le ht2.le hC hK hB hΓ (by linarith :0≤L) hc.le
      (by linarith :1 ≤ J) (Nat.cast_nonneg (α:=ℝ) D.P.card) hReserve HP'
    convert HFinal using 1 <;> ring

end
end R532.OS29
