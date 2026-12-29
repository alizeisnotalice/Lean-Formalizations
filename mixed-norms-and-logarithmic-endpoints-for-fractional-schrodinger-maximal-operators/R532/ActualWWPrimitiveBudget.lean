module
public import R532.ActualWWScalarHierarchy

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 9000000

structure WWPrimitiveBudget {w N M:ℕ}{C:ℝ}(D:NiceConfig (w*N) 0 1 C M)
    (H:WWUniformGridShade D)(b JN:ℕ)(ξ η ν cLocal J:ℝ) where
  Jlarge : 1440 ≤ J
  L0_lower : 1 ≤ 3*(2*C+1)*(delta (w*N))^(-ξ)
  L0_upper : 3*(2*C+1)*(delta (w*N))^(-ξ) ≤ J
  step : wwStepOneLoss D ≤ J
  column : wwStepOneColumnLoss D ≤ J
  branch : 2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*w+1):ℝ)^(N-b+1) ≤ J
  ref : ∀S:Finset GridPoint,S.card ≤ D.P.card → wwLocalRefinementLoss w (N-b+1) ξ S ≤ J
  B1 : 2*(C+2)+1 ≤ J
  B2 : 2*C+9 ≤ J
  Gf : 5*(2:ℝ)^w+1 ≤ J
  Cmul : 49*(11+4*C) ≤ J
  Crec : (C+2)*(2:ℝ)^w+11 ≤ J
  Cbig : 2*((C+2)*(2:ℝ)^w+4)+1 ≤ J
  W : (delta w)^(-1:ℝ) ≤ J
  Wpow : (2:ℝ)^w ≤ J
  Cbase : 2*(C+4)+1 ≤ J
  JN1 : (2*JN+1:ℝ) ≤ J
  log : (Nat.log 2 M:ℝ)+1 ≤ J
  logU : (Nat.log 2 D.used.card:ℝ)+1 ≤ J
  N1 : ((N-b+1:ℕ):ℝ) ≤ J
  BG : 1/J ≤ (delta w)^(η+ν)
  CG : 1/J ≤ wwGlobalCBlockGain (w*(N-b)) w cLocal ((C+2)*(2:ℝ)^w+4) η

/-- Every fixed geometric coefficient is included in this finite
maximum, so after choosing w these requirements impose no extra
restriction on the terminal exponent. -/
def wwFixedVals (w JN b₀:ℕ)(Cmax ξ η ν cLocal e L:ℝ):Finset ℝ :=
  {1,1440,Cmax,12,4*((b₀:ℝ)+4)^2,2*((b₀:ℝ)+4),3*(2*Cmax+1),2*(Cmax+2)+1,2*Cmax+9,
  5*(2:ℝ)^w+1,49*(11+4*Cmax),(Cmax+2)*(2:ℝ)^w+11,2*((Cmax+2)*(2:ℝ)^w+4)+1,
  (delta w)^(-1:ℝ),(2:ℝ)^w,2*(Cmax+4)+1,2*(JN:ℝ)+1,
  (delta w)^(-ξ),(delta w)^(-η),
  32*(2+4*((Cmax+2)*(2:ℝ)^w)),(delta w)^(-(η+ν)),
  (64*(2*((Cmax+2)*(2:ℝ)^w+4)+1)*5)/(cLocal*(delta w)^η),
  25*(2:ℝ)^w, (4:ℝ)^L*(delta w)^(-(4*L+e+1))}

theorem ww_actual_fixedVals_bound (w JN b₀:ℕ)(Cmax ξ η ν cLocal e L:ℝ):
    ∃z:ℝ,1 ≤ z  ∧  ∀x ∈ wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L,x ≤ z:=by
  let S:=wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L
  have hS:S.Nonempty:=⟨1,by simp[S,wwFixedVals]⟩
  let z:=S.max' hS
  exact ⟨z,Finset.le_max' _ _ (by simp[S,wwFixedVals]),fun x hx=>Finset.le_max' _ _ hx⟩

theorem ww_actual_primitive_budget {w N M b JN b₀:ℕ}{C Cmax ξ η ν cLocal e L z j J:ℝ}
    (D:NiceConfig (w*N) 0 1 C M)(H:WWUniformGridShade D)
    (hw:0 < w)(hb:b < N)(hC:1 ≤ C)(hCmax:C ≤ Cmax)
    (hξ:0 ≤ ξ)(hcg:0 < cLocal)
    (hz:1 ≤ z)(hZ:∀x ∈ wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L,x ≤ z)
    (hJ:J=j^8)(hj:1 ≤ j)
    (hPoly:z*(((w*N:ℕ):ℝ)+3)^4 ≤ j)
    (hBranch:(2*(2*w+1):ℝ)^(N-b+1) ≤ j)
    (hFine:(delta (w*N))^(-ξ) ≤ j)
    (hLogs:Nat.log 2 D.P.card ≤ 2*(w*N)  ∧  Nat.log 2 M ≤ w*N+b₀  ∧  Nat.log 2 D.used.card ≤ 3*(w*N)+b₀):
    Nonempty (WWPrimitiveBudget D H b JN ξ η ν cLocal J):=by
  let T:ℝ:=(w*N:ℕ)
  let U:=T+3
  have hT:0 ≤ T:=Nat.cast_nonneg _
  have hU:1 ≤ U:=by dsimp[U];linarith
  have hzj:z ≤ j:=(show z ≤ z*U^4 by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hU : 1 ≤ U^4) (zero_le_one.trans hz)).trans hPoly
  have hJ':∀k:ℕ,k ≤ 8 → j^k ≤ J:=fun k hk=>hJ.symm ▸ pow_le_pow_right₀ hj hk
  have hjJ:j ≤ J:=by simpa only [pow_one] using hJ' 1 (by decide)
  have hZJ:∀x ∈ wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L,x ≤ J:=fun x hx=>((hZ x hx).trans hzj).trans hjJ
  have hJ1:1 ≤ J:=hj.trans hjJ
  have hPoly1:∀k:ℕ,k ≤ 4 → z*U^k ≤ j:=fun k hk=>(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU hk) (zero_le_one.trans hz)).trans hPoly
  have hLLog:(Nat.log 2 D.P.card:ℝ)+1 ≤ 2*U:=by
    have H':(Nat.log 2 D.P.card:ℝ) ≤ 2*T:=by dsimp[T];exact_mod_cast hLogs.1
    dsimp[U];linarith
  have hULog:(Nat.log 2 D.used.card:ℝ)+1 ≤ (b₀+4:ℝ)*U:=by
    have H':(Nat.log 2 D.used.card:ℝ) ≤ 3*T+b₀:=by dsimp[T];exact_mod_cast hLogs.2.2
    dsimp[U];nlinarith [Nat.cast_nonneg (α:=ℝ) b₀,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b₀) hT]
  have hMLog:(Nat.log 2 M:ℝ)+1 ≤ (b₀+4:ℝ)*U:=by
    have H':(Nat.log 2 M:ℝ) ≤ T+b₀:=by dsimp[T];exact_mod_cast hLogs.2.1
    dsimp[U];nlinarith [Nat.cast_nonneg (α:=ℝ) b₀,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b₀) hT]
  have hCoeffLog:4*(b₀+4:ℝ)^2 ≤ z:=hZ _ (by simp[wwFixedVals])
  have hDlogJ:2*((Nat.log 2 D.P.card:ℝ)+1) ≤ j:=by
    calc
      _ ≤ 4*U:=by linarith
      _ ≤ z*U:=mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) b₀]) (zero_le_one.trans hU)
      _ ≤ _:=by simpa only [pow_one] using hPoly1 1 (by decide)
  have hUlogJ:2*((Nat.log 2 D.used.card:ℝ)+1) ≤ j:=by
    calc
      _ ≤ (2*(b₀+4:ℝ))*U:=by linarith
      _ ≤ z*U:=mul_le_mul_of_nonneg_right (hZ _ (by simp[wwFixedVals])) (zero_le_one.trans hU)
      _ ≤ _:=by simpa only [pow_one] using hPoly1 1 (by decide)
  have hMlogJ:(Nat.log 2 M:ℝ)+1 ≤ J:=by
    refine (hMLog.trans (mul_le_mul_of_nonneg_right (show (b₀+4:ℝ)≤z by nlinarith [Nat.cast_nonneg (α:=ℝ) b₀]) (zero_le_one.trans hU))).trans ?_
    exact (by simpa only [pow_one] using hPoly1 1 (by decide) : z*U ≤ j).trans hjJ
  have hL0lo:1 ≤ 3*(2*C+1)*(delta (w*N))^(-ξ):=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith))
  have hL0:3*(2*C+1)*(delta (w*N))^(-ξ) ≤ J:=by
    have hFix:3*(2*C+1) ≤ j:=(show 3*(2*C+1)≤z by linarith only [hCmax,hZ (3*(2*Cmax+1)) (by simp[wwFixedVals])]).trans hzj
    refine (mul_le_mul hFix hFine (Real.rpow_nonneg (delta_pos _).le _) (zero_le_one.trans hj)).trans ?_
    rw[←pow_two];exact hJ' 2 (by decide)
  have hStep:wwStepOneLoss D ≤ J:=by
    unfold wwStepOneLoss
    calc
      _=(2*((Nat.log 2 D.P.card:ℝ)+1))*(2*((Nat.log 2 D.used.card:ℝ)+1)):=by ring
      _ ≤ j*j:=by gcongr
      _ ≤ _:=by rw[←pow_two];exact hJ' 2 (by decide)
  have hHlog:2*((Nat.log 2 H.P.card:ℝ)+1) ≤ j:=by
    have hh:(Nat.log 2 H.P.card:ℝ) ≤ Nat.log 2 D.P.card:=by exact_mod_cast Nat.log_mono_right (b:=2) (Finset.card_le_card H.P_sub)
    exact (by linarith only [hh,hDlogJ])
  have hRef:∀S:Finset GridPoint,S.card ≤ D.P.card → wwLocalRefinementLoss w (N-b+1) ξ S ≤ J:=by
    intro S hS
    have hSlog:2*((Nat.log 2 S.card:ℝ)+1) ≤ j:=by
      have hh:(Nat.log 2 S.card:ℝ) ≤ Nat.log 2 D.P.card:=by exact_mod_cast Nat.log_mono_right (b:=2) hS
      linarith only [hh,hDlogJ]
    have hLocalFine:(delta (w*(N-b+1)))^(-ξ) ≤ j*j:=by
      rw[Nat.mul_add,mul_one,delta_add,Real.mul_rpow (delta_pos _).le (delta_pos _).le]
      exact mul_le_mul ((Real.rpow_le_rpow_of_nonpos (delta_pos _) (ww_actual_delta_antitone (Nat.mul_le_mul_left w (Nat.sub_le _ _))) (by linarith)).trans hFine)
        ((hZ _ (by simp[wwFixedVals])).trans hzj) (Real.rpow_nonneg (delta_pos _).le _) (zero_le_one.trans hj)
    unfold wwLocalRefinementLoss
    calc
      _ ≤ j*j^2*(j*j):=by gcongr; exact Real.rpow_nonneg (delta_pos _).le _
      _=j^5:=by ring
      _ ≤ _:=hJ' 5 (by decide)
  have hCG:1/J ≤ wwGlobalCBlockGain (w*(N-b)) w cLocal ((C+2)*(2:ℝ)^w+4) η:=by
    have hD:64*(2*((C+2)*(2:ℝ)^w+4)+1)*(2*((w*(N-b)+w:ℕ):ℝ)+1)/(cLocal*(delta w)^η) ≤ J:=by
      have HN:(w*(N-b)+w:ℕ) ≤ 2*(w*N):=by
        have Hn:w*(N-b) ≤ w*N:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hwN:w ≤ w*N:=by simpa using Nat.mul_le_mul_left w (show 1 ≤ N by omega)
        omega
      have HN':(2*((w*(N-b)+w:ℕ):ℝ)+1) ≤ 5*U:=by
        have h:(w*(N-b)+w:ℕ) ≤ 2*(w*N):=HN
        have ht:(w*(N-b)+w:ℕ) ≤ 2*T:=by dsimp[T];exact_mod_cast HN
        dsimp[U];linarith
      calc
        _ ≤ (64*(2*((Cmax+2)*(2:ℝ)^w+4)+1)*5)/(cLocal*(delta w)^η)*U:=by
          rw[show 64*(2*((Cmax+2)*(2:ℝ)^w+4)+1)*5/(cLocal*(delta w)^η)*U=
            64*(2*((Cmax+2)*(2:ℝ)^w+4)+1)*(5*U)/(cLocal*(delta w)^η) by ring]
          apply div_le_div_of_nonneg_right _ (by positivity [delta_pos w])
          gcongr
          have hCmax0:0≤Cmax:=zero_le_one.trans (hC.trans hCmax)
          positivity
        _ ≤ z*U:=mul_le_mul_of_nonneg_right (hZ _ (by simp[wwFixedVals])) (zero_le_one.trans hU)
        _ ≤ _:=((by simpa only [pow_one] using hPoly1 1 (by decide) : z*U ≤ j)).trans hjJ
    unfold wwGlobalCBlockGain
    apply (div_le_div_iff₀ (zero_lt_one.trans_le hJ1) (by positivity)).2
    rw[div_le_iff₀ (by positivity [delta_pos w])] at hD
    simpa only [one_mul,mul_comm] using hD
  have hBG:1/J ≤ (delta w)^(η+ν):=by
    apply (div_le_iff₀ (zero_lt_one.trans_le hJ1)).2
    have HH:=hZJ ((delta w)^(-(η+ν))) (by simp[wwFixedVals])
    rw[Real.rpow_neg (delta_pos _).le,←one_div] at HH
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (delta_pos _) _)).mp HH |>.trans_eq (by ring)
  refine ⟨{
    Jlarge:=hZJ _ (by simp[wwFixedVals]),L0_lower:=hL0lo,L0_upper:=hL0,
    step:=hStep,column:=by exact hUlogJ.trans hjJ,
    branch:= (mul_le_mul hHlog hBranch (by positivity) (zero_le_one.trans hj)).trans (by rw[←pow_two];exact hJ' 2 (by decide)),
    ref:=hRef,
    B1:=(by linarith only [hCmax,hZJ (2*(Cmax+2)+1) (by simp[wwFixedVals])]),
    B2:=(by linarith only [hCmax,hZJ (2*Cmax+9) (by simp[wwFixedVals])]),
    Gf:=hZJ _ (by simp[wwFixedVals]),Cmul:=by linarith only [hCmax,hZJ (49*(11+4*Cmax)) (by simp[wwFixedVals])],
    Crec:=by
      exact (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hCmax le_rfl) (by positivity)) le_rfl).trans (hZJ _ (by simp[wwFixedVals])),
    Cbig:=by
      exact (by gcongr : 2*((C+2)*(2:ℝ)^w+4)+1 ≤ 2*((Cmax+2)*(2:ℝ)^w+4)+1).trans (hZJ _ (by simp[wwFixedVals])),
    W:=hZJ _ (by simp[wwFixedVals]),Wpow:=hZJ _ (by simp[wwFixedVals]),
    Cbase:=by linarith only [hCmax,hZJ (2*(Cmax+4)+1) (by simp[wwFixedVals])],
    JN1:=hZJ _ (by simp[wwFixedVals]),log:=hMlogJ,logU:=by linarith,
    N1:=?_, BG:=hBG, CG:=hCG}⟩
  have hN':((N-b+1:ℕ):ℝ) ≤ U:=by
    have HN:N ≤ w*N:=by simpa using Nat.mul_le_mul_right N (show 1 ≤ w by omega)
    have HH:N-b+1 ≤ w*N+3:=by omega
    dsimp[U,T]
    exact_mod_cast HH
  exact hN'.trans ((show U≤z*U by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (zero_le_one.trans hU)).trans ((by simpa only [pow_one] using hPoly1 1 (by decide) : z*U ≤ j).trans hjJ))

end
end R532.OS29
