module
public import R532.ActualWWTerminalBudget

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 18000000

def WWTerminalAt (s₀ ε a:ℝ)(J:ℕ)(c:ℝ)(N:ℕ):Prop:=
  ∀n≥N,∀s t A C K Γ:ℝ,
      s₀ ≤ s  →  s ≤ 1  →  0 ≤ t  →  t ≤ 2  →  0 ≤ C  →  C+2 ≤ J  →  1 ≤ A  →  A ≤ (delta n)^(-a)  → 
      1 ≤ K  →  K ≤ (delta n)^(-a)  →  1 ≤ Γ  →  ∀M:ℕ,0 < M  →  ∀D:NiceConfig n s A C M,
      wwPointKT (delta n) t K D.P  →  (M:ℝ) ≤ (delta n)^(-s-ε)  →  (M:ℝ)*(delta n)^(min t (2-t)) ≤ Γ  → 
      c*(delta n)^(2*ε)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ D.U.card

/-- All terminal alternatives and the actual smaller-scale cases
on the same padded selected profile. Fixed scalar and exponent
budgets are explicit and independent of the geometry. -/
theorem ww_actual_padded_selected {w N M cap b JN C₀ Nmin b₀ JT NT:ℕ}
    {t C Cmax K B Γ ρ β₀ e L c ηg s₀ ν η ξ η₁ ζ γ aT ε cT cLocal z:ℝ}
    (D:NiceConfig (w*N) 0 1 C M)(H:WWUniformGridShade D)
    (hw:3 ≤ w)(hN:0 < N)(hb:b < N)(hM:0 < M)(ht:0 < t)(ht2:t < 2)
    (hC:1 ≤ C)(hCmax:C ≤ Cmax)(hK:1 ≤ K)(hB:1 ≤ B)(hΓ:1 ≤ Γ)(hβ:0 ≤ β₀)(hβ1:β₀ ≤ 1)
    (he:0 < e)(he1:e ≤ 1)(hL:1 ≤ L)(hc:0 < c)(hc1:c ≤ 1)(hcT:0 < cT)(hcT':c ≤ cT)
    (hηg:0 ≤ ηg)(hηg1:ηg ≤ 1)(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hν1:ν/4 ≤ 1)
    (hη:0 < η)(hη1:η ≤ 1)(hξ:0 ≤ ξ)(hη₁:0 < η₁)(hη₁1:η₁ ≤ 1/4)(hζ:0 < ζ)(hζ1:ζ ≤ 1)(hγ:0 ≤ γ)
    (hε:0 ≤ ε)(hEta:η ≤ (e/100)^2)(hNu:ν ≤ e/20)(hEta1:η₁ ≤ η/100)
    (hZeta:ζ*(30*L+100) ≤ η₁*e/100)
    (hLossSparse:4*ζ+γ+ηg+(ζ+s₀)/2 ≤ e)
    (hLossPos:3*ζ+2*ε ≤ e)(hLossSlope:ζ+η₁+ηg ≤ aT)(hLossKT:ζ+γ ≤ aT)
    (hLocC:0 < cLocal)
    (hCap:cap ≤ w*N)(hCap1:w*N < cap+w)
    (hLarge:2*((w:ℝ)+2) ≤ η₁*(w*(N-b):ℕ))
    (hLargeC:4*((w:ℝ)+1) ≤ Real.sqrt η*(w*(N-b):ℕ))
    (hNmin:Nmin ≤ N-b+1)(hNT:NT ≤ w*N)
    (hC₀:(C+2)*(2:ℝ)^w+2 ≤ C₀)(hJN:2*C+3 ≤ JN)(hCJ:C+2 ≤ JT)
    (hρ:delta cap ≤ ρ)(hρcap:ρ ≤ (delta cap)^ηg)
    (hSmall:B*((delta cap)^ηg)^β₀ ≤ 1/2)
    (hKorig:K ≤ 4*(delta cap)^(-γ))
    (hInd:∀i < cap,WWGridInternalAt i t ηg β₀ e L c)
    (hKT:wwPointKT (delta (w*N)) t K D.P)
    (hAbs:∀p ∈ D.P,wwRowKT (delta (w*N)) (min t (2-t)) Γ (D.rows p))
    (hRel:∀p ∈ D.P,wwRowCoarse ρ (delta (w*N)) β₀ B (D.rows p))
    (hMass:(M:ℝ)*D.P.card ≤ (3*(2*C+1)*(delta (w*N))^(-ξ))*(wwLeafProduct H.g N:ℝ)*H.P.card)
    (hG:∀p ∈ H.P,∀x r:ℝ,delta (w*b) ≤ r → r ≤ 1 → 
      (((wwNodeSet (2^w) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (w*b)*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ 5*(2:ℝ)^w*Γ*(r/delta (w*b))^(min t (2-t)))
    (hLocal:∀p ∈ H.P,∀q ∈ wwNodeSet (2^w) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^w)^(N-b)=q)
      (R.card:ℝ)=(delta (w*(N-b)))^(-wwDyadicTailSlope N (wwActualOneProfile H.g) b) ∧ 
        ∀x r:ℝ,delta (w*N) ≤ r → r ≤ delta (w*b) → 
          ((R.filter (fun i:ℕ=>|delta (w*N)*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ 
            (5*(2:ℝ)^w*(delta (w*(N-b)))^(-η₁))*(r/delta (w*b))^(wwDyadicTailSlope N (wwActualOneProfile H.g) b)*R.card)
    (hSlope:wwDyadicTailSlope N (wwActualOneProfile H.g) 0 ≤ wwDyadicTailSlope N (wwActualOneProfile H.g) b)
    (hSlope0:0 ≤ wwDyadicTailSlope N (wwActualOneProfile H.g) b)(hSlope1:wwDyadicTailSlope N (wwActualOneProfile H.g) b ≤ 1)
    (hPrep:WWBroadPreparationAt s₀ ν η ξ w C₀ Nmin cLocal)
    (hTerm:WWTerminalAt s₀ ε aT JT cT NT)
    (hz:1 ≤ z)(hZ:∀x ∈ wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L,x ≤ z)
    (hPoly:z*(((w*N:ℕ):ℝ)+3)^4 ≤ (delta (w*(N-b)))^(-ζ/8))
    (hBranch:(2*(2*w+1):ℝ)^(N-b+1) ≤ (delta (w*(N-b)))^(-ζ/8))
    (hFine:(delta (w*N))^(-ξ) ≤ (delta (w*(N-b)))^(-ζ/8))
    (hLogs:Nat.log 2 D.P.card ≤ 2*(w*N) ∧ Nat.log 2 M ≤ w*N+b₀ ∧ Nat.log 2 D.used.card ≤ 3*(w*N)+b₀):
    let J:=(delta (w*(N-b)))^(-ζ)
    J*(c*(C^4*K*B)^(-L))*(delta (w*N))^e*wwIncidenceQuantity (delta (w*N)) t Γ M D.P.card ≤ D.U.card:=by
  intro J
  let n:=w*(N-b)
  let d:=delta (w*N)
  let α:=delta n
  let R:=delta (w*b)
  let u:=wwDyadicTailSlope N (wwActualOneProfile H.g) b
  let j:=α^(-ζ/8)
  let base:=c*(C^4*K*B)^(-L)
  let L₀:=3*(2*C+1)*d^(-ξ)
  let A₀:=5*(2:ℝ)^w*α^(-η₁)
  have hJ:j^8=J:=by dsimp[j,J,α,n];rw[←Real.rpow_natCast,←Real.rpow_mul (delta_pos _).le];congr 1 <;> norm_num <;> ring
  have hj:1 ≤ j:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith)
  obtain ⟨Q⟩:=ww_actual_primitive_budget D H (by omega) hb hC hCmax hξ hLocC hz hZ hJ.symm hj hPoly hBranch hFine hLogs
  have hJ1:1 ≤ J:=by linarith [Q.Jlarge]
  have hJ0:0 < J:=by linarith
  have hd:0 < d:=delta_pos _
  have hd1:d ≤ 1:=delta_le_one _
  have hα:0 < α:=delta_pos _
  have hα1:α ≤ 1:=delta_le_one _
  have hdα:d ≤ α:=ww_actual_delta_antitone (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hJd:J ≤ d^(-ζ):=Real.rpow_le_rpow_of_nonpos hd hdα (by linarith)
  have hPoly':z ≤ j:=(show z≤z*(((w*N:ℕ):ℝ)+3)^4 by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (w*N)] :1≤((w*N:ℕ):ℝ)+3) : 1 ≤ (((w*N:ℕ):ℝ)+3)^4) (zero_le_one.trans hz)).trans hPoly
  have hzJ:z ≤ J:=hPoly'.trans (by rw[←hJ];simpa only [pow_one] using pow_le_pow_right₀ hj (show 1 ≤ 8 by decide))
  have hZJ:∀x ∈ wwFixedVals w JN b₀ Cmax ξ η ν cLocal e L,x ≤ J:=fun x hx=>(hZ x hx).trans hzJ
  have hCJ':C ≤ J:=hCmax.trans (hZJ _ (by simp[wwFixedVals]))
  have hK':K ≤ J*(delta cap)^(-γ):=hKorig.trans (mul_le_mul_of_nonneg_right (by linarith [Q.Jlarge]) (Real.rpow_nonneg (delta_pos _).le _))
  have hK'':K ≤ d^(-ζ-γ):=by
    calc
      _ ≤ J*(delta cap)^(-γ):=hK'
      _ ≤ d^(-ζ)*d^(-γ):=mul_le_mul hJd (Real.rpow_le_rpow_of_nonpos hd (ww_actual_delta_antitone hCap) (by linarith)) (Real.rpow_nonneg (delta_pos _).le _) (Real.rpow_nonneg hd.le _)
      _=_:=by rw[←Real.rpow_add hd] <;> congr 1 <;> ring
  have hBase0:0 ≤ base:=by dsimp[base];positivity
  have hBaseC:base ≤ c:=mul_le_of_le_one_right hc.le
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hK) hB) (by linarith))
  have hA:1 ≤ A₀:=one_le_mul_of_one_le_of_one_le (show 1≤5*(2:ℝ)^w by nlinarith [(one_le_pow₀ (by norm_num:1 ≤ (2:ℝ)) : 1 ≤ (2:ℝ)^w)])
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith))
  have hMup:=ww_actual_uniform_terminal_count (show 0 < w by omega) hN H hSlope
  have hMret:(M:ℝ) ≤ L₀*wwLeafProduct H.g N:=by
    have hP:0 < (D.P.card:ℝ):=by exact_mod_cast D.P_pos.card_pos
    exact (mul_le_mul_iff_of_pos_right hP).mp (hMass.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card H.P_sub) (mul_nonneg (zero_le_one.trans Q.L0_lower) (Nat.cast_nonneg _))))
  have hβg:0 ≤ min t (2-t):=le_min ht.le (by linarith)
  have hβg1:min t (2-t) ≤ 1:=by by_cases ht':t ≤ 1 <;> linarith [min_le_left t (2-t),min_le_right t (2-t)]
  have hK₀:(wwLeafProduct H.g (N-b):ℝ)=α^(-u):=by
    rw[ww_actual_tail_leaf_exponent (show 0<w by omega) H.g hb]
    dsimp[α,n,u]
    rw[delta_rpow,Nat.cast_mul,Nat.cast_sub hb.le]
    congr 1;ring
  by_cases hu:u < s₀
  · have hMu:(M:ℝ) ≤ d^(-ζ-s₀):=by
      calc
        _ ≤ L₀*wwLeafProduct H.g N:=hMret
        _ ≤ J*d^(-u):=mul_le_mul Q.L0_upper hMup (Nat.cast_nonneg _) hJ0.le
        _ ≤ d^(-ζ)*d^(-s₀):=mul_le_mul hJd (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hd.le _)
        _=_:=by rw[←Real.rpow_add hd] <;> congr 1 <;> ring
    have hρ':delta (w*N) ≤ (delta cap)^ηg:=(ww_actual_delta_antitone hCap).trans
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge (delta_pos cap) (delta_le_one cap) hηg1))
    have hρ'1:(delta cap)^ηg ≤ 1:=Real.rpow_le_one (delta_pos _).le (delta_le_one _) hηg
    exact ww_actual_terminal_sparse D hM hC hK hΓ ht.le ht2.le hρ' hρ'1 hρcap hSmall hKT hRel
      (by positivity [delta_pos (w*N)] :0 ≤ J*base*d^e)
      (ww_actual_terminal_sparse_budget hd (delta_pos cap) (delta_le_one cap) (ww_actual_delta_antitone hCap) hJ1 hJd hC hCJ' (by linarith [Q.Jlarge]) hK hK' hγ hηg
        (Nat.cast_nonneg _) hMu hBase0 (hBaseC.trans hc1) hLossSparse)
  · have hu':s₀ ≤ u:=le_of_not_gt hu
    by_cases hR:d^ηg ≤ R
    · have hSlopeB:5*A₀*R^(-u) ≤ d^(-aT):=by
        have H':25*(2:ℝ)^w ≤ J:=hZJ _ (by simp[wwFixedVals])
        convert ww_actual_terminal_slope_budget hd hα (delta_pos _) hdα (delta_le_one _) hd1 hSlope0 hSlope1 hR hη₁.le hJd (by positivity:0 ≤ 25*(2:ℝ)^w) H' hLossSlope using 1 <;> dsimp[A₀] <;> ring
      have hSlopeB0:1 ≤ 5*A₀*R^(-u):=one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith))
      have hRec:∀E:NiceConfig (w*N) u (5*A₀*R^(-u)) C (wwLeafProduct H.g N),
        wwPointKT d t K E.P → (wwLeafProduct H.g N:ℝ) ≤ d^(-u) → (wwLeafProduct H.g N:ℝ)*d^(min t (2-t)) ≤ Γ → 
        cT*d^(2*ε)*wwIncidenceQuantity d t Γ (wwLeafProduct H.g N) E.P.card ≤ E.U.card:=by
        intro E hKT' hM' hΓ'
        exact hTerm (w*N) hNT u t _ C K Γ hu' hSlope1 ht.le ht2.le (zero_le_one.trans hC) hCJ hSlopeB0 hSlopeB
          hK (hK''.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))) hΓ _ (wwLeafProduct_pos _ _) E hKT'
          (hM'.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))) hΓ'
      exact ww_actual_terminal_selected D H (by omega) hN hb.le hM hSlope0 hA Q.L0_lower hΓ hcT (by positivity [delta_pos (w*N)] :0 ≤ J*base*d^e) hMass hSlope hLocal hKT hAbs hRec
        (ww_actual_terminal_positive_budget hd hd1 hJ1 hJd (zero_le_one.trans Q.L0_lower) Q.L0_upper hBase0 (hBaseC.trans hcT') hLossPos)
    · have hR':R ≤ d^ηg:=(lt_of_not_ge hR).le
      obtain ⟨a,ha,ha2,hLower,hUpper,hSep,hSuffix⟩:=ww_actual_padded_angle (show 0 < w by omega) hη₁ hη₁1 hη hLarge hLargeC
      have hCscale:C*α ≤ 1:=by
        refine (mul_le_mul_of_nonneg_right hCJ' hα.le).trans ?_
        change α^(-ζ)*α≤1
        have HH:=Real.rpow_add hα (-ζ) 1
        rw[Real.rpow_one] at HH
        rw[←HH]
        exact Real.rpow_le_one hα.le hα1 (by linarith)
      have hRhoCap:∀i < cap,ρ ≤ (delta i)^ηg:=fun i hi=>hρcap.trans (Real.rpow_le_rpow (delta_pos _).le (ww_actual_delta_antitone hi.le) hηg)
      have hIdx:w*b+n=w*N:=by dsimp[n];rw[←Nat.mul_add];congr 1;omega
      have hn':w<n:=by change w<w*(N-b);omega
      have hlcap:w*b < cap:=by omega
      have hacap:w*N-a < cap:=by omega
      have hccap:∀r:ℕ,0 < r → r ≤ n → delta r ≤ α^(Real.sqrt η/2) → w*N-r < cap:=by
        intro r hr hrn hS
        have H':w < r:=hSuffix r hS
        omega
      have hAngle:(2+4*((C+2)*(2:ℝ)^w))/(delta a/32) ≤ J*α^(-η₁):=by
        have HH:(delta a)^(-1:ℝ) ≤ α^(-η₁):=ww_actual_delta_exponent_cross (by nlinarith only [hUpper])
        rw[show (2+4*((C+2)*(2:ℝ)^w))/(delta a/32)=(32*(2+4*((C+2)*(2:ℝ)^w)))*(delta a)^(-1:ℝ) by rw[Real.rpow_neg (delta_pos _).le,Real.rpow_one];field_simp [(delta_pos a).ne'] <;> ring]
        apply mul_le_mul _ HH (Real.rpow_nonneg (delta_pos _).le _) hJ0.le
        exact (by gcongr :32*(2+4*((C+2)*(2:ℝ)^w)) ≤ 32*(2+4*((Cmax+2)*(2:ℝ)^w))).trans (hZJ _ (by simp[wwFixedVals]))
      obtain ⟨hE,hBLoss,hCLoss,hBL,hCL,hNL,hCoef,hDeg,hCov⟩:=ww_actual_gain_hierarchy he hη hν hη₁ hζ hL hEta hNu hEta1 hZeta he1
      have hAL:J^(30*L+31)*α^e ≤ 1:=ww_actual_gain_power (ζ:=ζ) (J:=J) hα hα1 rfl (by nlinarith only [hBL,mul_nonneg hζ.le (show 0 ≤ (29:ℝ) by norm_num),he.le])
      have hBL':J^(30*L+60)*α^(e/2) ≤ 1:=ww_actual_gain_power (ζ:=ζ) (J:=J) hα hα1 rfl hBL
      have hCL':J^(30*L+60)*α^(Real.sqrt η*e/4-η) ≤ 1:=ww_actual_gain_power (ζ:=ζ) (J:=J) hα hα1 rfl hCL
      have hNL':J^(30*L+41)*(delta a)^e ≤ 1:=by
        have HH:(delta a)^e ≤ α^(η₁*e/2):=ww_actual_delta_exponent_cross (by nlinarith only [mul_le_mul_of_nonneg_right hLower he.le])
        exact (mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hJ0.le _)).trans (ww_actual_gain_power (ζ:=ζ) (J:=J) hα hα1 rfl hNL)
      have hCoef':J^5*α^(η-η₁)≤1:=by
        have H:=ww_actual_gain_power (ζ:=ζ) (J:=J) (r:=5) (e:=η-η₁) hα hα1 rfl (by linarith only [hCoef])
        simpa only [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H
      have hDeg':J^4*α^η≤1:=by
        have H:=ww_actual_gain_power (ζ:=ζ) (J:=J) (r:=4) (e:=η) hα hα1 rfl (by linarith only [hDeg])
        simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H
      have hCov':J^7*α^(η-2*η₁)≤1:=by
        have H:=ww_actual_gain_power (ζ:=ζ) (J:=J) (r:=7) (e:=η-2*η₁) hα hα1 rfl (by linarith only [hCov])
        simpa only [show (7:ℝ)=((7:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H
      exact ww_actual_selected_local D H hw hb hM ht ht2 hC hK hB hΓ hβ hβ1 he hL hc hηg hηg1 hη hη1 hν hν1 hLocC hE hBLoss hCLoss
        hs₀ hu' hSlope1 hη₁.le Q.Jlarge (by linarith [hLargeC]) hCscale hC₀ hNmin hJN (by omega) (by omega) hSep ((delta_pos _).le.trans hρ)
        hRhoCap hR' hlcap hacap hccap hInd hKT hAbs hRel hK₀ hMass hG hLocal hPrep Q.L0_lower Q.L0_upper Q.step Q.column Q.branch Q.ref
        Q.B1 Q.B2 Q.Gf Q.Cmul Q.Crec Q.Cbig Q.W Q.Wpow Q.Cbase Q.JN1 Q.log Q.logU Q.N1 hAngle Q.BG Q.CG hAL hBL' hCL' hNL'
        hCoef' hDeg' hCov'

end
end R532.OS29
