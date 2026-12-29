module
public import R532.ActualCFJLZLogAbsorption

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory Asymptotics
open scoped Classical BigOperators ENNReal NNReal

def heavyJConst (P:ℝ):ℝ:=1+Real.log (2*(P+1))/Real.log 2+10/Real.log 2
def heavyNConst:ℝ:=1+Real.log 4/Real.log 2+1/Real.log 2

theorem heavyJConst_pos {P:ℝ}(hP:0 ≤ P):0<heavyJConst P:=by
  unfold heavyJConst
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlogP:0 ≤ Real.log (2*(P+1)):=Real.log_nonneg (by linarith)
  positivity

theorem heavyNConst_pos:0<heavyNConst:=by
  unfold heavyNConst
  positivity [Real.log_pos (by norm_num : (1:ℝ)<4),Real.log_pos (by norm_num : (1:ℝ)<2)]

/-- The three numerical gates in the finite heavy-tube proof are all
eventually true under the precise original strict exponent margins.
In addition, the final exceptional loss is o(M/log(2K)) uniformly in
the allowed parent scales K; here we obtain the stronger M/log². -/
theorem heavy_eventual_numeric (P Cerr L Dv cδ b β η τ δ₀ ζ ω Cfinal:ℝ)
    (hP:0 ≤ P)(hCerr:0 ≤ Cerr)(hL:2 ≤ L)(hDv:0<Dv)(hcδ:0<cδ)(hb:0<b)(hCfinal:0 ≤ Cfinal)
    (hTwoExp:τ<η^3)(hDiscardExp:0<9-2*β+δ₀-τ)
    (hGain:2*ω+ζ+2*η+3*τ/2<δ₀):
    ∀ᶠH:ℝ in atTop,
      Real.exp 1 ≤ H ∧
      Cerr*H^(-20:ℝ) ≤ H^(-10:ℝ)/2 ∧
      (4*H)*H^(-10:ℝ) ≤ H^(-2*β+δ₀)*H^(-τ)/2 ∧
      ∃J N:ℕ,0<J ∧ 0<N ∧
        P+1<H^(-10:ℝ)*2^J ∧ 4*H<(2:ℝ)^N ∧
        16*(J:ℝ)*H^τ*(L*Dv)^β ≤ (cδ/H)^(-η^3) ∧
        ∀K:ℝ,2 ≤ K → K^b ≤ L*H → 
          Cfinal*((J:ℝ)*N)*(8*(J:ℝ))^(3/2:ℝ)*H^(2*ω+ζ+2*η+3*τ/2-δ₀)<
            1/(Real.log (2*K))^2 :=by
  let Jc:=heavyJConst P
  let Nc:=heavyNConst
  let Kc:=Real.log 2+(Real.log L+1)/b
  let eps:=δ₀-(2*ω+ζ+2*η+3*τ/2)
  have hJc:0<Jc:=heavyJConst_pos hP
  have hNc:0<Nc:=heavyNConst_pos
  have hKc:0<Kc:=by
    unfold Kc
    positivity [Real.log_pos (by norm_num : (1:ℝ)<2),Real.log_nonneg (show 1 ≤ L by linarith)]
  have hEps:0<eps:=by unfold eps;linarith
  have hErrE:=eventual_log_power_lt_rpow (2*Cerr) 0 10 (by norm_num)
  have hDiscE:=eventual_log_power_lt_rpow 8 0 (9-2*β+δ₀-τ) hDiscardExp
  have hTwoE:=eventual_log_power_lt_rpow (16*Jc*(L*Dv)^β*cδ^(η^3)) 1 (η^3-τ) (sub_pos.mpr hTwoExp)
  have hFinalE:=eventual_log_power_lt_rpow
    (Cfinal*Jc*Nc*(8*Jc)^(3/2:ℝ)*Kc^2) (11/2:ℝ) eps hEps
  filter_upwards [eventually_ge_atTop (Real.exp 1),hErrE,hDiscE,hTwoE,hFinalE] with H hH hErr hDisc hTwo hFinal
  have hH0:0<H:=(Real.exp_pos _).trans_le hH
  have hLog:1 ≤ Real.log H:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hH
  have hlog0:0<Real.log H:=by linarith
  have hErr':Cerr*H^(-20:ℝ) ≤ H^(-10:ℝ)/2:=by
    rw [Real.rpow_zero,mul_one] at hErr
    have hh:=mul_le_mul_of_nonneg_right hErr.le (Real.rpow_nonneg hH0.le (-20:ℝ))
    rw [←Real.rpow_add hH0,show (10:ℝ)+(-20)=(-10:ℝ) by norm_num] at hh
    linarith only [hh,show (2*Cerr)*H^(-20:ℝ)=2*(Cerr*H^(-20:ℝ)) by ring]
  have hDisc':(4*H)*H^(-10:ℝ) ≤ H^(-2*β+δ₀)*H^(-τ)/2:=by
    rw [Real.rpow_zero,mul_one] at hDisc
    have hh:=mul_le_mul_of_nonneg_right hDisc.le (Real.rpow_nonneg hH0.le (-9:ℝ))
    rw [←Real.rpow_add hH0,show 9-2*β+δ₀-τ+(-9)=(-2*β+δ₀)+(-τ) by ring,Real.rpow_add hH0] at hh
    have he:H*H^(-10:ℝ)=H^(-9:ℝ):=by
      calc
        _=H^(1:ℝ)*H^(-10:ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hH0]; norm_num
    rw [mul_assoc,he]
    linarith only [hh]
  obtain ⟨J,N,hJ,hN,hUp,hCard,hJlog,hNlog⟩:=heavy_dyadic_counts P H hP hH
  have hJlog':(J:ℝ) ≤ Jc*Real.log H:=hJlog
  have hNlog':(N:ℝ) ≤ Nc*Real.log H:=hNlog
  refine ⟨hH,hErr',hDisc',J,N,hJ,hN,hUp,hCard,?_,?_⟩
  · rw [Real.rpow_one] at hTwo
    have hcPos:0<cδ^(η^3):=Real.rpow_pos_of_pos hcδ _
    have hDvL:0<(L*Dv)^β:=Real.rpow_pos_of_pos (mul_pos (by linarith) hDv) _
    have h1:16*(J:ℝ)*(L*Dv)^β*cδ^(η^3) ≤ H^(η^3-τ):=by
      calc
        _ ≤ 16*(Jc*Real.log H)*(L*Dv)^β*cδ^(η^3):=by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJlog' (by norm_num)) hDvL.le) hcPos.le
        _=(16*Jc*(L*Dv)^β*cδ^(η^3))*Real.log H:=by ring
        _ ≤ _:=hTwo.le
    have h2:=mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hH0.le τ)
    rw [←Real.rpow_add hH0,show η^3-τ+τ=η^3 by ring] at h2
    rw [Real.div_rpow hcδ.le hH0.le,Real.rpow_neg hcδ.le,Real.rpow_neg hH0.le,
      div_inv_eq_mul,←div_eq_inv_mul]
    apply (le_div_iff₀ hcPos).mpr
    convert h2 using 1 <;> ring
  · intro K hK hComp
    have hKlog:Real.log (2*K) ≤ Kc*Real.log H:=logK_from_H K H L b hK hH (by linarith) hb hComp
    have hLogK:0<Real.log (2*K):=Real.log_pos (by linarith)
    have hJ0:0 ≤ (J:ℝ):=Nat.cast_nonneg _
    have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg _
    have hProduct: Cfinal*((J:ℝ)*N)*(8*(J:ℝ))^(3/2:ℝ)*(Real.log (2*K))^2 ≤ 
      (Cfinal*Jc*Nc*(8*Jc)^(3/2:ℝ)*Kc^2)*(Real.log H)^(11/2:ℝ):=by
      calc
        _ ≤ Cfinal*(Jc*Real.log H*(Nc*Real.log H))*(8*(Jc*Real.log H))^(3/2:ℝ)*(Kc*Real.log H)^2:=by
          gcongr
        _=_:=by
          rw [show 8*(Jc*Real.log H)=(8*Jc)*Real.log H by ring,
            Real.mul_rpow (by positivity :0 ≤ 8*Jc) hlog0.le]
          have he:(Real.log H)*(Real.log H)*(Real.log H)^(3/2:ℝ)*(Real.log H)^2=(Real.log H)^(11/2:ℝ):=by
            calc
              _=(Real.log H)^(1:ℝ)*(Real.log H)^(1:ℝ)*(Real.log H)^(3/2:ℝ)*(Real.log H)^(2:ℝ):=by rw [Real.rpow_one,Real.rpow_two]
              _=_:=by rw [←Real.rpow_add hlog0,←Real.rpow_add hlog0,←Real.rpow_add hlog0];norm_num
          rw [←he]
          ring
    have hResult: Cfinal*((J:ℝ)*N)*(8*(J:ℝ))^(3/2:ℝ)*(Real.log (2*K))^2<H^eps:=hProduct.trans_lt hFinal
    have hExp:2*ω+ζ+2*η+3*τ/2-δ₀= -eps:=by unfold eps;ring
    rw [hExp,Real.rpow_neg hH0.le]
    apply (lt_div_iff₀ (sq_pos_of_pos hLogK)).mpr
    have hInv:=mul_lt_mul_of_pos_right hResult (inv_pos.mpr (Real.rpow_pos_of_pos hH0 eps))
    rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hH0 eps).ne'] at hInv
    convert hInv using 1 <;> ring

end R532.CFJLZSelection
