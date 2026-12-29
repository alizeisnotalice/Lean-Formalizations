module
public import R532.ActualWWGlobalCFJLZScalar

@[expose] public section
namespace R532.OS29
open Set Finset Filter Asymptotics
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

theorem wwCFJLZ_log_power_eventually (C r ε:ℝ)(hε:0<ε):
    ∀ᶠH:ℝ in atTop,C*(Real.log H)^r<H^ε:=by
  let c:ℝ:=1/(2*(|C|+1))
  have hc:0<c:=by positivity
  have h:= (isLittleO_log_rpow_rpow_atTop r hε).bound hc
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with H hH hHlarge
  have hH0:0<H:=(Real.exp_pos _).trans_le hHlarge
  have hLog:1 ≤ Real.log H:=by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hHlarge
  have hp:0 ≤ (Real.log H)^r:=Real.rpow_nonneg (by linarith) _
  have hR:0<H^ε:=Real.rpow_pos_of_pos hH0 _
  have hB:(Real.log H)^r ≤ c*H^ε:=by simpa only [Real.norm_of_nonneg hp,Real.norm_of_nonneg hR.le] using hH
  have hC:|C| *c<1:=by
    unfold c
    rw [mul_one_div,div_lt_iff₀ (show 0<2*(|C|+1) by positivity)]
    linarith [abs_nonneg C]
  calc
    _ ≤ |C| *(Real.log H)^r:=mul_le_mul_of_nonneg_right (le_abs_self _) hp
    _ ≤ |C| *(c*H^ε):=mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _=(|C| *c)*H^ε:=by ring
    _<1*H^ε:=mul_lt_mul_of_pos_right hC hR
    _=_:=one_mul _

theorem wwCFJLZ_small_scale {η γ κ:ℝ}(hη:0<η)(hη1:η<1/4)(hγ:0 ≤ γ)(hγsmall:γ ≤ η/4)
    (hκ:0<κ)(hκ1:κ ≤ 1/16):
    ∃δ₀:ℝ,0<δ₀∧δ₀ ≤ 1 ∧ ∀δ:ℝ,0<δ → δ ≤ δ₀ → ∀N:ℕ,κ*δ/16 ≤ delta N → delta N ≤ κ*δ/8 →
      (18/κ)^η*δ^(η*(η-γ)-η^3)<1 ∧ 4*delta N ≤ δ^η ∧ ((N+1:ℝ)*(N+6)) ≤ δ^(-η/4):=by
  let a:ℝ:=η*(η-γ)-η^3
  have ha:0<a:=by
    have h1:0<η*(η-γ-η^2):=mul_pos hη (by nlinarith [mul_lt_mul_of_pos_right hη1 hη])
    unfold a;linarith only [h1,show η*(η-γ-η^2)=η*(η-γ)-η^3 by ring]
  let Z:ℝ:=6+(Real.log (16/κ)+1)/Real.log 2
  have hLog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hKlog:0 ≤ Real.log (16/κ):=Real.log_nonneg ((le_div_iff₀ hκ).mpr (by linarith))
  have hZ:0<Z:=by unfold Z;positivity
  have hLarge:∀ᶠ H:ℝ in atTop,(18/κ)^η < H^a:=(tendsto_rpow_atTop ha).eventually (eventually_gt_atTop _)
  have hLogBig:=wwCFJLZ_log_power_eventually (Z^2) 2 (η/4) (by positivity)
  have hEv:∀ᶠ H:ℝ in atTop,Real.exp 1 ≤ H ∧ (18/κ)^η < H^a ∧ Z^2*(Real.log H)^(2:ℝ)<H^(η/4):=by
    filter_upwards [eventually_ge_atTop (Real.exp 1),hLarge,hLogBig] with H hH hA hB
    exact ⟨hH,hA,hB⟩
  obtain ⟨H₀,hH₀⟩:=eventually_atTop.mp hEv
  let H₁:=max H₀ (Real.exp 1)
  have hH₁:0<H₁:=(Real.exp_pos _).trans_le (le_max_right _ _)
  have hH₁one:1 ≤ H₁:=(Real.one_le_exp (by norm_num:0 ≤ (1:ℝ))).trans (le_max_right _ _)
  refine ⟨1/H₁,by positivity,(div_le_one hH₁).mpr hH₁one,?_⟩
  intro δ hδ hδ₁ N hdlo hdhi
  have hδ1:δ ≤ 1:=hδ₁.trans ((div_le_one hH₁).mpr hH₁one)
  let H:=1/δ
  have hH:0<H:=by unfold H;positivity
  have hH1:H₁ ≤ H:=(le_div_iff₀ hδ).mpr (by
    have H':= (le_div_iff₀ hH₁).mp hδ₁
    linarith only [H'])
  have hProp:=hH₀ H ((le_max_left _ _).trans hH1)
  have hLog:1 ≤ Real.log H:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hProp.1
  have hNpow:δ^(-a)=H^a:=by unfold H;rw [Real.div_rpow (by norm_num) hδ.le,Real.one_rpow,Real.rpow_neg hδ.le,one_div]
  have hNpow':δ^(-η/4)=H^(η/4):=by unfold H;rw [Real.div_rpow (by norm_num) hδ.le,Real.one_rpow,show -η/4=-(η/4) by ring,Real.rpow_neg hδ.le,one_div]
  refine ⟨?_,?_,?_⟩
  · change (18/κ)^η*δ^a<1
    have h:=hProp.2.1
    rw [←hNpow,Real.rpow_neg hδ.le,←one_div] at h
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hδ a)).mp h
  · have hPow:δ ≤ δ^η:=by
      exact (Real.rpow_one δ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
    have H':κ*δ ≤ δ/16:=by nlinarith [mul_le_mul_of_nonneg_right hκ1 hδ.le]
    linarith [hPow,hdhi,H']
  · have hNN:0<(2:ℝ)^N:=by positivity
    have hPow:(2:ℝ)^N ≤ (16/κ)*H:=by
      have h2:delta N*(2:ℝ)^N=1:=by unfold delta;rw [zpow_neg,zpow_natCast];field_simp
      have H':κ*δ*(2:ℝ)^N ≤ 16:=by
        have HA:=mul_le_mul_of_nonneg_right hdlo hNN.le
        nlinarith [h2]
      unfold H
      rw [show 16/κ*(1/δ)=16/(κ*δ) by ring]
      apply (le_div_iff₀ (mul_pos hκ hδ)).mpr
      convert H' using 1 <;> ring
    have hLg:=Real.log_le_log hNN hPow
    rw [Real.log_pow,Real.log_mul (by positivity:0<16/κ).ne' hH.ne'] at hLg
    have hN:(N:ℝ) ≤ (Real.log (16/κ)+Real.log H)/Real.log 2:=(le_div_iff₀ hLog2).mpr hLg
    have hNZ:(N:ℝ)+6 ≤ Z*Real.log H:=by
      unfold Z
      have hZ':0 ≤ Real.log (16/κ)/Real.log 2:=by positivity
      have H':Real.log (16/κ)/Real.log 2 ≤ Real.log (16/κ)/Real.log 2*Real.log H:=le_mul_of_one_le_right hZ' hLog
      have hE:(Real.log (16/κ)+Real.log H)/Real.log 2=Real.log (16/κ)/Real.log 2+Real.log H/Real.log 2:=by ring
      rw [hE] at hN
      rw [show (Real.log (16/κ)+1)/Real.log 2=Real.log (16/κ)/Real.log 2+1/Real.log 2 by ring]
      calc
        _ ≤ Real.log (16/κ)/Real.log 2+Real.log H/Real.log 2+6:=by linarith
        _ ≤ _:=by
          calc
            _ ≤ (Real.log (16/κ)/Real.log 2)*Real.log H+Real.log H/Real.log 2+6*Real.log H:=by linarith
            _=_:=by ring
    have hMul:((N+1:ℝ)*(N+6)) ≤ (Z*Real.log H)^2:=by
      convert mul_le_mul (show (N:ℝ)+1 ≤ Z*Real.log H by linarith) hNZ (by positivity) (by positivity:0 ≤ Z*Real.log H) using 1 <;> ring
    rw [hNpow']
    exact hMul.trans (by rw [mul_pow];exact (by simpa only [Real.rpow_two] using hProp.2.2.le))

end
end R532.OS29
