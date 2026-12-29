module
public import R532.ActualCFJLZScaledPhase

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def singleWavePacket (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H y:ℝ)(z:Plane):ℂ:=
  (↑H⁻¹:ℂ)*linePhase ν (z 0-y)*linePhase (φ ν) (z 1)*
    𝓕⁻ (compactOscAmplitude q hq (scaledPhaseImag φ ν H)
      (scaledPhaseImag_smooth hf ν H) (z 1/H^2)) ((z 0+z 1*deriv φ ν-y)/H)

theorem linePhase_add (a b c d:ℝ):
    linePhase a b*linePhase c d=Complex.exp ((↑(2*Real.pi*(a*b+c*d)):ℂ)*Complex.I):=by
  unfold linePhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The actual physical packet oscillatory integral, in the 2π Fourier
convention. The original e^{i phase} convention is recovered by
physical rescaling; no change to the true support or estimates. -/
theorem singleWavePacket_integral (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){ν H y:ℝ}(hν:|ν| ≤ 2)(hH:8 ≤ H)(z:Plane):
    singleWavePacket q hq φ hf ν H y z=(↑H⁻¹:ℂ)*
      ∫s,linePhase (ν+s/H) (z 0-y)*linePhase (φ (ν+s/H)) (z 1)*q s:=by
  unfold singleWavePacket
  rw [lineFourierInv_integral]
  simp only [compactOscAmplitude_apply,oscMultiplier,scaledPhaseImag]
  simp only [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs:s∈Icc (-2:ℝ) 2
  · rw [scaledPhaseReal_value_eq φ hH hν (abs_le.mpr hs)]
    have hp:linePhase ν (z 0-y)*linePhase (φ ν) (z 1)*
        linePhase s ((z 0+z 1*deriv φ ν-y)/H)*
        Complex.exp ((↑(z 1/H^2):ℂ)*(2*↑Real.pi*Complex.I*
          (↑(H^2*(φ (ν+s/H)-φ ν-deriv φ ν*s/H)):ℂ)))=
        linePhase (ν+s/H) (z 0-y)*linePhase (φ (ν+s/H)) (z 1):=by
      unfold linePhase
      simp only [←Complex.exp_add]
      congr 1
      push_cast
      have hH':H ≠ 0:=by linarith
      field_simp [hH']
      ring
    calc
      _ = (↑H⁻¹:ℂ)*(linePhase ν (z 0-y)*linePhase (φ ν) (z 1)*
        linePhase s ((z 0+z 1*deriv φ ν-y)/H)*
        Complex.exp ((↑(z 1/H^2):ℂ)*(2*↑Real.pi*Complex.I*
          (↑(H^2*(φ (ν+s/H)-φ ν-deriv φ ν*s/H)):ℂ))))*q s:=by ring
      _ = _:=by rw [hp]; ring
  · have h:q s=0:=by by_contra h; exact hs (hS h)
    simp [h]

theorem wavePacket_scale_numeric {W H K t:ℝ}(hW:0 < W)(hH:0 < H)(hHW:H ≤ W)(hK:0 < K)
    (hWdef:W=K^2/H):
    (H/W)*(1+|t|/H^2) ≤ 1+|t|/K^2:=by
  have he:(H/W)*(1+|t|/H^2)=H/W+|t|/(W*H):=by field_simp [hW.ne',hH.ne']
  rw [he,show W*H=K^2 by rw [hWdef];field_simp]
  have hh:H/W ≤ 1:=(div_le_one hW).2 hHW
  linarith

/-- Actual (2.22) single-translation estimate, all integer N, with
uniform derivative bounds from the original phase. -/
theorem singleWavePacket_decay (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H K W y b:ℝ),
      8 ≤ H → H ≤ K → W=K^2/H → |ν| ≤ 2 →
      (∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 N → |iteratedDeriv j φ x| ≤ M) →
      b ≤ y → y ≤ b+W → ∀z:Plane,
      ‖singleWavePacket q hq φ hf ν H y z‖ ≤ C/H*(1+|z 1|/K^2)^N*
        tubeWeight W (deriv φ ν) b N z:=by
  obtain ⟨C₁,hC₁,hdec⟩:=compactOscAmplitude_inv_bound q hq hS (M:=4*Real.pi*M) (by positivity) N
  let C₀:=∫s,‖q s‖
  have hC₀:0 ≤ C₀:=integral_nonneg fun s=>norm_nonneg _
  let C:=3^N*max C₀ C₁
  refine ⟨C,by positivity,?_⟩
  intro φ hf ν H K W y b hH hHK hWdef hν hDer hylo hyhi z
  have hHp:0 < H:=by linarith
  have hK:0 < K:=hHp.trans_le hHK
  have hW:0 < W:=by rw [hWdef]; positivity
  have hHW:H ≤ W:=by rw [hWdef]; apply (le_div_iff₀ hHp).2; nlinarith [pow_le_pow_left₀ hHp.le hHK 2]
  let g:=scaledPhaseImag φ ν H
  let hg:=scaledPhaseImag_smooth hf ν H
  let A:=compactOscAmplitude q hq g hg (z 1/H^2)
  let u:ℝ:=(z 0+z 1*deriv φ ν-y)/H
  let r:ℝ:=|z 0+z 1*deriv φ ν-b|/W
  let T:=1+|z 1|/K^2
  have hr:0 ≤ r:=div_nonneg (abs_nonneg _) hW.le
  have hT:1 ≤ T:=by unfold T; have hh:=div_nonneg (abs_nonneg (z 1)) (sq_nonneg K); linarith
  have hdec':|u|^N*‖𝓕⁻ A u‖ ≤ C₁*(1+|z 1/H^2|)^N:=
    hdec g hg _ u (fun s hs=>scaledPhaseImag_re φ ν H s)
      (fun s hs j hj hjN=>scaledPhaseImag_derivative_bound hf hH hν hM hDer hs hj hjN)
  have htriv:‖𝓕⁻ A u‖ ≤ C₀:=compactOscAmplitude_inv_trivial q hq hS g hg _ u (fun s hs=>scaledPhaseImag_re φ ν H s)
  have he:‖singleWavePacket q hq φ hf ν H y z‖=H⁻¹*‖𝓕⁻ A u‖:=by
    unfold singleWavePacket
    simp [A,u,g,hg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hHp]
  have hh:‖𝓕⁻ A u‖*(1+r)^N ≤ C*T^N:=by
    by_cases hr':r ≤ 2
    · have hp:(1+r)^N ≤ (3:ℝ)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
      calc
        _ ≤ C₀*3^N:=mul_le_mul htriv hp (by positivity) hC₀
        _ ≤ C:=by unfold C; rw [mul_comm C₀]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ _:=by have hh:=one_le_pow₀ (n:=N) hT; nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ C by positivity)]
    · have hrr:2 ≤ r:=(lt_of_not_ge hr').le
      have hnear:|z 0+z 1*deriv φ ν-b| ≤ |z 0+z 1*deriv φ ν-y|+W:=by
        rw [show z 0+z 1*deriv φ ν-b=(z 0+z 1*deriv φ ν-y)+(y-b) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hylo)]; linarith)
      have hR:r*W=|z 0+z 1*deriv φ ν-b|:=by unfold r; field_simp
      have hU:|u| * H=|z 0+z 1*deriv φ ν-y|:=by unfold u; rw [abs_div,abs_of_pos hHp]; field_simp
      have hraw:(1+r)*W ≤ 3*|u| * H:=by
        have h:=mul_le_mul_of_nonneg_right hrr hW.le
        nlinarith only [h,hnear,hR,hU]
      have hbase:1+r ≤ 3*(H/W)*|u|:=by
        calc
          _ ≤ (3*|u| * H)/W:=(le_div_iff₀ hW).2 hraw
          _ = _:=by ring
      have hp:=pow_le_pow_left₀ (show 0 ≤ 1+r by positivity) hbase N
      rw [mul_pow,mul_pow] at hp
      have hd:=wavePacket_scale_numeric (t:=z 1) hW hHp hHW hK hWdef
      have hdp:=pow_le_pow_left₀ (show 0 ≤ (H/W)*(1+|z 1|/H^2) by positivity) hd N
      rw [mul_pow] at hdp
      rw [show |z 1/H^2|=|z 1|/H^2 by rw [abs_div,abs_of_pos (sq_pos_of_pos hHp)]] at hdec'
      calc
        _ ≤ ‖𝓕⁻ A u‖*(3^N*(H/W)^N*|u|^N):=mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ = (3^N*(H/W)^N)*(|u|^N*‖𝓕⁻ A u‖):=by ring
        _ ≤ (3^N*(H/W)^N)*(C₁*(1+|z 1|/H^2)^N):=mul_le_mul_of_nonneg_left hdec' (by positivity)
        _ = (3^N*C₁)*((H/W)^N*(1+|z 1|/H^2)^N):=by ring
        _ ≤ (3^N*max C₀ C₁)*T^N:=mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hdp
          (by positivity) (by positivity)
  rw [he,tubeWeight,mul_comm (deriv φ ν) (z 1)]
  change H⁻¹*‖𝓕⁻ A u‖ ≤ C/H*T^N*(1/(1+r)^N)
  have hpow:0 < (1+r)^N:=by positivity
  rw [mul_one_div,le_div_iff₀ hpow]
  rw [div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hHp.le)]

end
end R532.Decoupling
