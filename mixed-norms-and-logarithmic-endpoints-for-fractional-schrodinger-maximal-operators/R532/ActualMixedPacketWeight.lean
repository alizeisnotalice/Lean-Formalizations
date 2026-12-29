module
public import R532.ActualMixedPacketBasic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

def actualMixedWeight (s γ κ τ ξ:ℝ):ℝ:=
  (actualJapanese ξ)^(-s)/actualLogWeight γ κ τ ξ

theorem actualMixedWeight_continuous (s γ κ τ:ℝ):Continuous (actualMixedWeight s γ κ τ):=
  ((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous).div
    (actualLogWeight_smooth γ κ τ).continuous (fun x=>(actualLogWeight_pos _ _ _ _).ne')

theorem actualMixedWeight_pos (s γ κ τ ξ:ℝ):0<actualMixedWeight s γ κ τ ξ:=
  div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) _) (actualLogWeight_pos _ _ _ _)

theorem actualMixedWeight_annular_lower (s γ κ τ:ℝ):
    ∃c:ℝ,0<c∧∀N≥2,∀ξ∈Icc (N/2) (2*N),c*N^(-s)/actualLogWeight γ κ τ N≤actualMixedWeight s γ κ τ ξ:=by
  obtain ⟨C,hC,hPot⟩:=actualLogWeight_potter γ κ τ (ε:=1) zero_lt_one
  let c:ℝ:=min ((1/2:ℝ)^(-s)) (3^(-s))/(2*C)
  have hc:0<c:=div_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)) (by positivity)
  refine ⟨c,hc,fun N hN ξ hξ=>?_⟩
  have hN0:0<N:=by linarith
  have hN1:1≤N:=by linarith
  have hξ1:1≤ξ:=by linarith [hξ.1]
  have hξ0:0<ξ:=zero_lt_one.trans_le hξ1
  have hW0:=actualLogWeight_pos γ κ τ N
  have hW1:=actualLogWeight_pos γ κ τ ξ
  have hR:actualJapanese ξ≤ξ+1:=by
    unfold actualJapanese
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  have hJ:actualJapanese ξ/N∈Icc (1/2:ℝ) 3:=⟨(le_div_iff₀ hN0).2 (by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hξ.1.trans ((le_abs_self _).trans (actualJapanese_abs_le _))),
    (div_le_iff₀ hN0).2 (by linarith [hR,hξ.2])⟩
  have hPow:min ((1/2:ℝ)^(-s)) (3^(-s))≤(actualJapanese ξ/N)^(-s):=by
    rcases le_total 0 (-s) with h|h
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hJ.1 h)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (div_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) hN0) hJ.2 h)
  have hRat:actualLogWeight γ κ τ ξ/actualLogWeight γ κ τ N≤2*C:=by
    have H:=hPot ξ N hξ1 hN1
    simp only [Real.rpow_one] at H
    refine H.trans ?_
    have hMax:max (ξ/N) (N/ξ)≤2:=max_le ((div_le_iff₀ hN0).2 hξ.2) ((div_le_iff₀ hξ0).2 (by linarith [hξ.1]))
    exact (mul_le_mul_of_nonneg_left hMax hC.le).trans_eq (by ring)
  have hInv:1/(2*C)≤actualLogWeight γ κ τ N/actualLogWeight γ κ τ ξ:=by
    have H:= (div_le_iff₀ hW0).mp hRat
    apply (le_div_iff₀ hW1).2
    rw [one_div,←div_eq_inv_mul]
    exact (div_le_iff₀ (show 0<2*C by positivity)).2 (by linarith)
  have H:=mul_le_mul hPow hInv (one_div_nonneg.mpr (by positivity))
    (Real.rpow_nonneg (div_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) hN0.le) _)
  have hJ0:0<actualJapanese ξ:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  rw [Real.div_rpow hJ0.le hN0.le] at H
  unfold actualMixedWeight c
  have hFac:0<N^(-s)/actualLogWeight γ κ τ N:=div_pos (Real.rpow_pos_of_pos hN0 _) hW0
  have H':=mul_le_mul_of_nonneg_right H hFac.le
  refine (le_trans ?_ H').trans_eq ?_
  · ring_nf
    -- left and the lower product use the same positive factor
    rfl
  · field_simp [hW0.ne',hW1.ne',(Real.rpow_pos_of_pos hN0 (-s)).ne'] <;> ring

theorem actualMixedProfile_support (z:ℝ)(h:|z|≥1):actualMixedProfile z=0:=by
  rw [actualMixedProfile_apply]
  have H:actualMixedBump.normed volume z=0:=by
    by_contra hz
    have hs:z∈Function.support (actualMixedBump.normed volume):=hz
    rw [actualMixedBump.support_normed_eq] at hs
    change dist z 0<1 at hs
    rw [Real.dist_eq,sub_zero] at hs
    exact not_lt_of_ge h hs
  rw [H,Complex.ofReal_zero]

/-- The actual weighted multiplier of the physical modulated packet,
after the exact frequency-coordinate change. -/
theorem actualMixedPacket_evolution (α s γ κ τ t x N:ℝ){h:ℝ}(hh:0<h):
    actualEndpointMultiplier α s γ κ τ t x (actualMixedPacket N hh)=
      (∫z:ℝ,(actualMixedWeight s γ κ τ (N+z/h):ℂ)*
         Complex.exp (((x*(N+z/h)+t*|N+z/h|^α:ℝ):ℂ)*Complex.I)*actualMixedProfile z)/(2*(Real.pi:ℂ)):=by
  let F:=fun z:ℝ=>(actualMixedWeight s γ κ τ (N+z/h):ℂ)*
         Complex.exp (((x*(N+z/h)+t*|N+z/h|^α:ℝ):ℂ)*Complex.I)*actualMixedProfile z
  unfold actualEndpointMultiplier
  have he:(fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*
    actualEndpointFourier (actualMixedPacket N hh) ξ)=fun ξ=>(h:ℂ)*F (h*ξ-h*N):=by
    funext ξ
    rw [actualMixedPacket_fourier N hh]
    have hJ:N+(h*ξ-h*N)/h=ξ:=by field_simp [hh.ne'];ring
    have hZ:h*(ξ-N)=h*ξ-h*N:=by ring
    unfold F actualMixedWeight actualFractionalPhysicalRayIntegrand actualPhaseExp
    rw [hJ,hZ,one_mul]
    ring
  rw [he,integral_const_mul]
  have H:=actualMixedIntegral_affine F (a:=h) hh (-h*N)
  have H':(∫ξ:ℝ,F (h*ξ-h*N))=(h:ℂ)⁻¹*(∫z,F z):=by
    simpa only [sub_eq_add_neg,neg_mul] using H
  rw [H']
  change _=(∫z,F z)/(2*(Real.pi:ℂ))
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end
end R532
