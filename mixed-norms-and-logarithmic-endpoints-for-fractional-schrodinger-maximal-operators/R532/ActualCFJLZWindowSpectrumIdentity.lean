module
public import R532.ActualCFJLZWindowSpectrum

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem line_integral_shift {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F](f:ℝ→F)(b:ℝ):
    (∫x,f (x-b))=∫x,f x:=
  (measurePreserving_sub_right (volume:Measure ℝ) b).integral_comp (Homeomorph.subRight b).measurableEmbedding f

theorem line_integral_affine {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F](f:ℝ→F)(a b:ℝ):
    (∫x,f (a*(x-b)))=|a|⁻¹ • ∫x,f x:=by
  rw [line_integral_shift (fun x=>f (a*x)),Measure.integral_comp_mul_left,abs_inv]

theorem linePhase_add_left (a b t:ℝ):
    linePhase (a+b) t=linePhase a t*linePhase b t:=by
  unfold linePhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem linePhase_scale (a b k:ℝ)(hk:k ≠ 0):linePhase (k*a) (b/k)=linePhase a b:=by
  unfold linePhase
  congr 1
  push_cast
  have h:(k:ℂ) ≠ 0:=by exact_mod_cast hk
  field_simp

theorem window_spectral_slice (Ω:LinePacket){K:ℝ}(hK:0 < K)(v t:ℝ):
    (∫σ:ℝ,linePhase σ t*(↑(K^2):ℂ)*𝓕 Ω (K^2*(σ-v)))=
      linePhase v t*Ω (t/K^2):=by
  have he(σ:ℝ):linePhase σ t=linePhase v t*linePhase (K^2*(σ-v)) (t/K^2):=by
    rw [linePhase_scale _ _ _ (pow_ne_zero _ hK.ne'),←linePhase_add_left,show v+(σ-v)=σ by ring]
  have hh:(fun σ:ℝ=>linePhase σ t*↑(K^2)*𝓕 Ω (K^2*(σ-v)))=
    fun σ=>(linePhase v t*↑(K^2))*(linePhase (K^2*(σ-v)) (t/K^2)*𝓕 Ω (K^2*(σ-v))):=by
      funext σ
      rw [he σ]; ring
  rw [hh,integral_const_mul,line_integral_affine (fun s=>linePhase s (t/K^2)*𝓕 Ω s)]
  rw [←lineFourierInv_integral,FourierTransform.fourierInv_fourier_eq,abs_of_pos (sq_pos_of_pos hK)]
  simp [Complex.real_smul]
  have hk:(K:ℂ)≠0:=by exact_mod_cast hK.ne'
  field_simp [hk]

theorem originalSinglePhysical_apply (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y R:ℝ)(hH:8 ≤ H)(hK:0 < K)(hν:|ν| ≤ 2)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)(z:Plane):
    originalSinglePhysical q Ω φ hf ν H K y R (by linarith) hK hS hΩ z=
      Ω (z 1/K^2)*originalSingleWavePacket q φ ν H y z:=by
  have hHp:0 < H:=by linarith
  let F:=originalSingleSpectral q Ω φ hf ν H K y R hHp hK hS hΩ
  have hi:Integrable (fun ξ:Plane=>planePhase ξ z*F ξ) volume:=
    F.integrable.bdd_mul (c:=1) (by unfold planePhase; fun_prop) (ae_of_all _ fun ξ=>by simp)
  have hF(ξ:Plane):F ξ=originalSingleSpectralRaw q Ω φ ν H K y ξ:=rfl
  change 𝓕⁻ F z=_
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  have he:(fun ξ:Plane=>Complex.exp ((↑(2*Real.pi*inner ℝ ξ z):ℂ)*Complex.I) • F ξ)=
      fun ξ=>planePhase ξ z*F ξ:=by funext ξ; rfl
  rw [he,plane_integral_prod _ hi]
  simp only [hF,originalSingleSpectralRaw,planePair_zero,planePair_one]
  have hp(u v:ℝ):planePhase (planePair u v) z=linePhase u (z 0)*linePhase v (z 1):=by
    unfold planePhase linePhase
    rw [plane_inner,←Complex.exp_add]
    simp only [planePair_zero,planePair_one]
    congr 1
    push_cast
    ring
  simp_rw [hp]
  have eqinner(u:ℝ):
      (∫v:ℝ,linePhase u (z 0)*linePhase v (z 1)*((↑(K^2):ℂ)*q (H*(twoPi*u-ν))*
        Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I)*𝓕 Ω (K^2*(v-cyclePhase φ u))))=
        (linePhase u (z 0)*q (H*(twoPi*u-ν))*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I))*
        (linePhase (cyclePhase φ u) (z 1)*Ω (z 1/K^2)):=by
    rw [←window_spectral_slice Ω hK (cyclePhase φ u) (z 1),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  simp_rw [eqinner]
  rw [show (fun u:ℝ=>(linePhase u (z 0)*q (H*(twoPi*u-ν))*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I))*
          (linePhase (cyclePhase φ u) (z 1)*Ω (z 1/K^2)))=
      fun u=>Ω (z 1/K^2)*(linePhase u (z 0)*q (H*(twoPi*u-ν))*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I)*linePhase (cyclePhase φ u) (z 1))
      by funext u; ring,integral_const_mul]
  congr 1
  let G:=fun s:ℝ=>Complex.exp ((↑((z 0-y)*(ν+s/H)+z 1*φ (ν+s/H)):ℂ)*Complex.I)*q s
  have hG(u:ℝ):linePhase u (z 0)*q (H*(twoPi*u-ν))*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I)*linePhase (cyclePhase φ u) (z 1)=
      G ((H*twoPi)*(u-ν/twoPi)):=by
    have hs:(H*twoPi)*(u-ν/twoPi)=H*(twoPi*u-ν):=by field_simp [twoPi_pos.ne']
    have ht:ν+(H*(twoPi*u-ν))/H=twoPi*u:=by field_simp [hHp.ne']; ring
    unfold G
    rw [hs,ht]
    by_cases hq:q (H*(twoPi*u-ν))=0
    · simp [hq]
    · have hh:=hS hq
      have hh':|H*(twoPi*u-ν)|≤2:=abs_le.mpr hh
      have hdist:|twoPi*u-ν|≤2/H:=by
        rw [abs_mul,abs_of_pos hHp] at hh'
        exact (le_div_iff₀ hHp).2 (by linarith)
      have hsmall:|twoPi*u|<5/2:=by
        rw [show twoPi*u=twoPi*u-ν+ν by ring]
        exact (abs_add_le _ _).trans_lt (by have hh:2/H≤1/4:=(div_le_iff₀ hHp).2 (by linarith); linarith)
      rw [cyclePhase,(phaseExtension_eq_nhds φ hsmall).eq_of_nhds]
      rw [show linePhase u (z 0)*q (H*(twoPi*u-ν))*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I)*linePhase (φ (twoPi*u)/twoPi) (z 1)=
        (linePhase u (z 0)*Complex.exp ((↑(-y*twoPi*u):ℂ)*Complex.I)*linePhase (φ (twoPi*u)/twoPi) (z 1))*q (H*(twoPi*u-ν)) by ring]
      unfold linePhase
      rw [←Complex.exp_add,←Complex.exp_add]
      congr 2
      push_cast
      unfold twoPi
      field_simp [Real.pi_pos.ne']
      push_cast
      ring
  simp_rw [hG]
  rw [line_integral_affine G (H*twoPi) (ν/twoPi),abs_of_pos (mul_pos hHp twoPi_pos)]
  unfold originalSingleWavePacket
  simp [G,Complex.real_smul,mul_comm H twoPi]

end
end R532.Decoupling
