module
public import R532.ActualCFJLZLocalPhaseExtension

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology

structure ActualCFJLZPhaseClass (C:ℕ → ℝ)(c:ℝ)(φ:ℝ → ℝ):Prop where
  smooth:ContDiffOn ℝ ∞ φ phaseDomain
  bounds:∀j x,x ∈ phaseDomain → |iteratedDeriv j φ x| ≤ C j
  nondegenerate:∀x ∈ phaseDomain,c ≤ |iteratedDeriv 2 φ x|

theorem scaled_phase_inside_original {ν S s:ℝ}(hS:8 ≤ S)(hν:|ν| ≤ 2)(hs:|s|<3):
    |ν+s/S|<5/2:=by
  have hS0:0<S:=by linarith
  calc
    _ ≤ |ν|+|s/S|:=abs_add_le _ _
    _ ≤ 2+3/8:=by rw [abs_div,abs_of_pos hS0];gcongr
    _<_:=by norm_num

theorem scaled_phase_high_exact {φ:ℝ → ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {ν S s:ℝ}(hS:8 ≤ S)(hν:|ν| ≤ 2)(hs:|s|<3)(n:ℕ)(hn:2 ≤ n):
    iteratedDeriv n (scaledPhaseReal φ ν S) s=S^2*(S⁻¹)^n*iteratedDeriv n φ (ν+s/S):=by
  rw [scaledPhaseReal_high φ hf (by linarith) n hn,
    (phaseExtension_eq_nhds φ (scaled_phase_inside_original hS hν hs)).iteratedDeriv_eq]

theorem scaled_phase_first_exact {φ:ℝ → ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {ν S s:ℝ}(hS:8 ≤ S)(hν:|ν| ≤ 2)(hs:|s|<3):
    deriv (scaledPhaseReal φ ν S) s=S*(deriv φ (ν+s/S)-deriv φ ν):=by
  rw [scaledPhaseReal_deriv φ hf (by linarith),
    (phaseExtension_eq_nhds φ (scaled_phase_inside_original hS hν hs)).deriv_eq,
    (phaseExtension_eq_nhds φ (hν.trans_lt (by norm_num))).deriv_eq]

theorem phase_taylor_second_half {φ:ℝ→ℝ}{M:ℝ}(hM:0 ≤ M)(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M){a b:ℝ}(ha:a∈phaseDomain)(hb:b∈phaseDomain):
    |φ b-φ a-deriv φ a*(b-a)| ≤ M*|b-a|^2/2:=by
  by_cases h:a=b
  · subst b; simp
  obtain ⟨z,hz,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) h
    ((hf.of_le (by norm_num)).mono (phaseDomain_uIcc ha hb))
  rw [phase_taylorWithin_one hf ha h] at he
  have hz':z∈phaseDomain:=phaseDomain_uIcc ha hb (uIoo_subset_uIcc_self hz)
  rw [show φ b-φ a-deriv φ a*(b-a)=φ b-(φ a+deriv φ a*(b-a)) by ring,he,abs_div,abs_mul,abs_pow]
  norm_num
  have hh:=mul_le_mul_of_nonneg_right (h₂ z hz') (sq_nonneg |b-a|)
  rw [sq_abs] at hh
  nlinarith [mul_nonneg hM (sq_nonneg (b-a))]


/-- The actual phase family from Proposition 2.2 is invariant under
the rescaling, on the genuine domain, with unchanged curvature lower
and unchanged stipulated bounds C₀,C₁,C₂,... . -/
theorem scaled_phase_class {C:ℕ → ℝ}{c:ℝ}{φ:ℝ → ℝ}(hφ:ActualCFJLZPhaseClass C c φ)
    (hC:∀j,0 ≤ C j)(hC₀:9*C 2/2 ≤ C 0)(hC₁:3*C 2 ≤ C 1)
    {ν S:ℝ}(hS:8 ≤ S)(hν:|ν| ≤ 2):
    ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=by
  have hS0:0<S:=by linarith
  have hSmooth:=scaledPhaseReal_smooth hφ.smooth ν S
  refine ⟨hSmooth.contDiffOn,?_,?_⟩
  · intro j x hx
    have hx':|x|<3:=abs_lt.mpr hx
    have hInside:ν+x/S ∈ phaseDomain:=abs_lt.mp ((scaled_phase_inside_original hS hν hx').trans (by norm_num))
    have hνIn:ν ∈ phaseDomain:=abs_lt.mp (hν.trans_lt (by norm_num))
    rcases j with _|j
    · rw [iteratedDeriv_zero]
      rw [scaledPhaseReal_value_eq φ hS hν hx'.le,abs_mul,abs_of_nonneg (sq_nonneg S)]
      have H:=phase_taylor_second_half (hC 2) (hφ.smooth.of_le (by simp)) (hφ.bounds 2) hνIn hInside
      have H':ν+x/S-ν=x/S:=by ring
      rw [H',show deriv φ ν*(x/S)=deriv φ ν*x/S by ring,abs_div,abs_of_pos hS0] at H
      calc
        _ ≤ S^2*(C 2*(|x|/S)^2/2):=mul_le_mul_of_nonneg_left H (sq_nonneg _)
        _=C 2*|x|^2/2:=by field_simp [hS0.ne']
        _ ≤ 9*C 2/2:=by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx'.le 2) (hC 2)]
        _ ≤ _:=hC₀
    · by_cases hj:j=0
      · subst j
        rw [iteratedDeriv_one,scaled_phase_first_exact hφ.smooth hS hν hx',abs_mul,abs_of_pos hS0]
        have H:=phase_slope_lipschitz (hφ.smooth.of_le (by simp)) (hφ.bounds 2) hνIn hInside
        rw [show ν+x/S-ν=x/S by ring,abs_div,abs_of_pos hS0] at H
        calc
          _ ≤ S*(C 2*(|x|/S)):=mul_le_mul_of_nonneg_left H hS0.le
          _=C 2*|x|:=by field_simp [hS0.ne']
          _ ≤ 3*C 2:=by nlinarith only [mul_le_mul_of_nonneg_left hx'.le (hC 2)]
          _ ≤ _:=hC₁
      · have hj':2 ≤ j+1:=by omega
        rw [scaled_phase_high_exact hφ.smooth hS hν hx' _ hj',abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hS0.le) _))]
        have hCoef:S^2*(S⁻¹)^(j+1) ≤ 1:=by
          have H: (S⁻¹)^(j+1) ≤ (S⁻¹)^2:=by
            have HH:=Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hS0) (inv_le_one_of_one_le₀ (by linarith:1≤S)) (show (2:ℝ)≤(j+1:ℕ) by exact_mod_cast hj')
            rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast] at HH;exact HH
          have h:=mul_le_mul_of_nonneg_left H (sq_nonneg S)
          rwa [←mul_pow,mul_inv_cancel₀ hS0.ne',one_pow] at h
        calc
          _ ≤ (S^2*(S⁻¹)^(j+1))*C (j+1):=mul_le_mul_of_nonneg_left (hφ.bounds _ _ hInside) (by positivity)
          _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right hCoef (hC (j+1))
  · intro x hx
    have hx':|x|<3:=abs_lt.mpr hx
    have H:ν+x/S ∈ phaseDomain:=abs_lt.mp ((scaled_phase_inside_original hS hν hx').trans (by norm_num))
    rw [scaled_phase_high_exact hφ.smooth hS hν hx' 2 le_rfl,←mul_pow,mul_inv_cancel₀ hS0.ne',one_pow,one_mul]
    exact hφ.nondegenerate _ H

theorem actualScaledPhase_matches_extension (φ:ℝ → ℝ){ν S:ℝ}(hS:8 ≤ S)(hν:|ν| ≤ 2)
    {h:ℝ → ℂ}(hSup:∀ξ,ξ∉Icc (-1:ℝ) 1 → h ξ=0)(m:ℝ → ℂ)(z:Plane):
    actualPhaseEvolution (actualScaledPhase φ ν S) h m z=actualPhaseEvolution (scaledPhaseReal φ ν S) h m z:=by
  unfold actualPhaseEvolution
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ:ξ ∈ Icc (-1:ℝ) 1
  · have H:|ξ| ≤ 3:=(abs_le.mpr hξ).trans (by norm_num)
    unfold physicalPhaseDensity
    rw [show scaledPhaseReal φ ν S ξ=actualScaledPhase φ ν S ξ from scaledPhaseReal_value_eq φ hS hν H]
  · simp [physicalPhaseDensity,hSup ξ hξ]

end R532.CFJLZSelection
