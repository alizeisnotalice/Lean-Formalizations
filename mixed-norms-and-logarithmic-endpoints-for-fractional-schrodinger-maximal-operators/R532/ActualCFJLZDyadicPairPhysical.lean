module
public import R532.ActualCFJLZPairEnergy

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff Interval
set_option maxHeartbeats 1000000

theorem scaled_test_dyadic_terminal (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    {a b ν S C ε P:ℝ}(hab:a<b)(hS:0<S)(hC:0 ≤ C)(hε:0<ε)(hP:0 ≤ P)(z:Plane)
    (hMax:∀c d,a ≤ c → c ≤ d → d ≤ b → physicalIntervalAmplitude φ h z c d ≤ C*(d-c)^ε*P/(b-a)^ε)
    (m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(hInt:Integrable (deriv m)){D:ℝ}(hD:0 ≤ D)
    (hSup:∀x,‖m x‖ ≤ D)(hVar:(∫x,‖deriv m x‖) ≤ D):
    ‖actualPhaseEvolution (actualScaledPhase φ ν S) (actualScaledFrequency h a b ν S) m
      (projectionMap (deriv φ ν) S z)‖ ≤ 5*D*C*P:=by
  rw [actualScaledFrequency_evolution φ h a b ν hS z m,norm_mul,Complex.norm_exp]
  have he:(-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))).re=0:=by simp [Complex.mul_re]
  rw [he,Real.exp_zero,one_mul]
  let m':=fun ξ=>m (S*(ξ-ν))
  let f:=physicalPhaseDensity φ h z
  have hm':ContDiff ℝ 1 m':=hm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hVar':(∫ξ in a..b,‖deriv m' ξ‖) ≤ D:=by
    have H:=affine_test_variation m hm hInt ν hS
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_le_integral H.1.norm (ae_of_all _ fun _=>norm_nonneg _)).trans (H.2.le.trans hVar)
  have hPrim:∀x ∈ Icc a b,‖∫t in a..x,f t‖ ≤ C*P:=by
    intro x hx
    rw [intervalIntegral.integral_of_le hx.1,←integral_Ico_eq_integral_Ioc]
    change physicalIntervalAmplitude φ h z a x ≤ _
    have H:=hMax a x le_rfl hx.1 hx.2
    calc
      _ ≤ C*(x-a)^ε*P/(b-a)^ε:=H
      _ ≤ C*(b-a)^ε*P/(b-a)^ε:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (by linarith [hx.2]) hε.le) hC) hP)
        (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
      _=_:=by field_simp [ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hab) ε)]
  have H:=stieltjes_complex_with_boundary hab.le (mul_nonneg hC hP) f m'
    (physicalPhaseIntervalIntegrable φ h hφ hh hLp z a b) hm' hPrim
  change ‖∫ξ in Ico a b,m' ξ*f ξ‖ ≤ _
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hab.le]
  apply H.trans
  have hCoef:‖m' b‖+4*(∫ξ in a..b,‖deriv m' ξ‖) ≤ 5*D:=by linarith only [hSup (S*(b-ν)),hVar']
  exact (mul_le_mul_of_nonneg_right hCoef (mul_nonneg hC hP)).trans_eq (by ring)

theorem actual_scaled_toLp_support {g:ℝ → ℂ}(hg:MemLp g 2 volume)
    (hSup:Function.support g⊆Icc (-(1/2):ℝ) (1/2)):
    ∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨(hg.toLp g:FrequencyL2) ξ=0:=by
  filter_upwards [hg.coeFn_toLp] with ξ he
  by_cases H:ξ ∈ Icc (-(1/2):ℝ) (1/2)
  · exact Or.inl H
  · exact Or.inr (by rw [he];by_contra! H';exact H (hSup H'))

/-- Exact physical selected dyadic piece receiver, now including the
true frequency-to-L² reification, scaled phase class, and terminal
S=K case. No independent choice of source or of the maximizing J. -/
theorem actual_dyadic_pair_energy (a D γ b e Cd Cb:ℝ)
    (ha:1<a)(hD:0 ≤ D)(hγ:0<γ)(hγ':γ<79)(hb:0<b)(he:0<e)(hCd:0 ≤ Cd)(hCb:0 ≤ Cb)
    (Cphase Ctest:ℕ → ℝ)(c:ℝ)(hCphase:∀j,0 ≤ Cphase j)(hCtest:∀j,0 ≤ Ctest j)
    (hC₀:9*Cphase 2/2 ≤ Cphase 0)(hC₁:3*Cphase 2 ≤ Cphase 1)
    (hBroad:ActualBroadBound a D γ b Cb Cphase Ctest c):
    ∃C:ℝ,0 ≤ C∧∀ᶠK:ℝ in atTop,∀(μ:Measure Plane)[IsFiniteMeasure μ]
      (E R:Set Plane)(hE:MeasurableSet E)(hR:MeasurableSet R)(hRE:R⊆E)
      (φ:ℝ → ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
      (h:ℝ → ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hNorm:(∫ξ,‖h ξ‖^2) ≤ 1)
      (p q:ℝ)(hpq:p<q)(ν:ℝ)(hν:ν=(p+q)/2)(hνb:|ν| ≤ 2)
      (S k R₀ B₁ B₂:ℝ)(hS:S=min (1/(q-p)) K)(hS8:8 ≤ S)(hk:k=K/S)(hB₁:0<B₁)(hB₂:0 ≤ B₂)
      (hRet:∀z ∈ R,(∀r,1 ≤ r → r ≤ 2*k^2 → (μ.restrict E).real (projectionBox (deriv φ ν) S r z) ≤ 2*B₁*r)∧
         (μ.restrict E).real (projectionBox (deriv φ ν) S (2*k^2) z) ≤ B₂)
      (hBound:∀z ∈ R,|(projectionMap (deriv φ ν) S z).1| ≤ R₀∧|(projectionMap (deriv φ ν) S z).2| ≤ k^2)
      (hLow:∀z ∈ R,K^(-21:ℝ) ≤ physicalIntervalAmplitude φ h z p q)
      (hMax:∀z ∈ R,∀p' q',p ≤ p' → p' ≤ q' → q' ≤ q → physicalIntervalAmplitude φ h z p' q' ≤ 
        Cd*(q'-p')^(4*γ)*physicalIntervalAmplitude φ h z p q/(q-p)^(4*γ)),
      (∫z in R,(physicalIntervalAmplitude φ h z p q)^2 ∂μ) ≤ 
        C*K^e*k^D*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)*S⁻¹*(∫ξ in Ico p q,‖h ξ‖^2):=by
  let Craw:=5*Ctest 0*Cd
  have hCraw:0 ≤ Craw:=by unfold Craw;positivity [hCtest 0]
  obtain ⟨C,hC,hEvent⟩:=actual_selected_pair_energy a D γ b e Craw Cb ha hD hγ hγ' hb he hCraw hCb Cphase Ctest c hCphase hCtest hBroad
  refine ⟨C,hC,?_⟩
  filter_upwards [hEvent,eventually_ge_atTop (1:ℝ)] with K hEvent hK μ _ E R hE hR hRE φ hφM hφ h hh hLp hNorm p q hpq ν hν hνb S k R₀ B₁ B₂ hS hS8 hk hB₁ hB₂ hRet hBound hLow hMax
  have hS0:0<S:=by linarith
  have hk1:1 ≤ k:=by rw [hk];exact (le_div_iff₀ hS0).mpr (by rw [hS,one_mul];exact min_le_right _ _)
  have hkK:k ≤ K:=by rw [hk];exact div_le_self (by linarith) (by linarith)
  have hSw:S*(q-p) ≤ 1:=by
    have hh:=mul_le_mul_of_nonneg_right (show S ≤ 1/(q-p) by rw [hS];exact min_le_left _ _) (sub_nonneg.mpr hpq.le)
    rwa [one_div,inv_mul_cancel₀ (sub_pos.mpr hpq).ne'] at hh
  let g:=actualScaledFrequency h p q ν S
  have hg:=actualScaledFrequency_memLp h hh hLp p q ν hS0
  let G:FrequencyL2:=hg.toLp g
  have hSup:=actualScaledFrequency_support h hS0 hν hSw
  have hGS:=actual_scaled_toLp_support hg hSup
  have hEn:‖G‖^2=S⁻¹*(∫ξ in Ico p q,‖h ξ‖^2):=by
    rw [frequencyL2_toLp_energy g hg,actualScaledFrequency_energy h p q ν hS0]
  have hInt:=hLp.integrable_norm_pow (by decide:2≠0)
  have hN:‖G‖ ≤ 1:=by
    have H:=setIntegral_le_integral (s:=Ico p q) hInt (ae_of_all _ fun _=>sq_nonneg _)
    have HH:=mul_le_mul_of_nonneg_left (H.trans hNorm) (inv_nonneg.mpr hS0.le)
    rw [mul_one] at HH
    have hInv:S⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith)
    have hsq:‖G‖^2 ≤ 1:=hEn.le.trans (HH.trans hInv)
    nlinarith [norm_nonneg G]
  let Φ:=scaledPhaseReal φ ν S
  have hΦS:ContDiff ℝ ∞ Φ:=scaledPhaseReal_smooth hφ.smooth ν S
  have hΦClass:=scaled_phase_class hφ hCphase hC₀ hC₁ hS8 hνb
  have hEq (m:ℝ → ℂ)(z:Plane):actualPhaseEvolution Φ G m z=actualPhaseEvolution (actualScaledPhase φ ν S) g m z:=by
    rw [actualPhaseEvolution_congr Φ m z hg.coeFn_toLp]
    symm
    apply actualScaledPhase_matches_extension φ hS8 hνb _ m z
    intro ξ hx
    by_contra! HH
    exact hx (Icc_subset_Icc (by norm_num) (by norm_num) (hSup HH))
  have hAmp:∀z,‖actualPhaseEvolution Φ G (fun _=>1) (projectionMap (deriv φ ν) S z)‖=physicalIntervalAmplitude φ h z p q:=by
    intro z
    rw [hEq,actualScaledFrequency_amplitude φ h p q ν hS0 z]
  have hRaw:∀z ∈ R,∀m r,ActualBroadTest k b Ctest m r → 
      ‖actualPhaseEvolution Φ G m (projectionMap (deriv φ ν) S z)‖ ≤ 
        Craw*r^(4*γ)*‖actualPhaseEvolution Φ G (fun _=>1) (projectionMap (deriv φ ν) S z)‖:=by
    intro z hz m r hm
    have hDtest:∀x,‖m x‖ ≤ Ctest 0:=fun x=>by simpa using hm.derivativeSup 0 x
    have hVar:=hm.derivativeL1 0
    rw [iteratedDeriv_one,pow_zero,mul_one] at hVar
    have hP:0 ≤ physicalIntervalAmplitude φ h z p q:=norm_nonneg _
    rw [hEq,hAmp]
    rcases le_total K (1/(q-p)) with hSmall|hLarge
    · have hS':S=K:=hS.trans (min_eq_right hSmall)
      have hk':k=1:=by rw [hk,hS',div_self (by linarith:K≠0)]
      have hr':r=1:=by
        have h₁:=hm.scaleLower
        have h₂:=hm.scaleUpper
        rw [hk'] at h₁ h₂
        simp only [inv_one,Real.one_rpow] at h₁ h₂
        exact le_antisymm h₂ h₁
      have H:=scaled_test_dyadic_terminal φ h hφM hh hLp (ν:=ν) hpq hS0 hCd (by positivity:0<4*γ) hP z
        (hMax z hz) m (hm.smooth.of_le (by simp)) hVar.1 (hCtest 0) hDtest hVar.2
      simpa [hr',Craw] using H
    · have hS':S=1/(q-p):=hS.trans (min_eq_left hLarge)
      have hw:S*(q-p)=1:=by rw [hS',one_div,inv_mul_cancel₀ (sub_pos.mpr hpq).ne']
      obtain ⟨a₀,hsupp⟩:=hm.support
      have hr:0<r:=(inv_pos.mpr (by linarith:0<k)).trans_le hm.scaleLower
      have H:=scaled_test_from_dyadic_comparison φ h hφM hh hLp (ν:=ν) hpq hS0 hw hCd (by positivity:0<4*γ) hP z
        (hMax z hz) m (hm.smooth.of_le (by simp)) hVar.1 hr (hCtest 0) hDtest hVar.2 hsupp
      exact H
  have H:=hEvent μ E R hE hR hRE (deriv φ ν) S k R₀ B₁ B₂ hS0 hk1 hkK hB₁ hB₂ hRet hBound Φ hΦS hΦClass G hN hGS
    (fun z hz=>by rw [hAmp];exact hLow z hz) hRaw
  rw [hEn] at H
  simp_rw [hAmp] at H
  exact H.trans_eq (by ring)

end R532.CFJLZSelection
