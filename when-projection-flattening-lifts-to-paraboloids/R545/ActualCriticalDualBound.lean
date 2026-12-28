module
public import R545.ActualCriticalDensityPairing
public import R545.ActualCriticalBandEnergy

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

theorem actual_graph_test_power_integrable {d:ℕ}{R A r:ℝ}(hA:0≤A)(hr:0<r)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0):
    Integrable (fun p=>‖G p‖^r) (volume.prod volume) := by
  let W:=fun p:EVec d×ℝ=>((‖G p‖^r:ℝ):ℂ)
  have hW:=actual_box_test_integrable (Real.rpow_nonneg hA r) W
    (Complex.continuous_ofReal.measurable.comp (hG.norm.pow_const r))
    (fun p=>by dsimp[W];rw[Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)];exact Real.rpow_le_rpow (norm_nonneg _) (hB p) hr.le)
    (fun p hp=>by dsimp[W];rw[hSupp p hp,norm_zero,Real.zero_rpow hr.ne'];rfl)
  exact hW.norm.congr (Eventually.of_forall fun p=>Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r))

theorem criticalGaussianWeight_half_sq {d:ℕ}(L:ℝ)(x:EVec d):
    (criticalGaussianWeight (1/L^2) x)^2=criticalGaussianWeight (2/L^2) x := by
  unfold criticalGaussianWeight
  rw[pow_two,←Real.exp_add]
  congr 1
  ring

theorem actual_critical_compensated_square {d:ℕ}{L:ℝ}(hL:1≤L)
    (f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (hI:Integrable (fun x=>f x^2))
    (hSupp:∀ᵐx∂volume,x∉closedBall 0 (2*L)→f x=0):
    Integrable (fun x=>(f x / criticalGaussianWeight (1/L^2) x)^2) ∧
      (∫x,(f x / criticalGaussianWeight (1/L^2) x)^2) ≤ Real.exp (8*Real.pi)*(∫x,f x^2) := by
  have hp:0<L:=by linarith
  have hM:Measurable (fun x:EVec d=>criticalGaussianWeight (1/L^2) x):=by unfold criticalGaussianWeight;fun_prop
  have hDom:∀ᵐx∂volume,(f x / criticalGaussianWeight (1/L^2) x)^2 ≤ Real.exp (8*Real.pi)*f x^2:=by
    filter_upwards [hSupp] with x hs
    by_cases hx:x∈closedBall 0 (2*L)
    · have hxN:‖x‖≤2*L:=by simpa[mem_closedBall,dist_zero_right] using hx
      have hSq:‖x‖^2≤4*L^2:= (pow_le_pow_left₀ (norm_nonneg _) hxN 2).trans_eq (by ring)
      have hE:Real.pi*(1/L^2)*‖x‖^2 ≤ 4*Real.pi := by
        have H:‖x‖^2/L^2≤4:=(div_le_iff₀ (by positivity)).2 (by exact hSq)
        calc
          _=Real.pi*(‖x‖^2/L^2):=by ring
          _≤_:=by nlinarith [mul_le_mul_of_nonneg_left H Real.pi_pos.le]
      have hW:Real.exp (-4*Real.pi)≤criticalGaussianWeight (1/L^2) x:=by
        unfold criticalGaussianWeight
        apply Real.exp_le_exp.mpr
        linarith
      have hInv:(criticalGaussianWeight (1/L^2) x)⁻¹≤Real.exp (4*Real.pi):=by
        have H:=inv_anti₀ (Real.exp_pos _) hW
        rw[←Real.exp_neg,show -(-4*Real.pi)=4*Real.pi by ring] at H
        exact H
      rw [div_eq_mul_inv,mul_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (criticalGaussianWeight_pos _ _).le) hInv 2) (sq_nonneg _)).trans_eq ?_
      rw [show Real.exp (4*Real.pi)^2=Real.exp (8*Real.pi) by rw[pow_two,←Real.exp_add];congr 1;ring]
      ring
    · rw[hs hx,zero_div,zero_pow (by norm_num:2≠0),mul_zero]
  have hF:Integrable (fun x=>(f x / criticalGaussianWeight (1/L^2) x)^2):=by
    apply (hI.const_mul (Real.exp (8*Real.pi))).mono ((hf.div hM).pow_const 2).aestronglyMeasurable
    filter_upwards [hDom] with x hx
    simpa [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity:0≤Real.exp (8*Real.pi)*f x^2)] using hx
  refine ⟨hF,(integral_mono_ae hF (hI.const_mul _) hDom).trans_eq ?_⟩
  rw [integral_const_mul]

theorem actual_critical_dual_cauchy {d:ℕ}{R L A:ℝ}(hL:1≤L)(hA:0≤A)
    (f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(hI:Integrable f)
    (hI2:Integrable (fun x=>f x^2))
    (hSupp:∀ᵐx∂volume,x∉closedBall 0 (2*L)→f x=0)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hGS:∀p∉graphFrequencyBox d R,G p=0):
    ‖∫p,densityGraphFourier f p*conj (G p) ∂volume.prod volume‖ ≤
      Real.exp (4*Real.pi)*Real.sqrt (∫x,f x^2)*
        Real.sqrt (∫x,criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2) := by
  let W:=fun x:EVec d=>criticalGaussianWeight (1/L^2) x
  let U:=fun x=>f x/W x
  let V:=fun x=>W x*‖actualExtensionTest G x‖
  have hW:Measurable W:=by dsimp[W];unfold criticalGaussianWeight;fun_prop
  have hU:Measurable U:=hf.div hW
  have hV:Measurable V:=hW.mul (actual_extension_test_measurable G hG).norm
  have hU0:∀x,0≤U x:=fun x=>div_nonneg (h0 _) (criticalGaussianWeight_pos _ _).le
  have hV0:∀x,0≤V x:=fun x=>mul_nonneg (criticalGaussianWeight_pos _ _).le (norm_nonneg _)
  obtain ⟨hU2,hBound⟩:=actual_critical_compensated_square hL f hf h0 hI2 hSupp
  have hEq:∀x,(V x)^2=criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2:=by
    intro x;unfold V W;rw[mul_pow,criticalGaussianWeight_half_sq]
  have hIweight:=actual_extension_test_weighted_integrable hA (by positivity:0<2/L^2) G hG hB hGS
  have hV2:Integrable (fun x=>V x^2):=hIweight.congr (Eventually.of_forall fun x=>(hEq x).symm)
  have hUlp:MemLp U 2 volume:=by
    apply (integrable_norm_rpow_iff hU.aestronglyMeasurable (p:=2) (by norm_num) (by simp)).1
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_of_nonneg (hU0 _)] using hU2
  have hVlp:MemLp V 2 volume:=by
    apply (integrable_norm_rpow_iff hV.aestronglyMeasurable (p:=2) (by norm_num) (by simp)).1
    simpa [Real.rpow_two,Real.norm_of_nonneg (hV0 _)] using hV2
  have hH:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume)
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall hU0) (Eventually.of_forall hV0) (by simpa using hUlp) (by simpa using hVlp)
  rw [densityGraphFourier_dual_pairing hA f hf h0 hI G hG hB hGS]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul,Complex.norm_of_nonneg (h0 _),Complex.norm_conj]
  have hUV: (fun x=>U x*V x)=(fun x=>f x*‖actualExtensionTest G x‖) := by
    funext x
    dsimp [U,V]
    have hWx:W x≠0:=(criticalGaussianWeight_pos (1/L^2) x).ne'
    field_simp [hWx] <;> ring
  rw [←hUV]
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hH
  rw [show (fun x=>V x^2)=(fun x=>criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2) from funext hEq] at hH
  refine hH.trans ?_
  have hRoot:=Real.sqrt_le_sqrt hBound
  rw [Real.sqrt_mul (Real.exp_pos _).le,←Real.exp_half] at hRoot
  rw [show (8*Real.pi)/2=4*Real.pi by ring] at hRoot
  exact mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg _)

end
end R545.Actual
