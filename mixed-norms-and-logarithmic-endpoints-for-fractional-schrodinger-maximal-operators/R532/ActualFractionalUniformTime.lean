module
public import R532.ActualFractionalSymmetric

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Every moving sequence N(L)≥L converging is enough to recover
uniformity over the entire true range N≥L, by the same bad choices. -/
theorem actualUniformAlongRays (f:ℝ→ℝ→ℂ)(z:ℂ)
    (h:∀N:ℝ→ℝ,(∀L≥1,1≤N L)→Tendsto N atTop atTop→
      Tendsto (fun L=>f L (N L)) atTop (𝓝 z)):
    ∀e>0,∃A:ℝ,1≤A∧∀L≥A,∀N≥L,dist (f L N) z<e:=by
  intro e he
  classical
  let N:ℝ→ℝ:=fun L=>if hBad:∃n:ℝ,L≤n∧e≤dist (f L n) z then Classical.choose hBad else max 1 L
  have hN(L:ℝ):L≤N L:=by
    unfold N
    split_ifs with hBad
    · exact (Classical.choose_spec hBad).1
    · exact le_max_right _ _
  have hN1:∀L≥1,1≤N L:=fun L hL=>hL.trans (hN L)
  have hNinf:Tendsto N atTop atTop:=tendsto_atTop_mono hN tendsto_id
  obtain ⟨A,hA⟩:=Metric.tendsto_atTop.mp (h N hN1 hNinf) e he
  refine ⟨max 1 A,le_max_left _ _,fun L hL n hn=>?_⟩
  by_contra hBad
  have hB:∃n:ℝ,L≤n∧e≤dist (f L n) z:=⟨n,hn,le_of_not_gt hBad⟩
  have HB:=hA L ((le_max_right _ _).trans hL)
  have hN':N L=Classical.choose hB:=by unfold N;rw [dif_pos hB]
  rw [hN'] at HB
  exact not_lt_of_ge (Classical.choose_spec hB).2 HB

theorem actualFractional_normalized_uniform {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (γ κ τ:ℝ):
    ∀e>0,∃A:ℝ,1≤A∧∀L≥A,∀N≥L,
      dist (actualFractionalDephase α L*((L:ℂ)*(actualFullOscillationRay α 1 s γ κ τ N (L^2)+
        actualFullOscillationRay α (-1) s γ κ τ N (L^2))))
      ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)<e:=
  actualUniformAlongRays _ _ (fun N hN hNinf=>actual_fractional_full_stationary hα hα1 hs hs1 γ κ τ N hN hNinf)

theorem actualStarScale_mono_time {α t₀ t r:ℝ}(hα:0<α)(hα1:α<1)(ht₀:0<t₀)(ht:t₀≤t)(hr:0<r):
    actualStarScale α t₀ r≤actualStarScale α t r:=by
  have ht0:0<t:=ht₀.trans_le ht
  have hN:actualStarFrequency α t₀ r≤actualStarFrequency α t r:=by
    unfold actualStarFrequency
    exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hα.le ht₀.le) hr.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hα.le) hr.le)
      (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
  unfold actualStarScale
  apply Real.sqrt_le_sqrt
  exact mul_le_mul ht (Real.rpow_le_rpow (actualStarFrequency_pos hα ht₀ hr).le hN hα.le)
    (Real.rpow_nonneg (actualStarFrequency_pos hα ht₀ hr).le _) ht0.le

theorem actualStarNfromL_ge_L {α t L:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(ht1:t≤1)(hL:1≤L):
    L≤actualStarNfromL α t L:=by
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hB: L≤L^2/t:=by
    apply (le_div_iff₀ ht).2
    nlinarith only [mul_le_mul_of_nonneg_left ht1 hL0.le,mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hB1:1≤L^2/t:=hL.trans hB
  unfold actualStarNfromL
  refine hB.trans ?_
  have hE:(1:ℝ)≤1/α:=(le_div_iff₀ hα).2 (by linarith)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1 hE

/-- Uniformity in every actual compact positive time subinterval, for
the exact leading asymptotic ratio (not only individual fixed t). -/
theorem actual_fractional_stationary_uniform_time {α s t₀:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht₀:0<t₀)(γ κ τ:ℝ):
    ∀e>0,∃r₀:ℝ,0<r₀∧∀t∈Icc t₀ 1,∀r∈Ioo 0 r₀,
      ‖actualFractionalKernel α s γ κ τ t r/
        actualFractionalStationaryMain α s γ κ τ t r-1‖<e:=by
  let B:ℂ:=(Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant
  have hB:B≠0:=by
    apply mul_ne_zero
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    · unfold actualFresnelConstant
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have hB0:0<‖B‖:=norm_pos_iff.mpr hB
  intro e he
  obtain ⟨A,hA,hU⟩:=actualFractional_normalized_uniform hα hα1 hs hs1 γ κ τ (e*‖B‖) (mul_pos he hB0)
  have H:∀ᶠ r in 𝓝[>] (0:ℝ),A≤actualStarScale α t₀ r:=
    (actualStarScale_atTop hα hα1 ht₀).eventually (eventually_ge_atTop A)
  obtain ⟨r₀,hr₀,hR⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  refine ⟨r₀,hr₀,fun t htI r hr=>?_⟩
  let N:=actualStarFrequency α t r
  let L:=actualStarScale α t r
  let lam:=t*N^α
  have hr0:0<r:=hr.1
  have ht:0<t:=ht₀.trans_le htI.1
  have ht1:t≤1:=htI.2
  have hL:A≤L:=(hR hr).trans (actualStarScale_mono_time hα hα1 ht₀ htI.1 hr0)
  have hL1:1≤L:=hA.trans hL
  have hL0:0<L:=zero_lt_one.trans_le hL1
  have hN0:0<N:=actualStarFrequency_pos hα ht hr0
  have hN:L≤N:=by
    change L≤actualStarFrequency α t r
    rw [←actualStarNfromL_scale hα ht hr0]
    exact actualStarNfromL_ge_L hα hα1 ht ht1 hL1
  have hN1:1≤N:=hL1.trans hN
  have hLam:0<lam:=mul_pos ht (Real.rpow_pos_of_pos hN0 _)
  have hLL:L^2=lam:=Real.sq_sqrt hLam.le
  have hX:r*N=α*lam:=actualStarFrequency_phase hα hα1 ht hr0
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  have E:=actualFractionalPhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC hN1 hLam γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN1 y (zero_lt_one.trans_le hy)).2 hy)
  have hQ:=hU L hL N hN
  rw [hLL,←E,dist_eq_norm] at hQ
  have hEq:actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r=
      actualFractionalDephase α L*((L:ℂ)*(((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*
        (2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t r)):=by
    unfold actualFractionalStationaryNormalizer
    change actualFractionalDephase α L*((L:ℂ)*((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*(2*(Real.pi:ℂ)))*
       actualFractionalKernel α s γ κ τ t r=_
    ring
  have hq':‖actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B‖<e*‖B‖:=by
    rw [hEq]
    exact hQ
  have hCross:=actualFractionalStationaryMain_normalized (s:=s) hα hα1 ht hr0 γ κ τ
  change actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=B at hCross
  have hA0:actualFractionalStationaryNormalizer α s γ κ τ t r≠0:=by
    intro he
    rw [he,zero_mul] at hCross
    exact hB hCross.symm
  have hM0:actualFractionalStationaryMain α s γ κ τ t r≠0:=by
    intro he
    rw [he,mul_zero] at hCross
    exact hB hCross.symm
  have hRatio:actualFractionalKernel α s γ κ τ t r/actualFractionalStationaryMain α s γ κ τ t r-1=
    (actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B)/B:=by
    rw [←hCross]
    field_simp [hA0,hM0] <;> ring
  rw [hRatio,norm_div]
  exact (div_lt_iff₀ hB0).2 hq'

end
end R532
