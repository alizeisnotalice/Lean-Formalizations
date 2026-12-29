module
public import R532.CFJLZ36.DualStrong

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem bounded_dual_norm {p:ℝ}(hp:1<p){q:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal p) q]
    {u:ℝ→ℂ}(hu:Measurable u){B:ℝ}(hB:0≤B)(hBound:∀x,‖u x‖≤B)
    {S:ℝ≥0∞}
    (hTest:∀g:ℝ→ℂ,Measurable g→Integrable g→∀C≥0,(∀x,‖g x‖≤C)→
      ‖∫x,(starRingEnd ℂ (g x))*u x‖ₑ≤S*eLpNorm g q volume):
    eLpNorm u (ENNReal.ofReal p) volume≤S:=by
  have hp0:0<p:=zero_lt_one.trans hp
  let K:=fun n:ℕ=>(Icc (-(n:ℝ)) (n:ℝ)).indicator u
  have hKm(n:ℕ):Measurable (K n):=hu.indicator measurableSet_Icc
  have hKN(n:ℕ)(x:ℝ):‖K n x‖≤B:=by
    by_cases hx:x∈Icc (-(n:ℝ)) (n:ℝ) <;> simp [K,hx,hBound,hB]
  have hKC(n:ℕ):HasCompactSupport (K n):=HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx=>by
    by_contra h;exact hx (indicator_of_notMem h _))
  have hMem(n:ℕ):MemLp (K n) (ENNReal.ofReal p) volume:=(hKC n).memLp_of_bound (hKm n).aestronglyMeasurable B (ae_of_all _ (hKN n))
  have hKbound(n:ℕ):(∫⁻x,‖K n x‖ₑ^p)^(1/p)≤S:=by
    refine shortDual_finite_exact (hKm n) hp (hMem n) (p:=q) S (fun v=>?_ )
    let g:= (Icc (-(n:ℝ)) (n:ℝ)).indicator (fun x=>starRingEnd ℂ (v x))
    have hg:Measurable g:=(Complex.continuous_conj.measurable.comp v.continuous.measurable).indicator measurableSet_Icc
    have hNorm(x:ℝ):‖g x‖≤‖v x‖:=by
      by_cases hx:x∈Icc (-(n:ℝ)) (n:ℝ) <;> simp [g,hx]
    have hI:Integrable g:=v.integrable.norm.mono' hg.aestronglyMeasurable (ae_of_all _ (hNorm))
    let C:=SchwartzMap.seminorm ℝ 0 0 v
    have hC:0<C+1:=by linarith [show 0≤C from apply_nonneg _ _]
    have hB':∀x,‖g x‖≤C+1:=fun x=>(hNorm x).trans ((SchwartzMap.norm_le_seminorm ℝ v x).trans (by linarith))
    have he:(∫x,K n x*v x)=∫x,(starRingEnd ℂ (g x))*u x:=by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx:x∈Icc (-(n:ℝ)) (n:ℝ)
      · simp [K,g,hx];ring
      · simp [K,g,hx]
    rw [he]
    exact (hTest g hg hI (C+1) hC.le hB').trans (mul_le_mul_right (eLpNorm_mono hg.aestronglyMeasurable hNorm) _)
  have hPow(n:ℕ):(∫⁻x,‖K n x‖ₑ^p)≤S^p:=by
    have H:=ENNReal.rpow_le_rpow (hKbound n) hp0.le
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hp0.ne',ENNReal.rpow_one] at H
    exact H
  have hMon:Monotone (fun n:ℕ=>fun x=>‖K n x‖ₑ^p):=by
    intro i j hij x
    by_cases hx:x∈Icc (-(i:ℝ)) (i:ℝ)
    · have hIJ:(i:ℝ)≤(j:ℝ):=by exact_mod_cast hij
      have hx':x∈Icc (-(j:ℝ)) (j:ℝ):=⟨by linarith [hx.1],hx.2.trans hIJ⟩
      simp [K,hx,hx']
    ·
      dsimp [K];rw [indicator_of_notMem hx,eNorm_zero,ENNReal.zero_rpow_of_pos hp0];exact zero_le
  have hSup(x:ℝ):(⨆n:ℕ,‖K n x‖ₑ^p)=‖u x‖ₑ^p:=by
    apply le_antisymm
    · apply iSup_le;intro n;by_cases hx:x∈Icc (-(n:ℝ)) (n:ℝ)
      · simp [K,hx]
      · simp [K,hx,ENNReal.zero_rpow_of_pos hp0]
    · obtain ⟨n,hn⟩:=exists_nat_ge |x|
      have hx:x∈Icc (-(n:ℝ)) (n:ℝ):=abs_le.mp hn
      exact le_iSup_of_le n (by simp [K,hx])
  have hF:(∫⁻x,‖u x‖ₑ^p)≤S^p:=by
    simp_rw [←hSup]
    rw [lintegral_iSup (fun n=>(hKm n).eNorm.pow_const _) hMon]
    exact iSup_le hPow
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top hu.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  exact (ENNReal.rpow_le_rpow hF (one_div_nonneg.mpr hp0.le)).trans_eq (by rw [←ENNReal.rpow_mul,mul_one_div_cancel hp0.ne',ENNReal.rpow_one])

theorem selected_forward_bounded {α s:ℝ}(hα:0<α)(hs:0 ≤ s)(T:ℝ→ℝ)(f:GlideSchwartz):
    ∃B≥0,∀x,‖actualEndpointMultiplier α s 0 0 0 (T x) x f‖≤B:=by
  refine ⟨∫η,‖(𝓕 f) η‖,integral_nonneg (fun _=>norm_nonneg _),?_⟩
  intro x
  have hF:=adjointForward_integral α s (T x) x (𝓕 f)
  rw [fourierInv_fourier_eq] at hF
  rw [hF]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _)) (𝓕 f).integrable.norm
  filter_upwards [] with η
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _),Complex.norm_exp_ofReal_mul_I,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr hs))

theorem selected_forward_norm {α s σ p q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0<σ)(hσ':σ<α/2)
    (hp:1<p)(hq:2<q)(hpq:Real.HolderConjugate p q)
    (hInterp:s-σ=(1-2/q)*(α/2-σ))(hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀T:ℝ→ℝ,Measurable T→(∀y,|T y| ≤1)→∀f:GlideSchwartz,
      eLpNorm (fun x=>actualEndpointMultiplier α s 0 0 0 (T x) x f) (ENNReal.ofReal p) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  letI:ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p):=hpq.symm.ennrealOfReal
  letI:ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q):=hpq.ennrealOfReal
  obtain ⟨C,hC,H⟩:=actual_pair_bound hα hα1 hs hσ hσ' hq hInterp hWeak (p:=ENNReal.ofReal p)
  refine ⟨C,hC,?_⟩
  intro T hT hTb f
  let u:=fun x=>actualEndpointMultiplier α s 0 0 0 (T x) x f
  have hu:Measurable u:=(actualEndpoint_multiplier_continuous hα hs 0 0 0 f).measurable.comp (hT.prodMk measurable_id)
  obtain ⟨B,hB,hBu⟩:=selected_forward_bounded hα hs.le T f
  refine bounded_dual_norm hp hu hB hBu (q:=ENNReal.ofReal q) ?_
  intro g hg hI D hD hb
  exact (H T hT hTb g hg hI D hD hb f).trans_eq (by ac_rfl)

end
end R532.CFJLZ36
