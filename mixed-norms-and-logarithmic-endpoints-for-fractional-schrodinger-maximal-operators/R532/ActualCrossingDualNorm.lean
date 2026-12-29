module
public import R532.ActualCrossingDualDensity

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualCrossing_dual_power_norm {q:ℝ}(hq:1<q)(z:ℂ):
    ‖‖z‖^(q-2) • z‖=‖z‖^(q-1):=by
  by_cases hz:z=0
  · subst z;rw [smul_zero,norm_zero,Real.zero_rpow (by linarith : q-1≠0)]
  · have hn:0<‖z‖:=norm_pos_iff.mpr hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn.le _),
      show ‖z‖^(q-2)*‖z‖=‖z‖^(q-2)*‖z‖^(1:ℝ) by rw [Real.rpow_one],
      ←Real.rpow_add hn]
    congr 1
    ring

theorem actualCrossing_dual_power_pair {q:ℝ}(hq:1<q)(z:ℂ):
    (⟪z,‖z‖^(q-2) • z⟫_ℂ).re=‖z‖^q:=by
  by_cases hz:z=0
  · subst z;rw [smul_zero,inner_zero_right,Complex.zero_re,norm_zero,Real.zero_rpow (by linarith : q≠0)]
  · have hn:0<‖z‖:=norm_pos_iff.mpr hz
    rw [inner_smul_right_eq_smul,inner_self_eq_norm_sq_to_K,Complex.real_smul]
    change ((((‖z‖^(q-2):ℝ):ℂ)*(((‖z‖:ℝ):ℂ)^2)).re)=_
    rw [pow_two,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
    rw [←pow_two]
    rw [←Real.rpow_two,←Real.rpow_add hn]
    congr 1
    ring

theorem actualCrossing_dual_scalar {p q A m:ℝ}(hpq:p.HolderConjugate q)(hA:0≤A)(hm:0≤m)
    (H:m≤A*m^(1/p)):m≤A^q:=by
  rcases eq_or_lt_of_le hm with hm0|hm0
  · rw [←hm0];positivity
  have hP:0<m^(1/p):=Real.rpow_pos_of_pos hm0 _
  have h:= (div_le_iff₀ hP).2 H
  have hEq:m/m^(1/p)=m^(1/q):=by
    conv_lhs=>enter[1];rw [←Real.rpow_one m]
    rw [←Real.rpow_sub hm0]
    congr 1
    linarith [hpq.one_div_add_one_div]
  rw [hEq] at h
  have hq:0<q:=hpq.symm.pos
  have H':=(Real.rpow_le_rpow (Real.rpow_nonneg hm _) h hq.le)
  rw [←Real.rpow_mul hm,show 1/q*q=1 by field_simp [hq.ne'],Real.rpow_one] at H'
  exact H'

/-- Actual Lᵖ duality on the line for a true L² vector tested against
Schwartz functions. We exhaust by norm-truncated bounded spatial
intervals, where the dual test is legitimate, then use monotone
convergence. In particular the result does not assume the adjoint is
already in Lᵖ'. -/
theorem actualCrossing_dual_norm {p q A:ℝ}(hp:2≤p)(hpq:p.HolderConjugate q)(hA:0≤A)(f:ActualL2)
    (H:∀v:SchwartzMap ℝ ℂ,‖⟪f,v.toLp 2 volume⟫_ℂ‖≤A*lpNorm v (ENNReal.ofReal p) volume):
    eLpNorm' (f:ℝ→ℂ) q volume≤ENNReal.ofReal A:=by
  have hq:1<q:=hpq.symm.lt
  have hq0:0<q:=zero_lt_one.trans hq
  have hp0:0<p:=by linarith
  have hf:Measurable (f:ℝ→ℂ):=(Lp.stronglyMeasurable f).measurable
  let S:=fun n:ℕ=>{x:ℝ|x∈closedBall (0:ℝ) ((n:ℝ)+1)∧‖f x‖≤n+1}
  have hS(n:ℕ):MeasurableSet (S n):=measurableSet_closedBall.inter (measurableSet_le hf.norm measurable_const)
  have hSV(n:ℕ):volume (S n)≠⊤:=(measure_mono (show S n⊆closedBall (0:ℝ) ((n:ℝ)+1) from fun _ hx=>hx.1) |>.trans_lt measure_closedBall_lt_top).ne
  have hM(n:ℕ):(∫x in S n,‖f x‖^q)≤A^q:=by
    let r:ℝ:=(n:ℝ)+1
    let g:= (S n).indicator (fun x=>‖f x‖^(q-2) • f x)
    have hg:Measurable g:=((hf.norm.pow_const (q-2)).smul hf).indicator (hS n)
    have hgs:∀x∉closedBall (0:ℝ) r,g x=0:=fun x hx=>indicator_of_notMem (show x∉S n from fun h=>hx h.1) _
    have hOff:∀x∉S n,g x=0:=fun x hx=>indicator_of_notMem hx _
    have hgB:∀x,‖g x‖≤r^(q-1):=by
      intro x
      by_cases hx:x∈S n
      · rw [show g x=‖f x‖^(q-2) • f x from indicator_of_mem hx _,actualCrossing_dual_power_norm hq]
        exact Real.rpow_le_rpow (norm_nonneg _) hx.2 (by linarith)
      · rw [hOff x hx,norm_zero];positivity
    have hr:0<r:=by dsimp[r];positivity
    have hB:0≤r^(q-1):=Real.rpow_nonneg hr.le _
    have hg2:=ActualCrossingFiniteKernel.memLp_supported (S n) (hS n) (hSV n) g hg hB hgB hOff
    haveI:IsFiniteMeasure (volume.restrict (S n)):=⟨by simpa using (hSV n).lt_top⟩
    have hgp:MemLp g (ENNReal.ofReal p) volume:=by
      have H:MemLp g (ENNReal.ofReal p) (volume.restrict (S n)):=
        (memLp_const (r^(q-1):ℝ)).mono' hg.aestronglyMeasurable
          (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg hB] using hgB x)
      have he:(S n).indicator g=g:=by
        funext x
        by_cases hx:x∈S n
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx,hOff x hx]
      rwa [←memLp_indicator_iff_restrict (hS n).nullMeasurableSet,he] at H
    have Htest:=actualCrossing_dual_supported hp hA f H hr g hg hg2 hgp hgs
    let m:=∫x in S n,‖f x‖^q
    have hm:0≤m:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
    have hPair:(⟪f,hg2.toLp g⟫_ℂ).re=m:=by
      rw [L2.inner_def]
      change RCLike.re (∫x,⟪f x,(hg2.toLp g:ActualL2) x⟫_ℂ)=m
      rw [←integral_re (L2.integrable_inner f (hg2.toLp g))]
      unfold m
      rw [←integral_indicator (hS n)]
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]
      by_cases h:x∈S n
      · rw [indicator_of_mem h]
        change (⟪f x,g x⟫_ℂ).re=_
        rw [show g x=‖f x‖^(q-2) • f x from indicator_of_mem h _]
        exact actualCrossing_dual_power_pair hq (f x)
      · rw [indicator_of_notMem h,hOff x h,inner_zero_right]
        rfl
    have hNorm:lpNorm g (ENNReal.ofReal p) volume=m^(1/p):=by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le,one_div]
      congr 1
      unfold m
      rw [←integral_indicator (hS n)]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change ‖g x‖^p=(S n).indicator (fun x=>‖f x‖^q) x
        by_cases hx:x∈S n
        · rw [indicator_of_mem hx,show g x=‖f x‖^(q-2) • f x from indicator_of_mem hx _,
            actualCrossing_dual_power_norm hq,←Real.rpow_mul (norm_nonneg _),hpq.symm.sub_one_mul_conj]
        · rw [indicator_of_notMem hx,hOff x hx,norm_zero,Real.zero_rpow hp0.ne']
    rw [hNorm] at Htest
    have Hm:m≤A*m^(1/p):=calc
      m=(⟪f,hg2.toLp g⟫_ℂ).re:=hPair.symm
      _≤_:= (Complex.re_le_norm _).trans Htest
    exact actualCrossing_dual_scalar hpq hA hm Hm
  have hSM:Monotone S:=by intro n m hnm x hx;exact ⟨closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ hnm) hx.1,
    hx.2.trans (by exact_mod_cast Nat.succ_le_succ hnm)⟩
  have hCover:⋃n,S n=univ:=by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩:=exists_nat_gt (max (dist x 0) ‖f x‖)
    refine mem_iUnion.mpr ⟨n,?_⟩
    change x∈closedBall (0:ℝ) ((n:ℝ)+1) ∧ ‖f x‖≤(n:ℝ)+1
    exact ⟨Metric.mem_closedBall.2 (by linarith [(le_max_left (dist x 0) ‖f x‖)]),by linarith [(le_max_right (dist x 0) ‖f x‖)]⟩
  have hLin:(∫⁻x,‖f x‖ₑ^q)≤ENNReal.ofReal (A^q):=by
    rw [←setLIntegral_univ,←hCover,setLIntegral_iUnion_of_directed (fun x:ℝ=>‖f x‖ₑ^q) hSM.directed_le]
    apply iSup_le
    intro n
    have hInt:IntegrableOn (fun x=>‖f x‖^q) (S n) volume:=by
      haveI:IsFiniteMeasure (volume.restrict (S n)):=⟨by simpa using (hSV n).lt_top⟩
      apply Integrable.of_bound (hf.norm.pow_const q).aestronglyMeasurable ((n+1:ℝ)^q)
      filter_upwards [ae_restrict_mem (hS n)] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hq0.le
    have H:=ENNReal.ofReal_le_ofReal (hM n)
    rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)] at H
    have hEq:(fun x:ℝ=>‖f x‖ₑ^q)=(fun x:ℝ=>ENNReal.ofReal (‖f x‖^q)):=by
      funext x
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hq0.le]
    rw [hEq]
    exact H
  rw [eLpNorm'_eq_lintegral_eNorm]
  exact (ENNReal.rpow_le_rpow hLin (by positivity : 0≤1/q)).trans_eq (by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) (by positivity),
      ←Real.rpow_mul hA,show q*(1/q)=1 by field_simp [hq0.ne'],Real.rpow_one])

end
end R532
