module
public import R532.Gliding.ShortTimeDualInfinity

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortFiniteInputConstant (α s γ T:ℝ)(p:ℝ≥0∞):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortDifferenceInfinityNorm α T f.val/eLpNorm (shortWeightedInput s γ f.val) p volume

theorem shortSchwartz_eLpNorm_pos {g:GlideSchwartz}(hg:g≠0){p:ℝ≥0∞}(hp:p≠0):0<eLpNorm g p volume:=by
  by_contra! h
  have hz:eLpNorm g p volume=0:=le_antisymm h zero_le
  have hAE:g=ᵐ[volume] (0:ℝ→ℂ):=(eLpNorm_eq_zero_iff hp).mp hz
  have hClosed:IsClosed {x:ℝ|g x=0}:=isClosed_eq g.continuous continuous_const
  have H:∀ᵐ x∂volume,x∈{x:ℝ|g x=0}:=hAE
  have hAll:=hClosed.dense_iff.mp (Measure.dense_of_ae H)
  apply hg
  ext x
  exact show x∈{x:ℝ|g x=0} by rw [hAll];exact mem_univ _

theorem shortFiniteInputConstant_point {α s γ T t:ℝ}{p:ℝ≥0∞}(hp:p≠0)(ht:|t| ≤T)(f:GlideSchwartz)(x:ℝ):
    ‖shortDifferenceObserve α t f x‖ₑ≤shortFiniteInputConstant α s γ T p*eLpNorm (shortWeightedInput s γ f) p volume:=by
  by_cases hf:f=0
  · subst f
    have H:glideObserve α t (0:GlideSchwartz) x=0:=by
      unfold glideObserve glideWaveFourier
      rw [Real.fourierInv_eq']
      simp
    simp [shortDifferenceObserve,H]
  · have hg:shortWeightedInput s γ f≠0:=by
      intro h
      apply hf
      have H:=shortWeightedInverse s γ f
      rw [h,shortWeightedInput_zero] at H
      exact H.symm
    have hD:0<eLpNorm (shortWeightedInput s γ f) p volume:=shortSchwartz_eLpNorm_pos hg hp
    have hDtop:eLpNorm (shortWeightedInput s γ f) p volume≠∞:=(shortWeightedInput s γ f).memLp p hp |>.eLpNorm_lt_top.ne
    have H:shortDifferenceInfinityNorm α T f/eLpNorm (shortWeightedInput s γ f) p volume≤shortFiniteInputConstant α s γ T p:=
      le_iSup (fun f:{f:GlideSchwartz // f≠0}=>shortDifferenceInfinityNorm α T f.val/eLpNorm (shortWeightedInput s γ f.val) p volume) ⟨f,hf⟩
    exact (by rw [←ofReal_norm];exact shortDifferenceInfinity_point ht f x : ‖shortDifferenceObserve α t f x‖ₑ≤shortDifferenceInfinityNorm α T f).trans
      ((ENNReal.div_le_iff hD.ne' hDtop).mp H)

def shortDiffKernel (α s γ t:ℝ)(x:ℝ):ℂ:=actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x

theorem shortDiffKernel_measurable {α s γ t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t| ≤1):
    Measurable (shortDiffKernel α s γ t):=by
  let f:=fun n:ℕ=>shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)
  let V:=fun n:ℕ=>fun x:ℝ=>if x=0 then shortDiffKernel α s γ t 0 else shortDifferenceObserve α t (f n) x
  have hV:∀n,Measurable (V n):=fun n=>measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    (((glideObserve_continuous α t (f n)).sub (f n).continuous).measurable)
  apply measurable_of_tendsto_metrizable hV
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases hx:x=0
  · subst x
    simpa [V] using (tendsto_const_nhds (x:=shortDiffKernel α s γ t 0) (f:=atTop))
  · simpa only [V,if_neg hx,shortDiffKernel,f] using shortFiniteCutoffTest_limit (γ:=γ ) (t:=t) (x:=x) hα hα1 hs ht hx

theorem shortDiffKernel_memLp {α s γ b A t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hb:0<b)(hA:1≤A)(ht:|t| ≤A^(-α))
    (E:ℝ→ℝ)(hE:Measurable E)(hPos:∀x,0≤E x)(hI:Integrable (fun x=>E x^b))
    (hB:∀x:ℝ,x≠0→‖shortDiffKernel α s γ t x‖≤E x):
    MemLp (shortDiffKernel α s γ t) (ENNReal.ofReal b) volume:=by
  have ht1:|t| ≤1:=ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  have hK:=shortDiffKernel_measurable (γ:=γ) hα hα1 hs ht1
  have hME:MemLp E (ENNReal.ofReal b) volume:=by
    apply (integrable_norm_rpow_iff hE.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hb.le]
    exact hI.congr (ae_of_all _ (fun x=>by change E x^b=‖E x‖^b;rw [Real.norm_of_nonneg (hPos x)]))
  apply hME.mono' hK.aestronglyMeasurable
  filter_upwards [(volume:Measure ℝ).ae_ne (0:ℝ)] with x hx
  exact hB x hx

theorem shortFiniteInput_lower_kernel {α s γ b A t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)(ht:|t| ≤A^(-α))
    (E:ℝ→ℝ)(hE:Measurable E)(hPos:∀x,0≤E x)(hI:Integrable (fun x=>E x^b))
    (hB:∀x:ℝ,x≠0→‖shortDiffKernel α s γ t x‖≤E x)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p](R:ℝ)(hR:0<R):
    (∫⁻ r in Ioc (0:ℝ) R,‖shortDiffKernel α s γ t r‖ₑ^b)^(1/b)≤
      2*shortFiniteInputConstant α s γ (A^(-α)) p:=by
  let K:=shortDiffKernel α s γ t
  let S:=shortFiniteInputConstant α s γ (A^(-α)) p
  have ht1:|t| ≤1:=ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  have hK:=shortDiffKernel_measurable (γ:=γ) hα hα1 hs ht1
  have hMem:=shortDiffKernel_memLp hα hα1 hs (zero_lt_one.trans_le hb) hA ht E hE hPos hI hB
  let K':ℝ→ℂ:=fun y=>K (-y)
  have hKm:Measurable K':=hK.comp continuous_neg.measurable
  have hMem':MemLp K' (ENNReal.ofReal b) volume:=hMem.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hp0:p≠0:=ENNReal.HolderConjugate.ne_zero p (ENNReal.ofReal b)
  have hTest (g:GlideSchwartz):‖∫y,K' y*g y‖ₑ≤S*eLpNorm g p volume:=by
    let f:=shortWeightedInput (-s) (-γ) g
    have hf:shortWeightedInput s γ f=g:=by unfold f;simpa only [neg_neg] using shortWeightedInverse (-s) (-γ) g
    have H:=shortFiniteInputConstant_point (α:=α ) (s:=s) (γ:=γ) hp0 ht f 0
    rw [hf,shortDifferenceObserve_convolution hα hα1 hs hs1 hb hγ hκ ht1] at H
    rw [hf] at H
    simp only [zero_sub] at H
    exact H
  rcases eq_or_lt_of_le hb with heq|h
  · have hbEq:b=1:=heq.symm
    have hpEq:p=∞:=by
      haveI:ENNReal.HolderConjugate (ENNReal.ofReal b) ∞:=by rw [hbEq,ENNReal.ofReal_one];infer_instance
      exact ENNReal.HolderConjugate.unique (ENNReal.ofReal b) p ∞
    have hInt:Integrable K':=by rw [hbEq,ENNReal.ofReal_one] at hMem';exact memLp_one_iff_integrable.mp hMem'
    let P:={y:ℝ|-y∈Ioc (0:ℝ) R}
    have hP:MeasurableSet P:=measurableSet_Ioc.preimage continuous_neg.measurable
    have hSub:P⊆Icc (-R) R:=by
      intro y hy
      have hy':-y∈Ioc (0:ℝ) R:=hy
      exact ⟨by linarith [hy'.2],by linarith [hy'.1]⟩
    have H:=shortDual_infty_restricted hKm hInt R hR hP hSub S (by simpa only [hpEq] using hTest)
    have hEq:(∫⁻ y in P,‖K' y‖ₑ)=∫⁻ r in Ioc (0:ℝ) R,‖K r‖ₑ:=
      (Measure.measurePreserving_neg (volume:Measure ℝ)).setLIntegral_comp_preimage measurableSet_Ioc hK.eNorm
    rw [hEq] at H
    simpa only [hbEq,ENNReal.rpow_one,one_div_one] using H
  · have H:=shortDual_finite_exact hKm h hMem' S hTest
    have hEq:(∫⁻ y,‖K' y‖ₑ^b)=∫⁻ r,‖K r‖ₑ^b:=(Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp (hK.eNorm.pow_const _)
    rw [hEq] at H
    refine (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity:0≤1/b)).trans (H.trans ?_)
    exact le_mul_of_one_le_left (by positivity : 0≤S) (by norm_num)

end
end R532
