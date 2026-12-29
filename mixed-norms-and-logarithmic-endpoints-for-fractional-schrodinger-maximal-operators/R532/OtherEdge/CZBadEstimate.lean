module
public import R532.OtherEdge.HormanderSum
public import R532.OtherEdge.BadBudget

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 Metric Function
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def lpDifference (s:ℝ)(j:ℕ)(c x y:ℝ):ℝ≥0∞:=
  ‖lpKernel s j (x-y)-lpKernel s j (x-c)‖ₑ

theorem lpDifference_measurable {s:ℝ}(hs:0<s)(j:ℕ)(c:ℝ):
    Measurable (fun z:ℝ×ℝ=>lpDifference s j c z.1 z.2):=
  (((lpKernel_continuous hs j).measurable.comp (measurable_fst.sub measurable_snd)).sub
    ((lpKernel_continuous hs j).measurable.comp (measurable_fst.sub_const _))).eNorm

theorem lpDifference_integral {s:ℝ}(hs:0<s):
    ∃D>0,∀(I:Finset ℕ)(Q:DyadicInterval){y:ℝ},y∈dyadicCell Q→
      (∫⁻x in (enlargedCell Q)ᶜ,∑j∈I,lpDifference s j (dyadicCenter Q) x y)≤ENNReal.ofReal D:=by
  obtain ⟨D,hD,H⟩:=lpKernel_hormander hs
  refine ⟨D,hD,?_⟩
  intro I Q y hy
  let c:=dyadicCenter Q
  let w:=dyadicWidth Q
  have hw:0<w:=dyadicWidth_pos _
  have hy':|c-y|≤w:=by
    change y∈Ico (dyadicLeft Q) (dyadicLeft Q+dyadicWidth Q) at hy
    change |dyadicLeft Q+dyadicWidth Q/2-y|≤dyadicWidth Q
    exact abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  let E:={x:ℝ|2*w≤|x|}
  have hE:MeasurableSet E:=measurableSet_le measurable_const continuous_abs.measurable
  let F:=fun x:ℝ=>∑j∈I,‖lpKernel s j (x+(c-y))-lpKernel s j x‖ₑ
  have hF:Measurable F:=Finset.measurable_sum _ (fun j _=>(((lpKernel_continuous hs j).measurable.comp (measurable_id.add_const _)).sub (lpKernel_continuous hs j).measurable).eNorm)
  have hpre:(fun x:ℝ=>x-c) ⁻¹' E=(enlargedCell Q)ᶜ:=by ext x;simp [E,enlargedCell,c,w,Metric.mem_ball,Real.dist_eq,not_lt]
  have hpMeas:Measurable (fun x:ℝ=>x-c):=measurable_id.sub_const c
  have hpreM:MeasurableSet ((fun x:ℝ=>x-c) ⁻¹' E):=hE.preimage hpMeas
  rw [←hpre,←lintegral_indicator hpreM]
  have he:(fun x=>((fun x:ℝ=>x-c) ⁻¹' E).indicator (fun x=>∑j∈I,lpDifference s j c x y) x)=
      fun x=>E.indicator F (x-c):=by
    funext x
    by_cases hx:x-c∈E
    · rw [indicator_of_mem (show x∈(fun x:ℝ=>x-c)⁻¹' E from hx),indicator_of_mem hx]
      unfold F
      apply Finset.sum_congr rfl
      intro j hj
      unfold lpDifference
      rw [show x-c+(c-y)=x-y by ring]
    · rw [indicator_of_notMem (show x∉(fun x:ℝ=>x-c)⁻¹' E from hx),indicator_of_notMem hx]
  rw [he]
  have hp:MeasurePreserving (fun x:ℝ=>x-c) volume volume:=by simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume:Measure ℝ) (-c))
  rw [hp.lintegral_comp (hF.indicator hE),lintegral_indicator hE]
  exact H I hw _ hy'

theorem lpBad_local_cancel {s:ℝ}(hs:0<s){f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)
    (lam:ℝ)(j:ℕ)(Q:BadIndex f lam)(x:ℝ):
    ‖∫y in dyadicCell Q.val,lpKernel s j (x-y)*badPart f lam y‖ₑ≤
      ∫⁻y in dyadicCell Q.val,lpDifference s j (dyadicCenter Q.val) x y*‖badPart f lam y‖ₑ:=by
  let b:=badPart f lam
  let c:=dyadicCenter Q.val
  have hBI:Integrable b:=badPart_integrable hf hI _
  have hI1:IntegrableOn (fun y=>lpKernel s j (x-y)*b y) (dyadicCell Q.val):=(lpConvolution_integrand hs j hBI x).integrableOn
  have hI2:IntegrableOn (fun y=>lpKernel s j (x-c)*b y) (dyadicCell Q.val):=(hBI.const_mul _).integrableOn
  have he:(∫y in dyadicCell Q.val,lpKernel s j (x-y)*b y)=
      ∫y in dyadicCell Q.val,(lpKernel s j (x-y)-lpKernel s j (x-c))*b y:=by
    simp_rw [sub_mul]
    rw [integral_sub hI1 hI2,integral_const_mul,badPart_mean_zero hf hI Q,mul_zero,sub_zero]
  change ‖∫y in dyadicCell Q.val,lpKernel s j (x-y)*b y‖ₑ≤_
  rw [he]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by apply lintegral_congr;intro y;rw [eNorm_mul];rfl)

theorem lpBad_pointwise {s:ℝ}(hs:0<s){f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)
    (lam:ℝ)(j:ℕ)(x:ℝ):
    ‖lpConvolution s j (badPart f lam) x‖ₑ≤
      ∑'Q:BadIndex f lam,∫⁻y in dyadicCell Q.val,lpDifference s j (dyadicCenter Q.val) x y*‖badPart f lam y‖ₑ:=by
  unfold lpConvolution
  have hB:=badPart_integrable hf hI lam
  have hBI:=lpConvolution_integrand hs j hB x
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=maximalBadSet f lam) (fun y hy=>by rw [badPart_off hy,mul_zero])]
  unfold maximalBadSet
  rw [integral_iUnion (fun Q:BadIndex f lam=>dyadicCell_measurable Q.val) (badIndex_disjoint f lam) hBI.integrableOn]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum (fun Q=>lpBad_local_cancel hs hf hI lam j Q x))

end
end R532.OtherEdge
