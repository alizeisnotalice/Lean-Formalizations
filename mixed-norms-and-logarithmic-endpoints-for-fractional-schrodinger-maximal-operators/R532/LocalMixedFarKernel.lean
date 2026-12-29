module
public import R532.LocalMixedCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def localMixedEnvelope (α x:ℝ):ℝ:=(1+|x|)^(-1-α)

theorem localMixedEnvelope_continuous (α:ℝ):Continuous (localMixedEnvelope α):=by
  unfold localMixedEnvelope
  exact (continuous_const.add continuous_abs).rpow_const (fun x=>Or.inl (by change 1+|x|≠0;positivity))

theorem localMixedEnvelope_bound {α:ℝ}(hα:0<α)(x:ℝ):
    0≤localMixedEnvelope α x ∧ localMixedEnvelope α x≤1:=by
  unfold localMixedEnvelope
  exact ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith)⟩

theorem localMixedEnvelope_mem {α:ℝ}(hα:0<α){b:ℝ≥0∞}(hb:1≤b)(hbfin:b≠⊤):
    MemLp (localMixedEnvelope α) b volume:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hbR:1≤b.toReal:=by simpa using ENNReal.toReal_mono hbfin hb
  have hBR:0<b.toReal:=by linarith
  have hExp:(Module.finrank ℝ ℝ:ℝ)<(1+α)*b.toReal:=by
    simp
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hbR)]
  have H:=integrable_one_add_norm (E:=ℝ) (μ:=volume) hExp
  apply (integrable_norm_rpow_iff (localMixedEnvelope_continuous α).aestronglyMeasurable hb0.ne' hbfin).mp
  refine H.congr (ae_of_all _ (fun x=>?_))
  dsimp only
  rw [Real.norm_eq_abs,localMixedEnvelope,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity:0≤1+|x|)]
  congr 1
  ring

theorem localMixedEnvelope_pair {α:ℝ}(hα:0<α){p:ℝ≥0∞}(hp:1<p):
    ∃C>0,∀(f:GlideSchwartz)(x:ℝ),
      (∫⁻y,ENNReal.ofReal (localMixedEnvelope α (x-y))*‖f y‖ₑ)≤ENNReal.ofReal C*eLpNorm f p volume:=by
  let b:=ENNReal.conjExponent p
  have hConj:ENNReal.HolderConjugate p b:=ENNReal.HolderConjugate.conjExponent hp.le
  letI:ENNReal.HolderConjugate b p:=hConj.symm
  have hb:1≤b:=by unfold b ENNReal.conjExponent;exact le_self_add
  have hbfin:b≠⊤:=by
    unfold b ENNReal.conjExponent
    exact ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne'⟩
  have hMem:=localMixedEnvelope_mem hα hb hbfin
  let C:ℝ:=1+(eLpNorm (localMixedEnvelope α) b volume).toReal
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro f x
  let E:=localMixedEnvelope α
  let F:=fun y:ℝ=>E (x-y)
  have hF:Measurable F:=(localMixedEnvelope_continuous α).measurable.comp (measurable_const.sub measurable_id)
  have H:=eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ:=volume) (fun (u:ℝ)(v:ℂ)=>(u:ℂ)*v) 1
    (f:=F) (g:=f) (p:=b) (q:=p) (r:=1)
    (fun _ h2=>(Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul h2)
      hF.aestronglyMeasurable f.continuous.aestronglyMeasurable
      (ae_of_all _ (fun y=>by rw [eNorm_mul,one_mul,←ofReal_norm,Complex.norm_real,ofReal_norm]))
  have hEq:eLpNorm F b volume=eLpNorm E b volume:=
    eLpNorm_comp_measurePreserving (localMixedEnvelope_continuous α).aestronglyMeasurable ((volume:Measure ℝ).measurePreserving_sub_left x)
  have hG:AEStronglyMeasurable (fun y:ℝ=>(F y:ℂ)*f y) volume:=
    (Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable
  rw [one_mul,hEq,eLpNorm_one_eq_lintegral_eNorm hG] at H
  have HE:(∫⁻y,ENNReal.ofReal (E (x-y))*‖f y‖ₑ)=(∫⁻y,‖(F y:ℂ)*f y‖ₑ):=by
    apply lintegral_congr
    intro y
    rw [eNorm_mul,←ofReal_norm ((F y:ℝ):ℂ),Complex.norm_real,Real.norm_of_nonneg (localMixedEnvelope_bound hα (x-y)).1]
  rw [HE]
  refine H.trans ?_
  apply mul_le_mul_left
  rw [show eLpNorm E b volume=ENNReal.ofReal (eLpNorm E b volume).toReal from (ENNReal.ofReal_toReal hMem.eLpNorm_lt_top.ne).symm]
  exact ENNReal.ofReal_le_ofReal (by unfold C E;linarith)

theorem localMixed_trunc_far_estimate {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ):
    ∃C>0,∀M≥1,∀t:ℝ,|t|≤1→∀r:ℝ,1 ≤ |r|→
      ‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤C*localMixedEnvelope α r:=by
  obtain ⟨B,hB,hFar⟩:=actual_kernel_smooth_far hα hα1 hs γ κ τ actualEndpointCutoff
    actualEndpointCutoff_smooth actualEndpointCutoff_even (S:=3) (by norm_num) actualEndpointCutoff_zero
  let C:=B*2^(1+α)
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro M hM t ht r hr
  have H:=hFar M hM t ht r hr
  norm_num only [show (3:ℝ)+1=4 by norm_num] at H
  refine H.trans ?_
  have hp:(2*|r|)^(-1-α)≤(1+|r|)^(-1-α):=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (abs_nonneg r)] at hp
  calc
    B*|r|^(-1-α)=C*((2:ℝ)^(-1-α)*|r|^(-1-α)):=by
      unfold C
      rw [mul_assoc B,←mul_assoc ((2:ℝ)^(1+α)),←Real.rpow_add (by norm_num:0<(2:ℝ)),
        show 1+α+(-1-α)=0 by ring,Real.rpow_zero,one_mul]
    _≤_:=mul_le_mul_of_nonneg_left hp (by dsimp[C];positivity)

end
end R532
