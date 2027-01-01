module
public import R604.ActualHilbertL2Pair
public import R604.ActualHilbertEnvelope

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform
noncomputable section

def realHilbertAt (a:ℝ) (f:ℝ→ℂ) (x:ℝ):ℂ:=
  ∫y,sharpHilbertKernel a (x-y)*f y

def realHilbertMax (f:ℝ→ℂ) (x:ℝ):ℝ≥0∞:=
  ⨆a:ℝ,⨆(_:0<a),ENNReal.ofReal ‖realHilbertAt a f x‖

theorem realHilbertAt_ae_congr {f g:ℝ→ℂ} (hfg:f =ᵐ[volume] g) (a x:ℝ):
    realHilbertAt a f x=realHilbertAt a g x:=by
  unfold realHilbertAt
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]

theorem realHilbertMax_ae_congr {f g:ℝ→ℂ} (hfg:f =ᵐ[volume] g) :
    realHilbertMax f=realHilbertMax g:=by
  funext x
  simp_rw [realHilbertMax,realHilbertAt_ae_congr hfg]

theorem poissonShift_memLp {a:ℝ} (ha:0<a) (x:ℝ):
    MemLp (fun y=>poissonKernel a (x-y)) 2:=by
  let P:LineL2:=(poissonTestFreq_memLp ha x).toLp (poissonTestFreq a x)
  have hp:(𝓕⁻ P:LineL2) =ᵐ[volume] fun y=>poissonKernel a (x-y):=
    (lineFourierInv_toLp _ (poissonTestFreq_memLp ha x) (poissonTestFreq_integrable ha x)).trans
      (Filter.Eventually.of_forall (poissonTestFreq_inverse ha x))
  exact (memLp_congr_ae hp).mp (Lp.memLp _)

theorem conjugateShift_memLp {a:ℝ} (ha:0<a) (x:ℝ):
    MemLp (fun y=>conjugateKernel a (x-y)) 2:=by
  let Q:LineL2:=(conjugateTestFreq_memLp ha x).toLp (conjugateTestFreq a x)
  have hq:(𝓕⁻ Q:LineL2) =ᵐ[volume] fun y=>conjugateKernel a (x-y):=
    (lineFourierInv_toLp _ (conjugateTestFreq_memLp ha x) (conjugateTestFreq_integrable ha x)).trans
      (Filter.Eventually.of_forall (conjugateTestFreq_inverse ha x))
  exact (memLp_congr_ae hq).mp (Lp.memLp _)

theorem radialShift_memLp {a:ℝ} (ha:0<a) (x:ℝ):
    MemLp (fun y=>radialEnvelope a (x-y)) 2:=by
  have he:(fun y=>radialEnvelope a (x-y))=fun y=>Real.pi*‖poissonKernel a (x-y)‖:=by
    funext y
    rw [poissonKernel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold radialEnvelope
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact (poissonShift_memLp ha x).norm.const_mul _

theorem sharpHilbertKernel_measurable (a:ℝ):Measurable (sharpHilbertKernel a):=by
  unfold sharpHilbertKernel
  exact (by fun_prop : Measurable (fun t:ℝ=>(((Real.pi*t)⁻¹:ℝ):ℂ))).ite
    (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const

theorem hilbertErrorShift_memLp {a:ℝ} (ha:0<a) (x:ℝ):
    MemLp (fun y=>sharpHilbertKernel a (x-y)-conjugateKernel a (x-y)) 2:=by
  have hm:Measurable (fun y=>sharpHilbertKernel a (x-y)-conjugateKernel a (x-y)):=
    ((sharpHilbertKernel_measurable a).comp (measurable_const.sub measurable_id)).sub
      (by unfold conjugateKernel;fun_prop)
  apply (radialShift_memLp ha x).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun y=>hilbertKernel_error_le ha (x-y)

theorem sharpHilbertShift_memLp {a:ℝ} (ha:0<a) (x:ℝ):
    MemLp (fun y=>sharpHilbertKernel a (x-y)) 2:=by
  have h:=(hilbertErrorShift_memLp ha x).add (conjugateShift_memLp ha x)
  have he:((fun y=>sharpHilbertKernel a (x-y)-conjugateKernel a (x-y)) + fun y=>conjugateKernel a (x-y))=fun y=>sharpHilbertKernel a (x-y):=by
    funext y
    simp only [Pi.add_apply,sub_add_cancel]
  rw [he] at h
  exact h

theorem integral_kernel_envelope {a:ℝ} (ha:0<a) (x:ℝ)
    (k:ℝ→ℂ) (hk:∀y,‖k y‖≤radialEnvelope a (x-y))
    (f:ℝ→ℂ) (hf:Measurable f):
    ENNReal.ofReal ‖∫y,k y*f y‖≤16*realCenteredHL (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  have H:=eNorm_integral_le_lintegral_eNorm (fun y=>k y*f y) (μ:=(volume:Measure ℝ))
  rw [ofReal_norm]
  apply H.trans
  apply (lintegral_mono (g:=fun y=>ENNReal.ofReal (radialEnvelope a (x-y))*ENNReal.ofReal ‖f y‖) ?_).trans
  · exact radialEnvelope_integral_le ha x _ hf.norm.ennreal_ofReal
  · intro y
    change ‖k y*f y‖ₑ≤_
    rw [←ofReal_norm]
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hk y)) le_rfl

theorem realHilbertMax_domination (f:LineL2) :
    ∃g h:ℝ→ℂ, Measurable g ∧ Measurable h ∧
      g =ᵐ[volume] f ∧ h =ᵐ[volume] hilbertL2 f ∧
      ∀x,realHilbertMax f x≤16*(realCenteredHL (fun y=>ENNReal.ofReal ‖g y‖) x+
        realCenteredHL (fun y=>ENNReal.ofReal ‖h y‖) x) := by
  let fg:=Lp.aestronglyMeasurable f
  let fh:=Lp.aestronglyMeasurable (hilbertL2 f)
  let g:=fg.mk f
  let h:=fh.mk (hilbertL2 f)
  have hg:Measurable g:=fg.stronglyMeasurable_mk.measurable
  have hh:Measurable h:=fh.stronglyMeasurable_mk.measurable
  have hG:g =ᵐ[volume] f:=fg.ae_eq_mk.symm
  have hH:h =ᵐ[volume] hilbertL2 f:=fh.ae_eq_mk.symm
  refine ⟨g,h,hg,hh,hG,hH,fun x=>?_⟩
  unfold realHilbertMax
  refine iSup_le fun a=>iSup_le fun ha=>?_
  have hS:Integrable (fun y=>sharpHilbertKernel a (x-y)*f y):=(sharpHilbertShift_memLp ha x).integrable_mul (Lp.memLp f)
  have hQ:Integrable (fun y=>conjugateKernel a (x-y)*f y):=(conjugateShift_memLp ha x).integrable_mul (Lp.memLp f)
  have he:realHilbertAt a f x=
      (∫y,(sharpHilbertKernel a (x-y)-conjugateKernel a (x-y))*g y)+(∫y,poissonKernel a (x-y)*h y):=by
    unfold realHilbertAt
    have he1:(∫y,(sharpHilbertKernel a (x-y)-conjugateKernel a (x-y))*g y)=
       ∫y,(sharpHilbertKernel a (x-y)-conjugateKernel a (x-y))*f y:=by
      apply integral_congr_ae
      filter_upwards [hG] with y hy
      rw [hy]
    have he2:(∫y,poissonKernel a (x-y)*h y)=∫y,poissonKernel a (x-y)*hilbertL2 f y:=by
      apply integral_congr_ae
      filter_upwards [hH] with y hy
      rw [hy]
    rw [he1,he2,←hilbertL2_pair_identity ha x f]
    simp_rw [sub_mul]
    rw [integral_sub hS hQ,sub_add_cancel]
  rw [he]
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),mul_add]
  exact add_le_add
    (integral_kernel_envelope ha x _ (fun y=>hilbertKernel_error_le ha (x-y)) g hg)
    (integral_kernel_envelope ha x _ (fun y=>poissonKernel_norm_le ha (x-y)) h hh)

end
end R604
