module
public import R529.SampledArea
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {Y:Type*}[MeasurableSpace Y]

lemma lintegral_pi_cons (μ:Measure Y)[SigmaFinite μ](k:ℕ)(f:(Fin (k+1)→Y)→ℝ≥0∞)
    (hf:Measurable f):
    (∫⁻ v,f v ∂Measure.pi (fun _:Fin (k+1)=>μ))=
      ∫⁻ y,∫⁻v,f (Fin.cons y v) ∂Measure.pi (fun _:Fin k=>μ) ∂μ:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>Y) 0
  have h:=measurePreserving_piFinSuccAbove (fun _:Fin (k+1)=>μ) 0
  rw [← (h.symm e).lintegral_comp_emb e.symm.measurableEmbedding]
  have he(z:Y×(Fin k→Y)):e.symm z=Fin.cons z.1 z.2:=by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero]
  simp_rw [he]
  have hmf:Measurable (fun z:Y×(Fin k→Y)=>f (Fin.cons z.1 z.2)):=by
    simpa only [Function.comp_def,he] using hf.comp e.symm.measurable
  exact lintegral_prod _ hmf.aemeasurable

lemma lintegral_pi_dom (μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (c:ℝ≥0∞)(hc:c<∞)(hμ:c•μ≤ν)
    (k:ℕ)(f:(Fin k→Y)→ℝ≥0∞)(hf:Measurable f):
    c^k*(∫⁻v,f v ∂Measure.pi (fun _:Fin k=>μ))≤
      ∫⁻v,f v ∂Measure.pi (fun _:Fin k=>ν):=by
  induction k with
  | zero =>
    have he:Measure.pi (fun _:Fin 0=>μ)=Measure.pi (fun _:Fin 0=>ν):=by congr 1;funext i;exact Fin.elim0 i
    rw [he,pow_zero,one_mul]
  | succ k ih =>
    have hcons:Measurable (fun p:Y×(Fin k→Y)=>Fin.cons (α:=fun _:Fin (k+1)=>Y) p.1 p.2):=by
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hM(y:Y):Measurable (fun v:Fin k→Y=>f (Fin.cons y v)):=
      hf.comp (hcons.comp (measurable_const.prodMk measurable_id))
    have hM':Measurable (fun y:Y=>∫⁻v,f (Fin.cons y v) ∂Measure.pi (fun _:Fin k=>ν)):=
      (hf.comp hcons).lintegral_prod_right'
    rw [lintegral_pi_cons μ _ _ hf,lintegral_pi_cons ν _ _ hf,pow_succ]
    calc
      _ = c*(∫⁻ y,c^k*(∫⁻v,f (Fin.cons y v) ∂Measure.pi (fun _:Fin k=>μ)) ∂μ):=by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc.ne)]
        ac_rfl
      _ ≤ c*(∫⁻y,∫⁻v,f (Fin.cons y v) ∂Measure.pi (fun _:Fin k=>ν) ∂μ):=
        mul_le_mul' le_rfl (lintegral_mono (fun y=>ih _ (hM y)))
      _ = (∫⁻y,∫⁻v,f (Fin.cons y v) ∂Measure.pi (fun _:Fin k=>ν) ∂(c•μ)):=by
        rw [lintegral_smul_measure];rfl
      _ ≤ _:=lintegral_mono' hμ le_rfl

end
end R529
