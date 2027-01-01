module
public import R587.ActualToeplitzL2EntryIntegral
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion
open scoped ENNReal Topology
universe u v
variable {B:Type u}[NormedAddCommGroup B][NormedSpace ℂ B]
variable {Y:Type v}[MeasurableSpace Y]
variable (μ:Measure Y)[IsProbabilityMeasure μ](p:ℝ≥0∞)[Fact (1≤p)]

def timeCompletionEmbedding : Lp B p μ→L[ℂ]Lp (Completion B) p μ:=
  (Completion.toComplL:B→L[ℂ]Completion B).compLpL p μ

theorem timeCompletionEmbedding_isometry : Isometry (timeCompletionEmbedding μ p (B:=B)):=
  ContinuousLinearMap.isometry_compLpL Completion.coe_isometry

theorem timeCompletionEmbedding_coe (f:Lp B p μ):
    (timeCompletionEmbedding μ p f : Y → Completion B)=ᵐ[μ] (fun z=>(f z:Completion B)):=
  (Completion.toComplL:B→L[ℂ]Completion B).coeFn_compLp f

theorem timeCompletionEmbedding_dense (hp:p≠∞):
    DenseRange (timeCompletionEmbedding μ p (B:=B)):=by
  classical
  let e:=timeCompletionEmbedding μ p (B:=B)
  intro f
  change f∈closure (range e)
  refine (Lp.simpleFunc.denseRange hp).induction_on (p:=fun g:Lp (Completion B) p μ=>g∈closure (range e)) f isClosed_closure ?_
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ:=ε/2
  have hδ:0<δ:=by unfold δ;positivity
  have hchoice:∀v:Completion B,∃b:B,dist (b:Completion B) v<δ:=by
    intro v
    have H:=Completion.denseRange_coe v
    obtain ⟨x,hx,hxv⟩:=Metric.mem_closure_iff.mp H δ hδ
    obtain ⟨b,rfl⟩:=hx
    exact ⟨b,by simpa [dist_comm] using hxv⟩
  choose a ha using hchoice
  let s:SimpleFunc Y B:=(Lp.simpleFunc.toSimpleFunc g).map a
  let hS:=s.memLp_of_isFiniteMeasure p μ
  let x:=hS.toLp s
  refine ⟨e x,⟨x,rfl⟩,?_⟩
  have hB:∀ᵐz∂μ,‖((e x) - (g:Lp (Completion B) p μ)) z‖≤δ:=by
    filter_upwards [Lp.coeFn_sub (e x) (g:Lp (Completion B) p μ),
      timeCompletionEmbedding_coe μ p x,hS.coeFn_toLp,Lp.simpleFunc.toSimpleFunc_eq_toFun g] with z hs he hx hg
    rw [hs]
    change ‖e x z-(g:Lp (Completion B) p μ) z‖≤δ
    change (e x) z= (x z:Completion B) at he
    rw [he,hx,←hg]
    change ‖(a (Lp.simpleFunc.toSimpleFunc g z):Completion B)-Lp.simpleFunc.toSimpleFunc g z‖≤δ
    exact (by rw [←dist_eq_norm];exact (ha _).le)
  have H:=Lp.norm_le_of_ae_bound hδ.le hB
  have hN:‖e x-(g:Lp (Completion B) p μ)‖≤δ:=by simpa [measureUnivNNReal,measure_univ] using H
  rw [dist_comm,dist_eq_norm]
  exact hN.trans_lt (by unfold δ;linarith)

def realizeTimeCompletion : Completion (Lp B p μ)→L[ℂ]Lp (Completion B) p μ:=
  (timeCompletionEmbedding μ p (B:=B)).fromCompletion

theorem realizeTimeCompletion_on_coe (f:Lp B p μ):
    realizeTimeCompletion μ p (f:Completion (Lp B p μ))=timeCompletionEmbedding μ p f:=by
  rw [realizeTimeCompletion,ContinuousLinearMap.fromCompletion_apply_coe]

theorem realizeTimeCompletion_norm (f:Completion (Lp B p μ)):
    ‖realizeTimeCompletion μ p f‖=‖f‖:=by
  induction f using Completion.induction_on with
  | hp=>exact isClosed_eq (by fun_prop) continuous_norm
  | ih f=>
    rw [realizeTimeCompletion_on_coe,Completion.norm_coe]
    have H:=(timeCompletionEmbedding_isometry μ p (B:=B)).dist_eq f 0
    simpa [dist_eq_norm] using H

theorem realizeTimeCompletion_isometry :Isometry (realizeTimeCompletion μ p (B:=B)):=by
  intro x y
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,←map_sub,realizeTimeCompletion_norm]

/-- The abstract completion of finite operator-valued time data is exactly
the full Bochner Lp of the completed tracial space. No additional
approximability or separability assumption on original fields. -/
theorem realizeTimeCompletion_surjective (hp:p≠∞):
    Function.Surjective (realizeTimeCompletion μ p (B:=B)):=by
  have hd:=timeCompletionEmbedding_dense μ p (B:=B) hp
  have hi:=realizeTimeCompletion_isometry μ p (B:=B)
  have hclosed:IsClosed (range (realizeTimeCompletion μ p (B:=B))):=hi.isClosedEmbedding.isClosed_range
  have hSub:range (timeCompletionEmbedding μ p (B:=B))⊆range (realizeTimeCompletion μ p (B:=B)):=by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x:Completion (Lp B p μ)),realizeTimeCompletion_on_coe μ p x⟩
  intro y
  apply (closure_minimal hSub hclosed)
  exact hd y

end R587
