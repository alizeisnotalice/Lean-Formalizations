module
public import R587.ActualSmallSpectralScale
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace Topology ENNReal
open Filter MeasureTheory Set Polynomial

def radialCoord (g:FreeRankTwo):GPPWOp→L[ℝ]ℂ:=
  ((lp.evalCLM ℂ (fun _:FreeRankTwo=>ℂ) 2 g).comp
    (ContinuousLinearMap.apply ℂ (GroupHilbert FreeRankTwo) deltaIdentity)).restrictScalars ℝ

theorem radialCoord_apply (g:FreeRankTwo)(A:GPPWOp):radialCoord g A=(A deltaIdentity) g:=rfl

theorem radialCoeff_shell (m:ℕ)(g:FreeRankTwo):
    (gppwRadialOp m deltaIdentity) g=if g.norm=m then 1 else 0:=by
  rw [←gppwRadialCoeffs_op,groupAlgebraOp_deltaIdentity,gppwRadialCoeffs_apply]
  simp [mem_wordShell]

/-- Every continuous spectral function of the actual adjacency is radial
at its cyclic trace vector. This follows from the genuine radial
polynomial basis and uniform closure, not by assigning equal coefficients. -/
theorem rankTwo_CFC_radial (f:C(gppwSpectrumInterval,ℝ))
    (g h:FreeRankTwo)(hgh:g.norm=h.norm):
    (gppwCFC f deltaIdentity) g=(gppwCFC f deltaIdentity) h:=by
  let T : C(gppwSpectrumInterval,ℝ)→ₗ[ℝ]ℂ:=
    (radialCoord g-radialCoord h).toLinearMap.comp gppwCFC.toAlgHom.toLinearMap
  let A:=Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval
  let U:=T.comp A.toLinearMap
  have hQ (m:ℕ):gppwQ m∈LinearMap.ker U:=by
    change (gppwCFC (A (gppwQ m)) deltaIdentity) g -
      (gppwCFC (A (gppwQ m)) deltaIdentity) h=0
    rw [gppwCFC_polynomial,gppwQ_aeval,radialCoeff_shell,radialCoeff_shell,hgh,sub_self]
  have H:Submodule.span ℝ (Set.range gppwQ)≤LinearMap.ker U:=
    Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩;exact hQ m)
  rw [gppwQ_span] at H
  have hc:IsClosed {f:C(gppwSpectrumInterval,ℝ)|T f=0}:=by
    apply isClosed_eq _ continuous_const
    exact (radialCoord g-radialCoord h).continuous.comp gppwCFC_cont
  have hp:(polynomialFunctions gppwSpectrumInterval:Set C(gppwSpectrumInterval,ℝ))⊆
      {f:C(gppwSpectrumInterval,ℝ)|T f=0}:=by
    rintro _ ⟨q,hq,rfl⟩
    exact H (show q∈(⊤:Submodule ℝ ℝ[X]) from trivial)
  have hf:f∈closure (polynomialFunctions gppwSpectrumInterval:Set C(gppwSpectrumInterval,ℝ)):=by
    change f∈(polynomialFunctions gppwSpectrumInterval).topologicalClosure
    rw [polynomialFunctions.topologicalClosure];trivial
  exact sub_eq_zero.mp (closure_minimal hp hc hf)

theorem spectralProjection_radial (c:ℝ)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp c n x) atTop (𝓝 (Q x)))
    (g h:FreeRankTwo)(hgh:g.norm=h.norm):
    (Q deltaIdentity) g=(Q deltaIdentity) h:=by
  have hg: Tendsto (fun n=>(radialCutoffOp c n deltaIdentity) g) atTop (𝓝 ((Q deltaIdentity) g)):=
    ((lp.evalCLM ℂ (fun _:FreeRankTwo=>ℂ) 2 g).continuous.tendsto _).comp (hQ deltaIdentity)
  have hh: Tendsto (fun n=>(radialCutoffOp c n deltaIdentity) h) atTop (𝓝 ((Q deltaIdentity) h)):=
    ((lp.evalCLM ℂ (fun _:FreeRankTwo=>ℂ) 2 h).continuous.tendsto _).comp (hQ deltaIdentity)
  have he:∀n,(radialCutoffOp c n deltaIdentity) g=(radialCutoffOp c n deltaIdentity) h:=
    fun n=>rankTwo_CFC_radial _ g h hgh
  simp_rw [he] at hg
  exact tendsto_nhds_unique hg hh

theorem radialOp_delta_sum (m:ℕ):gppwRadialOp m deltaIdentity=∑g∈wordShell m,deltaAt g:=by
  apply lp.ext
  funext g
  rw [radialCoeff_shell]
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp [deltaAt,lp.single_apply,Finset.sum_ite_eq',mem_wordShell]

theorem radialOp_inner_column (m:ℕ)(Q:GPPWOp):
    ⟪gppwRadialOp m deltaIdentity,Q deltaIdentity⟫_ℂ=∑g∈wordShell m,(Q deltaIdentity) g:=by
  rw [radialOp_delta_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro g hg
  rw [deltaAt,lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem groupVectorTrace_star (A:GPPWOp):
    groupVectorTrace (star A)=star (groupVectorTrace A):=by
  unfold groupVectorTrace
  change ⟪deltaIdentity,ContinuousLinearMap.adjoint A deltaIdentity⟫_ℂ=_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

theorem rankTwo_CFC_trace_real (f:C(gppwSpectrumInterval,ℝ)):
    groupVectorTrace (gppwCFC f)=((groupVectorTrace (gppwCFC f)).re:ℝ):=by
  have H:=groupVectorTrace_star (gppwCFC f)
  rw [(rankTwo_CFC_selfadjoint f).star_eq] at H
  apply Complex.ext
  · simp
  · have h:=congrArg Complex.im H
    simp at h ⊢
    linarith

end R587
