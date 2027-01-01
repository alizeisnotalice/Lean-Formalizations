module
public import R587.ActualToeplitzMeasurableAdjoint
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder ENNReal Topology
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
set_option maxHeartbeats 1000000

theorem measurableToeplitz_Lp_contraction (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability){p:ℝ}(hp:1<p)
    (hP:MemLp (fun z=>freeTracialNorm τ.realTrace (f z) p) (ENNReal.ofReal p) circleProbability):
    freeTracialNorm (matrixTracialState τ hk).realTrace (measurableToeplitz f) p≤
      (∫z,(freeTracialNorm τ.realTrace (f z) p)^p ∂circleProbability)^(1/p):=by
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:1/p+1/q=1:=by dsimp [q];field_simp;ring
  have hPQ:p.HolderConjugate q:=Real.holderConjugate_iff.mpr ⟨hp,by simpa only [one_div] using hpq⟩
  let σ:=matrixTracialState τ hk
  let C:ℝ:=(∫z,(freeTracialNorm τ.realTrace (f z) p)^p ∂circleProbability)^(1/p)
  have hC:0≤C:=Real.rpow_nonneg (integral_nonneg (fun z=>Real.rpow_nonneg (freeTracialNorm_nonneg τ _ (by linarith)) _)) _
  apply actual_tracial_norm_dual σ _ hp hq hpq hC
  intro Y
  let g:=toeplitzAdjointValue hk (star Y)
  have hg:Continuous g:=(toeplitzAdjointMap hk (star Y)).continuous
  let a:=fun z=>freeTracialNorm τ.realTrace (f z) p
  let b:=fun z=>freeTracialNorm τ.realTrace (g z) q
  have hb0:∀z,0≤b z:=fun z=>freeTracialNorm_nonneg τ _ (by linarith)
  have ha0:∀z,0≤a z:=fun z=>freeTracialNorm_nonneg τ _ (by linarith)
  have hbCont:Continuous b:=(freeTracialNorm_continuous τ (by linarith:0<q)).comp hg
  have hB:MemLp b (ENNReal.ofReal q) circleProbability:=hbCont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  haveI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1:=hPQ.ennrealOfReal
  have hAB:Integrable (fun z=>a z*b z) circleProbability:=hP.integrable_mul hB
  have hF:Integrable (fun z=>τ.complexTrace (f z*g z)) circleProbability:=
    τ.complexTrace.integrable_comp (hf.mul_of_top_left (hg.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) _))
  have hPt:∀z,‖τ.complexTrace (f z*g z)‖≤a z*b z:=by
    intro z
    have H:=actual_tracial_Holder τ (star (f z)) (g z) hp hq hpq
    rw [star_star,freeTracialNorm_star τ _ (by linarith:0<p)] at H
    exact H
  have hAdj:=measurableToeplitz_trace_adjoint τ hk f hf (star Y)
  have hConj:star (σ.complexTrace (measurableToeplitz f*star Y))=σ.complexTrace (star (measurableToeplitz f)*Y):=by
    rw [←σ.star_eq,star_mul,star_star,σ.tracial]
  rw [←hConj]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_star,hAdj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hH:=integral_mul_le_Lp_mul_Lq_of_nonneg hPQ (Eventually.of_forall ha0) (Eventually.of_forall hb0) hP hB
  have hB':(∫z,(b z)^q ∂circleProbability)^(1/q)≤freeTracialNorm σ.realTrace Y q:=by
    have H:=toeplitz_adjoint_tracial_Lp τ hk (star Y) hq
    rw [freeTracialNorm_star σ Y (by linarith:0<q)] at H
    exact H
  exact (integral_mono hF.norm hAB hPt).trans (hH.trans (mul_le_mul_of_nonneg_left hB' hC))

theorem measurableToeplitz_L1_contraction (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability)
    (hP:Integrable (fun z=>freeTracialNorm τ.realTrace (f z) 1) circleProbability):
    freeTracialNorm (matrixTracialState τ hk).realTrace (measurableToeplitz f) 1≤
      ∫z,freeTracialNorm τ.realTrace (f z) 1 ∂circleProbability:=by
  let σ:=matrixTracialState τ hk
  let X:=measurableToeplitz (k:=k) f
  apply le_of_tendsto (traceNorming_one_pair_tendsto σ X)
  filter_upwards [(show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin)] with ε hε
  let Y:=traceNormingElement X 1 ε
  have hY:‖star Y‖≤1:=by rw [norm_star];exact traceNormingElement_one_norm _ hε
  let g:=toeplitzAdjointValue hk (star Y)
  have hg:Continuous g:=(toeplitzAdjointMap hk (star Y)).continuous
  have hF:Integrable (fun z=>τ.complexTrace (f z*g z)) circleProbability:=
    τ.complexTrace.integrable_comp (hf.mul_of_top_left (hg.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) _))
  have hPt:∀z,‖τ.complexTrace (f z*g z)‖≤freeTracialNorm τ.realTrace (f z) 1:=by
    intro z
    exact (actual_tracial_one_pair τ _ _).trans (mul_le_of_le_one_right (freeTracialNorm_nonneg τ _ (by norm_num))
      ((toeplitzAdjointValue_norm hk (star Y) z).trans hY))
  have hAdj:=measurableToeplitz_trace_adjoint τ hk f hf (star Y)
  have hConj:star (σ.complexTrace (X*star Y))=σ.complexTrace (star X*Y):=by
    rw [←σ.star_eq,star_mul,star_star,σ.tracial]
  change (σ.complexTrace (star X*Y)).re≤_
  rw [←hConj]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_star,hAdj]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hF.norm hP hPt)

end R587
