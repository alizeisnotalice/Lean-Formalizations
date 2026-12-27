module

public import R450.HaarTrace
public import R450.GammaConstants

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {d e r:ℕ}

def frameAvg (𝕜:Type*)[RCLike 𝕜](d e r:ℕ):ℝ:=gammaMean 𝕜 1*gammaMean 𝕜 r/(gammaMean 𝕜 d*gammaMean 𝕜 e)
def frameTrace (d e r:ℕ):ℝ:=r/(√(d:ℝ)*√(e:ℝ))

lemma frameAvg_pos [NeZero d][NeZero e][NeZero r]:0<frameAvg 𝕜 d e r:=by
  unfold frameAvg
  have hD:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hE:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))
  have hR:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hB:=gammaMean_pos 𝕜 (by norm_num:0<1)
  positivity

lemma frameTrace_pos [NeZero d][NeZero e][NeZero r]:0<frameTrace d e r:=by
  unfold frameTrace
  have hD:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hE:0<(e:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  have hR:0<(r:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  positivity

lemma sharpConst_eq_trace_avg [NeZero d][NeZero e][NeZero r]:
    sharpConst 𝕜 d e r=frameTrace d e r/frameAvg 𝕜 d e r:=by
  have hD:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hE:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))
  have hR:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hB:=gammaMean_pos 𝕜 (by norm_num:0<1)
  have hd:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have he:0<(e:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  unfold sharpConst frameTrace frameAvg radialRatio
  field_simp [(Real.sqrt_pos.mpr hd).ne',(Real.sqrt_pos.mpr he).ne',hD.ne',hE.ne',hR.ne',hB.ne']

lemma pair_lipschitz (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e))
    (A B:Matrix (Fin e) (Fin d) 𝕜)(hx:‖x‖=1)(hy:‖y‖=1):
    ‖inner 𝕜 y (matCLM A x)‖≤‖inner 𝕜 y (matCLM B x)‖+dist A B:=by
  have he:inner 𝕜 y (matCLM A x)=inner 𝕜 y (matCLM B x)+inner 𝕜 y (matCLM (A-B) x):=by
    rw [show matCLM (A-B)=matCLM A-matCLM B by simp [matCLM]]
    simp [inner_sub_right]
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [dist_eq_norm]
  exact (norm_inner_le_norm (𝕜:=𝕜) _ _).trans (by
    rw [hy,one_mul]
    exact ((matCLM (A-B)).le_opNorm x).trans_eq (by rw [hx,mul_one];rfl))

/-- Actual finite Haar quadrature witnesses of the sharp dimensional bound.
The mass weights are genuine probabilities of finite measurable cells. -/
theorem finite_sharp_witness [NeZero d][NeZero e][NeZero r](hd:r≤d)(he:r≤e)
    {δ:ℝ}(hδ:0<δ):
    ∃N:ℕ,∃T:Fin N→Matrix (Fin e) (Fin d) 𝕜,
      (∀i,(T i).rank≤r) ∧ phaseNorm T≤ENNReal.ofReal (frameAvg 𝕜 d e r+δ) ∧
      ENNReal.ofReal (frameTrace d e r)≤ cbNorm T:=by
  let A:=fun uv:UG 𝕜 d×UG 𝕜 e=>frameAtom hd he uv.1 uv.2
  obtain ⟨N,c,w,hw,hws,hQuad⟩:=compact_quadrature (frameProb 𝕜 d e) A (frameAtom_continuous hd he) hδ
  let T:Fin N→Matrix (Fin e) (Fin d) 𝕜:=fun i=>w i • A (c i)
  have hRank:∀i,(T i).rank≤r:=by
    intro i
    have heq:T i=((w i:ℝ):𝕜)•A (c i):=RCLike.real_smul_eq_coe_smul (K:=𝕜) _ _
    rw [heq]
    rw [←show (((w i:ℝ):𝕜)•(1:Matrix (Fin e) (Fin e) 𝕜))*A (c i)=((w i:ℝ):𝕜)•A (c i) by rw [Matrix.smul_mul,Matrix.one_mul]]
    exact (Matrix.rank_mul_le_right _ _).trans (frameAtom_rank hd he (c i).1 (c i).2)
  refine ⟨N,T,hRank,?_,?_⟩
  · apply phaseNorm_le_of_pair_bound T (add_nonneg (frameAvg_pos (𝕜:=𝕜)).le hδ.le)
    intro x y hx hy
    let g:=fun B:Matrix (Fin e) (Fin d) 𝕜=>‖inner 𝕜 y (matCLM B x)‖
    have hI:Integrable (fun uv=>g (A uv)) (frameProb 𝕜 d e):=framePair_integrable_frame hd he (x,y)
    have h:=hQuad g hI (fun i z hz=>(pair_lipschitz x y (A (c i)) (A z) hx hy).trans
      (add_le_add_right (by rw [dist_comm];exact hz.le) _))
    have hTerm (i:Fin N):‖inner 𝕜 y (matCLM (T i) x)‖=w i*g (A (c i)):=by
      change ‖inner 𝕜 y (matCLM (w i•A (c i)) x)‖=_
      have heq:matCLM (w i•A (c i))=((w i:ℝ):𝕜)•matCLM (A (c i)):=by
        rw [show w i•A (c i)=((w i:ℝ):𝕜)•A (c i) from RCLike.real_smul_eq_coe_smul (K:=𝕜) _ _]
        simp only [matCLM,map_smul]
      rw [heq]
      change ‖inner 𝕜 y (((w i:ℝ):𝕜)•matCLM (A (c i)) x)‖=w i*‖inner 𝕜 y (matCLM (A (c i)) x)‖
      rw [inner_smul_right,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (hw i)]
    simp_rw [hTerm]
    change (∑i,w i*g (A (c i)))≤ frameAvg 𝕜 d e r+δ
    change (∑i,w i*g (A (c i)))≤ frameMean hd he x y+δ at h
    rw [actual_haar_mean hd he,hx,hy,one_mul,one_mul] at h
    exact h
  · have hD:=uniformDensity_density (𝕜:=𝕜) (d:=d)
    have hE:=uniformDensity_density (𝕜:=𝕜) (d:=e)
    have h:=densityMass_le_cbNorm T _ _ hD hE
    have heq:densityMass T (uniformDensity 𝕜 d) (uniformDensity 𝕜 e)=frameTrace d e r:=by
      unfold densityMass
      simp_rw [show ∀i,T i=w i•frameAtom hd he (c i).1 (c i).2 from fun i=>rfl,
        frameAtom_density_trace hd he _ _ (hw _)]
      unfold frameTrace
      rw [←Finset.sum_div,←Finset.sum_mul,hws,one_mul]
    rwa [heq] at h

end
end R450
