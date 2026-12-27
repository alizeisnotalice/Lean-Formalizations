module

public import R450.HaarMean

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {d e r:ℕ}

def gaussProd (𝕜:Type*)[RCLike 𝕜](d e:ℕ):Measure (EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)):=
  (gaussian 𝕜 (Fin d)).prod (gaussian 𝕜 (Fin e))
instance gaussProd_probability (𝕜:Type*)[RCLike 𝕜](d e:ℕ):IsProbabilityMeasure (gaussProd 𝕜 d e):=by
  unfold gaussProd
  infer_instance

lemma gaussProd_norm_integrable (𝕜:Type*)[RCLike 𝕜](d e:ℕ):
    Integrable (fun xy:EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)=>‖xy.1‖*‖xy.2‖) (gaussProd 𝕜 d e):=
  (gaussian_norm_integrable 𝕜 (Fin d)).mul_prod (gaussian_norm_integrable 𝕜 (Fin e))

lemma framePair_integrable_joint (hd:r≤d)(he:r≤e):
    Integrable (fun t:(UG 𝕜 d×UG 𝕜 e)×(EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e))=>
      framePair hd he t.1 t.2) ((frameProb 𝕜 d e).prod (gaussProd 𝕜 d e)) := by
  apply ((gaussProd_norm_integrable 𝕜 d e).comp_snd (frameProb 𝕜 d e)).mono'
  · exact (framePair_continuous hd he).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤framePair hd he t.1 t.2 from norm_nonneg _)]
    exact framePair_bound hd he t.1 t.2

lemma prefix_rot_gram (h:r≤d)(U:UG 𝕜 d):
    (prefixRows 𝕜 h*U.valᴴ)*(prefixRows 𝕜 h*U.valᴴ)ᴴ=1:=by
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    prefixRows 𝕜 h*U.valᴴ*(U.val*(prefixRows 𝕜 h)ᴴ)
      =prefixRows 𝕜 h*(U.valᴴ*U.val)*(prefixRows 𝕜 h)ᴴ:=by simp only [Matrix.mul_assoc]
    _=1:=by rw [show U.valᴴ*U.val=1 from Unitary.coe_star_mul_self U,Matrix.mul_one,prefixRows_gram]

lemma framePair_projection (hd:r≤d)(he:r≤e)(U:UG 𝕜 d)(V:UG 𝕜 e)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):
    framePair hd he (U,V) (x,y)=
      ‖inner 𝕜 (matCLM (prefixRows 𝕜 he*V.valᴴ) y) (matCLM (prefixRows 𝕜 hd*U.valᴴ) x)‖:=by
  change ‖inner 𝕜 y (matCLM (frameAtom hd he U V) x)‖=_
  have hA:frameAtom hd he U V=(prefixRows 𝕜 he*V.valᴴ)ᴴ*(prefixRows 𝕜 hd*U.valᴴ):=by
    simp [frameAtom,centralAtom,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hA,matCLM_comp,matCLM_adjoint,ContinuousLinearMap.adjoint_inner_right]

lemma gaussian_product_inner (𝕜:Type*)[RCLike 𝕜](r:ℕ):
    (∫xy:EuclideanSpace 𝕜 (Fin r)×EuclideanSpace 𝕜 (Fin r),‖inner 𝕜 xy.2 xy.1‖ ∂gaussProd 𝕜 r r)=
      gammaMean 𝕜 1*gammaMean 𝕜 r:=by
  have hI:Integrable (fun xy:EuclideanSpace 𝕜 (Fin r)×EuclideanSpace 𝕜 (Fin r)=>‖inner 𝕜 xy.2 xy.1‖) (gaussProd 𝕜 r r):=by
    apply (gaussProd_norm_integrable 𝕜 r r).mono'
    · fun_prop
    · filter_upwards with xy
      simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm] using norm_inner_le_norm (𝕜:=𝕜) xy.2 xy.1
  unfold gaussProd at hI ⊢
  rw [integral_prod _ hI]
  have he (x:EuclideanSpace 𝕜 (Fin r)):
      (∫y,‖inner 𝕜 y x‖ ∂gaussian 𝕜 (Fin r))=gammaMean 𝕜 1*‖x‖:=by
    simp_rw [norm_inner_symm (𝕜:=𝕜) _ x]
    exact gaussian_scalar_moment x
  simp_rw [he]
  exact integral_const_mul _ _

lemma frame_gaussian_mean (hd:r≤d)(he:r≤e)(uv:UG 𝕜 d×UG 𝕜 e):
    (∫xy,framePair hd he uv xy ∂gaussProd 𝕜 d e)=gammaMean 𝕜 1*gammaMean 𝕜 r:=by
  have hx:=gaussian_coisometry (prefixRows 𝕜 hd*uv.1.valᴴ) (prefix_rot_gram hd uv.1)
  have hy:=gaussian_coisometry (prefixRows 𝕜 he*uv.2.valᴴ) (prefix_rot_gram he uv.2)
  have hM:=hx.prod hy
  have H:=integral_map (μ:=gaussProd 𝕜 d e) hM.measurable.aemeasurable
    (f:=fun xy:EuclideanSpace 𝕜 (Fin r)×EuclideanSpace 𝕜 (Fin r)=>‖inner 𝕜 xy.2 xy.1‖)
    (by fun_prop)
  have hEq:Measure.map (Prod.map (matCLM (prefixRows 𝕜 hd*uv.1.valᴴ)) (matCLM (prefixRows 𝕜 he*uv.2.valᴴ))) (gaussProd 𝕜 d e)=gaussProd 𝕜 r r:=hM.map_eq
  rw [hEq,gaussian_product_inner] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards with xy
  exact framePair_projection hd he uv.1 uv.2 xy.1 xy.2

/-- Haar mean evaluated by integrating first in the two independent actual
Gaussian vectors and then exchanging integrals. No independence of angular
and radial parts is used as an assumption. -/
theorem actual_haar_mean [NeZero d][NeZero e](hd:r≤d)(he:r≤e):
    ∀x:EuclideanSpace 𝕜 (Fin d),∀y:EuclideanSpace 𝕜 (Fin e),
    frameMean hd he x y=‖x‖*‖y‖*(gammaMean 𝕜 1*gammaMean 𝕜 r/(gammaMean 𝕜 d*gammaMean 𝕜 e)):=by
  let f:=fun t:(UG 𝕜 d×UG 𝕜 e)×(EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e))=>framePair hd he t.1 t.2
  let M:=frameMean (𝕜:=𝕜) hd he (unitAxis (0:Fin d)) (unitAxis (0:Fin e))
  have hI:=framePair_integrable_joint (𝕜:=𝕜) hd he
  have h1: (∫t,f t ∂(frameProb 𝕜 d e).prod (gaussProd 𝕜 d e))=gammaMean 𝕜 1*gammaMean 𝕜 r:=by
    rw [integral_prod _ hI]
    have heq:(fun uv:UG 𝕜 d×UG 𝕜 e=>∫xy,f (uv,xy) ∂gaussProd 𝕜 d e)=
        fun _=>gammaMean 𝕜 1*gammaMean 𝕜 r:=funext (frame_gaussian_mean hd he)
    change (∫uv,(fun uv=>∫xy,f (uv,xy) ∂gaussProd 𝕜 d e) uv ∂frameProb 𝕜 d e)=_
    rw [heq]
    simp
  have h2: (∫t,f t ∂(frameProb 𝕜 d e).prod (gaussProd 𝕜 d e))=
      gammaMean 𝕜 d*gammaMean 𝕜 e*M:=by
    rw [integral_prod_symm _ hI]
    change (∫xy,frameMean hd he xy.1 xy.2 ∂gaussProd 𝕜 d e)=_
    have heq:(fun xy:EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)=>frameMean hd he xy.1 xy.2)=
        fun xy=>‖xy.1‖*‖xy.2‖*M:=funext fun xy=>frameMean_norm_factor hd he xy.1 xy.2
    rw [heq,integral_mul_const]
    unfold gaussProd
    rw [integral_prod_mul]
    rfl
  have hgd:0<gammaMean 𝕜 d:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hge:0<gammaMean 𝕜 e:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))
  have hM:M=gammaMean 𝕜 1*gammaMean 𝕜 r/(gammaMean 𝕜 d*gammaMean 𝕜 e):=
    (eq_div_iff (mul_pos hgd hge).ne').mpr (by rw [←h1,h2];ring)
  intro x y
  rw [frameMean_norm_factor hd he]
  change _*_*M=_
  rw [hM]

end
end R450
