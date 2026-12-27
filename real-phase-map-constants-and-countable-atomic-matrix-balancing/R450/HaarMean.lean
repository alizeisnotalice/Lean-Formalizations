module

public import R450.HaarFrames
public import Mathlib.MeasureTheory.Integral.Prod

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

def frameProb (𝕜:Type*)[RCLike 𝕜](d e:ℕ):Measure (UG 𝕜 d×UG 𝕜 e):=
  (unitaryProb 𝕜 d).prod (unitaryProb 𝕜 e)
instance frameProb_probability (𝕜:Type*)[RCLike 𝕜](d e:ℕ):IsProbabilityMeasure (frameProb 𝕜 d e):=by
  unfold frameProb
  infer_instance

lemma frameAtom_continuous (hd:r≤d)(he:r≤e):
    Continuous (fun UV:UG 𝕜 d×UG 𝕜 e=>frameAtom hd he UV.1 UV.2):=by
  unfold frameAtom
  fun_prop

lemma continuous_matCLM {m n:Type*}[Fintype m][Fintype n][DecidableEq m][DecidableEq n]:
    Continuous (matCLM (𝕜:=𝕜) (m:=m) (n:=n)) := by
  let L:Matrix m n 𝕜→ₗ[𝕜](EuclideanSpace 𝕜 n→L[𝕜]EuclideanSpace 𝕜 m):=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact L.continuous_of_finiteDimensional

def framePair (hd:r≤d)(he:r≤e)
    (UV:UG 𝕜 d×UG 𝕜 e)(xy:EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)):ℝ:=
  ‖inner 𝕜 xy.2 (matCLM (frameAtom hd he UV.1 UV.2) xy.1)‖

lemma framePair_continuous (hd:r≤d)(he:r≤e):
    Continuous (fun t:(UG 𝕜 d×UG 𝕜 e)×(EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e))=>
      framePair hd he t.1 t.2):=by
  unfold framePair
  apply Continuous.norm
  apply Continuous.inner (continuous_snd.snd)
  exact Continuous.clm_apply (continuous_matCLM.comp ((frameAtom_continuous hd he).comp continuous_fst)) continuous_snd.fst

lemma framePair_bound (hd:r≤d)(he:r≤e)(uv:UG 𝕜 d×UG 𝕜 e)
    (xy:EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)):
    framePair hd he uv xy≤‖xy.1‖*‖xy.2‖:=by
  unfold framePair
  apply (norm_inner_le_norm (𝕜:=𝕜) _ _).trans
  have h:‖matCLM (frameAtom hd he uv.1 uv.2) xy.1‖≤‖xy.1‖:=
    ((matCLM (frameAtom hd he uv.1 uv.2)).le_opNorm xy.1).trans (by
      change ‖frameAtom hd he uv.1 uv.2‖*‖xy.1‖≤_
      simpa using mul_le_mul_of_nonneg_right (frameAtom_norm hd he uv.1 uv.2) (norm_nonneg _))
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (norm_nonneg xy.2)

lemma framePair_integrable_frame (hd:r≤d)(he:r≤e)
    (xy:EuclideanSpace 𝕜 (Fin d)×EuclideanSpace 𝕜 (Fin e)):
    Integrable (fun uv=>framePair hd he uv xy) (frameProb 𝕜 d e):=by
  apply (integrable_const (‖xy.1‖*‖xy.2‖)).mono'
  · exact ((framePair_continuous hd he).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards with uv
    simpa [framePair,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using framePair_bound hd he uv xy

def frameMean (hd:r≤d)(he:r≤e)(x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):ℝ:=
  ∫ uv,framePair hd he uv (x,y) ∂frameProb 𝕜 d e

lemma frameAtom_transform (hd:r≤d)(he:r≤e)(A U:UG 𝕜 d)(D V:UG 𝕜 e):
    frameAtom hd he (A*U) (D*V)=D.val*frameAtom hd he U V*A.valᴴ:=by
  change (D.val*V.val)*centralAtom 𝕜 hd he*(A.val*U.val)ᴴ=D.val*(V.val*centralAtom 𝕜 hd he*U.valᴴ)*A.valᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma framePair_transform (hd:r≤d)(he:r≤e)(A U:UG 𝕜 d)(D V:UG 𝕜 e)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):
    framePair hd he (A*U,D*V) (matCLM A.val x,matCLM D.val y)=framePair hd he (U,V) (x,y):=by
  unfold framePair
  rw [frameAtom_transform]
  congr 1
  change inner 𝕜 (matCLM D.val y) (matCLM (D.val*frameAtom hd he U V*A.valᴴ) (matCLM A.val x))=_
  have hA:matCLM A.valᴴ (matCLM A.val x)=x:=by
    rw [←matCLM_comp,show A.valᴴ*A.val=1 from Unitary.coe_star_mul_self A,matCLM_one]
  rw [matCLM_comp,hA,matCLM_comp,←ContinuousLinearMap.adjoint_inner_right,←matCLM_adjoint,←matCLM_comp,
    show D.valᴴ*D.val=1 from Unitary.coe_star_mul_self D,matCLM_one]

lemma frameMean_invariant (hd:r≤d)(he:r≤e)(A:UG 𝕜 d)(D:UG 𝕜 e)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):
    frameMean hd he (matCLM A.val x) (matCLM D.val y)=frameMean hd he x y:=by
  let P:=Prod.map (fun U:UG 𝕜 d=>A*U) (fun V:UG 𝕜 e=>D*V)
  have hM:MeasurePreserving P (frameProb 𝕜 d e) (frameProb 𝕜 d e):=
    (measurePreserving_mul_left (unitaryProb 𝕜 d) A).prod (measurePreserving_mul_left (unitaryProb 𝕜 e) D)
  have heq:=integral_map (μ:=frameProb 𝕜 d e) hM.measurable.aemeasurable
    (f:=fun uv=>framePair hd he uv (matCLM A.val x,matCLM D.val y))
    (by exact ((framePair_continuous hd he).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  rw [hM.map_eq] at heq
  unfold frameMean
  rw [heq]
  apply integral_congr_ae
  filter_upwards with uv
  exact framePair_transform hd he A uv.1 D uv.2 x y

lemma frameMean_unit {d e r:ℕ}[NeZero d][NeZero e](hd:r≤d)(he:r≤e)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e))(hx:‖x‖=1)(hy:‖y‖=1):
    frameMean hd he x y=frameMean (𝕜:=𝕜) hd he (unitAxis (0:Fin d)) (unitAxis (0:Fin e)):=by
  obtain ⟨A,hA⟩:=unitary_axis 0 x hx
  obtain ⟨D,hD⟩:=unitary_axis 0 y hy
  rw [←hA,←hD,frameMean_invariant]

lemma frameMean_scale (hd:r≤d)(he:r≤e)(a b:𝕜)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):
    frameMean hd he (a•x) (b•y)=‖a‖*‖b‖*frameMean hd he x y:=by
  unfold frameMean framePair
  have heq (uv:UG 𝕜 d×UG 𝕜 e):
      ‖inner 𝕜 (b•y) (matCLM (frameAtom hd he uv.1 uv.2) (a•x))‖=
      ‖a‖*‖b‖*‖inner 𝕜 y (matCLM (frameAtom hd he uv.1 uv.2) x)‖:=by
    rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
    ring
  simp only [heq]
  rw [integral_const_mul]

lemma frameMean_norm_factor [NeZero d][NeZero e](hd:r≤d)(he:r≤e)
    (x:EuclideanSpace 𝕜 (Fin d))(y:EuclideanSpace 𝕜 (Fin e)):
    frameMean hd he x y=‖x‖*‖y‖*frameMean (𝕜:=𝕜) hd he (unitAxis (0:Fin d)) (unitAxis (0:Fin e)):=by
  by_cases hx:x=0
  · simp [hx,frameMean,framePair]
  by_cases hy:y=0
  · simp [hy,frameMean,framePair]
  let x':=(‖x‖:𝕜)⁻¹ • x
  let y':=(‖y‖:𝕜)⁻¹ • y
  have hx':‖x'‖=1:=by
    simp [x',norm_smul,norm_inv,abs_of_nonneg (norm_nonneg _),norm_ne_zero_iff.mpr hx]
  have hy':‖y'‖=1:=by
    simp [y',norm_smul,norm_inv,abs_of_nonneg (norm_nonneg _),norm_ne_zero_iff.mpr hy]
  have hxe:x=(‖x‖:𝕜)•x':=by
    unfold x'
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]
  have hye:y=(‖y‖:𝕜)•y':=by
    unfold y'
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hy),one_smul]
  conv_lhs => rw [hxe,hye,frameMean_scale,frameMean_unit hd he x' y' hx' hy']
  simp [abs_of_nonneg (norm_nonneg _)]

end
end R450
