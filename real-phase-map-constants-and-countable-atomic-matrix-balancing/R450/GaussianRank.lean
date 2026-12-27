module

public import R450.GaussianDiagonal

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m p:Type*}[Fintype n][Fintype m][Fintype p][DecidableEq n][DecidableEq m][DecidableEq p]

/-- The true diagonal average after retaining the support of the coefficients.
The deleted zero coordinates need not have positive Gaussian variance. -/
lemma gaussian_diag_supported (e:p↪n)(s:n→ℝ)(hs:∀j,j∉Set.range e→s j=0):
    (∫x,diagLength (𝕜:=𝕜) s x ∂gaussian 𝕜 n)=
      ∫x,diagLength (𝕜:=𝕜) (s∘e) x ∂gaussian 𝕜 p:=by
  let T:=fun x:EuclideanSpace 𝕜 n=>WithLp.toLp 2 (fun i=>x (e i))
  have hM:=gaussian_embedding_projection (𝕜:=𝕜) e
  rw [←hM.map_eq,integral_map hM.measurable.aemeasurable (by
    exact ((matCLM (rdiag (s∘e):Matrix p p 𝕜)).continuous.norm).aestronglyMeasurable)]
  congr 1
  funext x
  rw [diagLength_eq_sqrt,diagLength_eq_sqrt]
  congr 1
  classical
  change (∑i,s i^2*‖x i‖^2)=∑i:p,s (e i)^2*‖x (e i)‖^2
  rw [←Finset.sum_map Finset.univ e (fun i=>s i^2*‖x i‖^2)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj hj'
  have hnot:j∉Set.range e:=by simpa using hj'
  simp [hs j hnot]

lemma extend_diagonal (e:p↪n)(t:p→ℝ):
    ∃s:n→ℝ,(∀i,s (e i)=t i) ∧ (∀j,j∉Set.range e→s j=0) ∧
      (∑j,s j)=(∑i,t i) ∧ ((∀i,0 ≤ t i)→∀j,0 ≤ s j):=by
  classical
  let s:n→ℝ:=fun j=>∑i,if e i=j then t i else 0
  refine ⟨s,?_,?_,?_,?_⟩
  · intro i
    simp [s,e.injective.eq_iff]
  · intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun h=>hj ⟨i,h⟩)
  · unfold s
    rw [Finset.sum_comm]
    simp
  · intro ht j
    apply Finset.sum_nonneg
    intro i hi
    split
    · exact ht i
    · exact le_refl _

theorem gaussian_diagonal_rank {d r:ℕ}[NeZero r](s:Fin d→ℝ)(hs:∀i,0 ≤ s i)
    (hcard:Fintype.card {i:Fin d//s i≠0}≤r):
    gammaMean 𝕜 r/(r:ℝ)*(∑i,s i)≤∫ x,diagLength (𝕜:=𝕜) s x ∂gaussian 𝕜 (Fin d):=by
  classical
  let P:Type:= {i:Fin d//s i≠0}
  let e:P↪Fin d:=⟨Subtype.val,Subtype.val_injective⟩
  let f:P↪Fin r:=(Fintype.equivFin P).toEmbedding.trans ⟨Fin.castLE hcard,Fin.castLE_injective _⟩
  obtain ⟨t,ht,hzero,hsum,hpos⟩:=extend_diagonal f (s∘e)
  have hs0:∀j,j∉Set.range e→s j=0:=by
    intro j h
    by_contra hj
    exact h ⟨⟨j,hj⟩,rfl⟩
  have hs1:(∑i:Fin d,s i)=∑i:P,s (e i):=by
    rw [←Finset.sum_map Finset.univ e s]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hj'
    exact hs0 j (by simpa using hj')
  have heq:(s∘e)=(t∘f):=by funext i;exact (ht i).symm
  change (∑j,t j)=∑i:P,s (e i) at hsum
  rw [gaussian_diag_supported e s hs0,heq,←gaussian_diag_supported f t hzero,hs1,←hsum]
  exact gaussian_diagonal_lower t (hpos (fun i=>hs (e i)))

lemma gram_norm_eq {A:Matrix m n 𝕜}{B:Matrix p n 𝕜}(h:Aᴴ*A=Bᴴ*B)(x:EuclideanSpace 𝕜 n):
    ‖matCLM A x‖=‖matCLM B x‖:=by
  have he:‖matCLM A x‖^2=‖matCLM B x‖^2:=by
    rw [←inner_self_eq_norm_sq (𝕜:=𝕜),←inner_self_eq_norm_sq (𝕜:=𝕜)]
    -- inner self equals the quadratic form of the Gram matrix
    rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.adjoint_inner_right]
    rw [←matCLM_adjoint,←matCLM_adjoint,←matCLM_comp,←matCLM_comp,h]
  nlinarith [norm_nonneg (matCLM A x),norm_nonneg (matCLM B x)]

/-- Spectral diagonalization of the genuine Gaussian expected operator norm. -/
lemma gaussian_spectral_length (B:Matrix m (Fin d) 𝕜):
    (∫x,‖matCLM B x‖ ∂gaussian 𝕜 (Fin d))=
      ∫x,diagLength (𝕜:=𝕜) (fun i=>√((Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i)) x
        ∂gaussian 𝕜 (Fin d):=by
  let H:=Matrix.isHermitian_conjTranspose_mul_self B
  let Q:=H.eigenvectorUnitary
  let s:=fun i=>√(H.eigenvalues i)
  let S:Matrix (Fin d) (Fin d) 𝕜:=rdiag s
  have hQ1:(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*Q=1:=Unitary.coe_star_mul_self Q
  have hQ2:(Q:Matrix (Fin d) (Fin d) 𝕜)*(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ=1:=Unitary.coe_mul_star_self Q
  have hspec:Bᴴ*B=(Q:Matrix (Fin d) (Fin d) 𝕜)*rdiag H.eigenvalues*(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ:=by
    simpa only [rdiag,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Q,Function.comp_def] using H.spectral_theorem
  have hGram:(B*(Q:Matrix (Fin d) (Fin d) 𝕜))ᴴ*(B*(Q:Matrix (Fin d) (Fin d) 𝕜))=Sᴴ*S:=by
    simp only [Matrix.conjTranspose_mul]
    calc
      (Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*Bᴴ*(B*(Q:Matrix (Fin d) (Fin d) 𝕜))=(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*(Bᴴ*B)*(Q:Matrix (Fin d) (Fin d) 𝕜):=by simp only [Matrix.mul_assoc]
      _=rdiag H.eigenvalues:=by
        calc
          _=(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*((Q:Matrix (Fin d) (Fin d) 𝕜)*rdiag H.eigenvalues*(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ)*(Q:Matrix (Fin d) (Fin d) 𝕜):=
            congrArg (fun Z=> (Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*Z*(Q:Matrix (Fin d) (Fin d) 𝕜)) hspec
          (Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*((Q:Matrix (Fin d) (Fin d) 𝕜)*rdiag H.eigenvalues*(Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ)*(Q:Matrix (Fin d) (Fin d) 𝕜)
            =((Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*(Q:Matrix (Fin d) (Fin d) 𝕜))*rdiag H.eigenvalues*((Q:Matrix (Fin d) (Fin d) 𝕜)ᴴ*(Q:Matrix (Fin d) (Fin d) 𝕜)):=by simp only [Matrix.mul_assoc]
          _=_:=by simp [hQ1]
      _=Sᴴ*S:=by
        rw [show S=rdiag s from rfl,rdiag_hermitian,rdiag_mul]
        congr 1
        funext i
        exact (Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i)).symm
  have hp:=gaussian_coisometry (Q:Matrix (Fin d) (Fin d) 𝕜) hQ2
  have hi:=integral_map (μ:=gaussian 𝕜 (Fin d)) hp.measurable.aemeasurable
    (f:=fun x=>‖matCLM B x‖) (matCLM B).continuous.norm.aestronglyMeasurable
  rw [hp.map_eq] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards with x
  change ‖matCLM B (matCLM (Q:Matrix (Fin d) (Fin d) 𝕜) x)‖=‖matCLM S x‖
  rw [←matCLM_comp]
  exact gram_norm_eq hGram x

theorem gaussian_rank_lower {d r:ℕ}[NeZero r](B:Matrix m (Fin d) 𝕜)(hRank:B.rank≤r):
    gammaMean 𝕜 r/(r:ℝ)*traceNorm B≤∫x,‖matCLM B x‖ ∂gaussian 𝕜 (Fin d):=by
  rw [gaussian_spectral_length,traceNorm_spectral]
  apply gaussian_diagonal_rank _ (fun i=>Real.sqrt_nonneg _) 
  have hr: (Bᴴ*B).rank=B.rank:=Matrix.rank_conjTranspose_mul_self B
  rw [(Matrix.isHermitian_conjTranspose_mul_self B).rank_eq_card_non_zero_eigs] at hr
  have hEq: {i:Fin d//√((Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i)≠0}≃
      {i:Fin d//(Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i≠0}:=
    Equiv.subtypeEquivRight (fun i=>by
      rw [Real.sqrt_ne_zero (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i)])
  rw [Fintype.card_congr hEq,hr]
  exact hRank

end
end R450
