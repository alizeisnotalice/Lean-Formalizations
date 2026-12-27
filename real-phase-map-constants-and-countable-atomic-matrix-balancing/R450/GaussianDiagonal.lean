module

public import R450.GaussianLaw
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m:Type*}[Fintype n][Fintype m][DecidableEq n][DecidableEq m]

def diagLength (s:n→ℝ)(x:EuclideanSpace 𝕜 n):ℝ:=
  ‖matCLM (rdiag s) x‖
lemma diagLength_eq_sqrt (s:n→ℝ)(x:EuclideanSpace 𝕜 n):
    diagLength s x=√(∑ i,s i^2*‖x i‖^2):=by
  rw [diagLength,PiLp.norm_eq_of_L2,matCLM_mulVec]
  simp [rdiag,Matrix.mulVec_diagonal,norm_mul,mul_pow,sq_abs]

lemma diagLength_integrable (s:n→ℝ):
    Integrable (diagLength (𝕜:=𝕜) s) (gaussian 𝕜 n):=
  gaussian_mat_integrable (rdiag s)

lemma embeddingRows_apply_vec (e:n↪m)(x:EuclideanSpace 𝕜 m)(i:n):
    matCLM (embeddingRows e) x i=x (e i):=by
  rw [matCLM_mulVec]
  simp [embeddingRows,Matrix.mulVec,dotProduct]

lemma gaussian_embedding_projection (e:n↪m):
    MeasurePreserving (fun x:EuclideanSpace 𝕜 m=>WithLp.toLp 2 (fun i=>x (e i))) (gaussian 𝕜 m) (gaussian 𝕜 n):=by
  convert gaussian_coisometry (embeddingRows (𝕜:=𝕜) e) (embeddingRows_gram e) using 1
  funext x
  ext i
  exact (embeddingRows_apply_vec e x i).symm

lemma diagLength_shift {d:ℕ} [NeZero d] (s:Fin d→ℝ)(k:Fin d):
    (∫x,diagLength (𝕜:=𝕜) (fun i=>s (i+k)) x ∂gaussian 𝕜 (Fin d))=
      ∫ x,diagLength s x ∂gaussian 𝕜 (Fin d):=by
  let e:Fin d≃Fin d:=Equiv.addRight k
  have hp:=gaussian_embedding_projection (𝕜:=𝕜) e.symm.toEmbedding
  -- Work directly with the pushforward formula; the permutation is measurable.
  have H:=integral_map (μ:=gaussian 𝕜 (Fin d)) hp.measurable.aemeasurable (f:=diagLength (𝕜:=𝕜) s)
    ((matCLM (rdiag s:Matrix (Fin d) (Fin d) 𝕜)).continuous.norm.aestronglyMeasurable)
  rw [hp.map_eq] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards with x
  rw [diagLength_eq_sqrt,diagLength_eq_sqrt]
  congr 1
  calc
    (∑ i,s (i+k)^2*‖x i‖^2)=∑ i,s (e i)^2*‖x (e.symm (e i))‖^2:=by simp [e]
    _=∑ i,s i^2*‖x (e.symm i)‖^2:=Equiv.sum_comp e (fun i=>s i^2*‖x (e.symm i)‖^2)

lemma sum_shift {d:ℕ}[NeZero d](s:Fin d→ℝ)(i:Fin d):
    (∑k,s (i+k))=∑k,s k:=Equiv.sum_comp (Equiv.addLeft i) s

lemma diagLength_one (x:EuclideanSpace 𝕜 n):
    diagLength (fun _ : n=>1) x=‖x‖ := by
  rw [diagLength,show (rdiag (fun _:n=>1):Matrix n n 𝕜)=1 by simp [rdiag],matCLM_one]

/-- True Gaussian lower bound for a diagonal family with arbitrary zeros. -/
theorem gaussian_diagonal_lower {d:ℕ}[NeZero d](s:Fin d→ℝ)(hs:∀i,0 ≤ s i):
    gammaMean 𝕜 d/(d:ℝ)*(∑i,s i)≤∫x,diagLength (𝕜:=𝕜) s x ∂gaussian 𝕜 (Fin d):=by
  let S:=∑i,s i
  have hS:0≤S:=Finset.sum_nonneg fun i _=>hs i
  have hd:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hpoint (x:EuclideanSpace 𝕜 (Fin d)):
      S*‖x‖≤∑k:Fin d,diagLength (fun i=>s (i+k)) x := by
    have he:(S:𝕜) • x=∑k:Fin d,matCLM (rdiag (fun i=>s (i+k))) x:=by
      ext i
      let proj:=PiLp.projₗ (𝕜:=𝕜) 2 (fun _:Fin d=>𝕜) i
      change (S:𝕜)*x i=proj (∑k:Fin d,matCLM (rdiag (fun j=>s (j+k))) x)
      rw [map_sum]
      simp only [proj,PiLp.projₗ_apply,matCLM_mulVec,WithLp.ofLp_toLp,rdiag,Matrix.mulVec_diagonal,←Finset.sum_mul,←RCLike.ofReal_sum,sum_shift,S]
    calc
      _=‖(S:𝕜) • x‖:=by rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg hS]
      _=‖∑k:Fin d,matCLM (rdiag (fun i=>s (i+k))) x‖:=by rw [he]
      _≤_:=norm_sum_le _ _
  have H:=integral_mono ((gaussian_norm_integrable 𝕜 (Fin d)).const_mul S)
    (integrable_finsetSum _ fun k _=>diagLength_integrable (𝕜:=𝕜) (fun i=>s (i+k))) hpoint
  rw [integral_const_mul,integral_finsetSum] at H
  · simp only [diagLength_shift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    change S*gammaMean 𝕜 d≤_ at H
    -- Finish after dividing the symmetric average by the positive number of shifts.
    have hh: S*gammaMean 𝕜 d/(d:ℝ)≤∫x,diagLength (𝕜:=𝕜) s x ∂gaussian 𝕜 (Fin d):=
      (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using H)
    convert hh using 1
    ring
  · intro k hk
    exact diagLength_integrable _

/-- True Gaussian upper bound for a positive diagonal density of trace one. -/
theorem gaussian_diagonal_upper {d:ℕ}[NeZero d](a:Fin d→ℝ)(ha:∀i,0 ≤ a i)(htrace:∑i,a i=1):
    (∫x,diagLength (𝕜:=𝕜) (fun i=>√(a i)) x ∂gaussian 𝕜 (Fin d))≤gammaMean 𝕜 d/√(d:ℝ):=by
  have hd:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let w:ℝ:=(d:ℝ)⁻¹
  have hw:0<w:=inv_pos.mpr hd
  have hweights:(∑_:Fin d,w)=1:=by simp [w,nsmul_eq_mul,hd.ne']
  have hpoint (x:EuclideanSpace 𝕜 (Fin d)):
      (∑k:Fin d,w*diagLength (fun i=>√(a (i+k))) x)≤√w*‖x‖:=by
    let p:Fin d→ℝ:=fun k=>∑i,a (i+k)*‖x i‖^2
    have hp:∀k,0 ≤ p k:=fun k=>Finset.sum_nonneg fun i _=>mul_nonneg (ha _) (sq_nonneg _)
    have H := (Real.strictConcaveOn_sqrt.concaveOn).le_map_sum
      (t := (Finset.univ : Finset (Fin d))) (w := fun _ : Fin d => w) (p := p)
      (fun _ _=>hw.le) hweights (fun k _=>hp k)
    have he (k:Fin d):diagLength (fun i=>√(a (i+k))) x=√(p k):=by
      rw [diagLength_eq_sqrt]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.sq_sqrt (ha _)]
    have hsum:(∑k:Fin d,w•p k)=w*∑i,‖x i‖^2:=by
      change (∑k:Fin d,w*∑i,a (i+k)*‖x i‖^2)=_
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_mul,sum_shift,htrace,one_mul]
    rw [hsum,Real.sqrt_mul hw.le] at H
    rw [PiLp.norm_eq_of_L2]
    simpa only [he,smul_eq_mul] using H
  have H:=integral_mono
    (integrable_finsetSum _ fun k _=>(diagLength_integrable (𝕜:=𝕜) (fun i=>√(a (i+k)))).const_mul w)
    ((gaussian_norm_integrable 𝕜 (Fin d)).const_mul √w) hpoint
  rw [integral_finsetSum,integral_const_mul] at H
  · have hshift (k:Fin d): (∫x,diagLength (𝕜:=𝕜) (fun i=>√(a (i+k))) x ∂gaussian 𝕜 (Fin d))=
        ∫x,diagLength (fun i=>√(a i)) x ∂gaussian 𝕜 (Fin d):=diagLength_shift (fun i=>√(a i)) k
    simp only [integral_const_mul,hshift,←Finset.sum_mul,hweights,one_mul] at H
    simpa [gammaMean,w,Real.sqrt_inv,div_eq_inv_mul] using H
  · intro k hk
    exact (diagLength_integrable _).const_mul w

end
end R450
