module

public import R450.GaussianUpper
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
abbrev UG (𝕜:Type*)[RCLike 𝕜](d:ℕ):=unitary (Matrix (Fin d) (Fin d) 𝕜)

instance ugMeasurable (𝕜:Type*)[RCLike 𝕜](d:ℕ):MeasurableSpace (UG 𝕜 d):=borel _
instance ugBorel (𝕜:Type*)[RCLike 𝕜](d:ℕ):BorelSpace (UG 𝕜 d):=⟨rfl⟩
def unitaryProb (𝕜:Type*)[RCLike 𝕜](d:ℕ):Measure (UG 𝕜 d):=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩:PositiveCompacts (UG 𝕜 d))
instance unitaryProb_probability (𝕜:Type*)[RCLike 𝕜](d:ℕ):IsProbabilityMeasure (unitaryProb 𝕜 d):=
  ⟨by unfold unitaryProb;exact Measure.haarMeasure_self⟩
instance unitaryProb_leftInvariant (𝕜:Type*)[RCLike 𝕜](d:ℕ):
    (unitaryProb 𝕜 d).IsMulLeftInvariant:=by unfold unitaryProb;infer_instance

def unitAxis {d:ℕ}(i:Fin d):EuclideanSpace 𝕜 (Fin d):=
  EuclideanSpace.single i 1

lemma unitAxis_norm {d:ℕ}(i:Fin d):‖unitAxis (𝕜:=𝕜) i‖=1:=by
  simp [unitAxis]

lemma unitary_norm_map {d:ℕ}(U:UG 𝕜 d)(x:EuclideanSpace 𝕜 (Fin d)):
    ‖matCLM U.val x‖=‖x‖:=by
  have hG:U.valᴴ*U.val=(1:Matrix (Fin d) (Fin d) 𝕜)ᴴ*1:=by
    rw [show U.valᴴ*U.val=1 from Unitary.coe_star_mul_self U]
    simp
  exact (gram_norm_eq hG x).trans (congrArg norm (matCLM_one x))

lemma unitary_norm_map_one {d:ℕ}(U:UG 𝕜 d):‖U.val‖≤1:=CStarRing.norm_coe_unitary_le_one U

/-- A genuine orthogonal or unitary matrix sends a fixed standard axis to
any unit vector; no transitivity axiom is assumed. -/
lemma unitary_axis {d:ℕ}(i:Fin d)(v:EuclideanSpace 𝕜 (Fin d))(hv:‖v‖=1):
    ∃U:UG 𝕜 d,matCLM U.val (unitAxis i)=v:=by
  classical
  let s:Set (Fin d):={i}
  let w:Fin d→EuclideanSpace 𝕜 (Fin d):=fun _=>v
  have h:Orthonormal 𝕜 (s.restrict w):=by
    rw [orthonormal_iff_ite]
    intro a b
    have hab:a=b:=Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    rw [if_pos hab]
    change inner 𝕜 v v=1
    simp [inner_self_eq_norm_sq_to_K,hv]
  obtain ⟨B,hB⟩:=h.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d))=Fintype.card (Fin d))
  let A:Matrix (Fin d) (Fin d) 𝕜:=(EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.toMatrix B.toBasis
  let U:UG 𝕜 d:=⟨A,(EuclideanSpace.basisFun (Fin d) 𝕜).toMatrix_orthonormalBasis_mem_unitary B⟩
  refine ⟨U,?_⟩
  have hBi:B i=v:=hB i (by simp [s])
  rw [←hBi]
  ext j
  simp [U,A,matCLM_mulVec,unitAxis,Matrix.mulVec,Module.Basis.toMatrix_apply,EuclideanSpace.basisFun_repr]

def prefixRows (𝕜:Type*)[RCLike 𝕜]{r d:ℕ}(h:r≤d):Matrix (Fin r) (Fin d) 𝕜:=
  embeddingRows ⟨Fin.castLE h,Fin.castLE_injective _⟩

lemma prefixRows_gram {r d:ℕ}(h:r≤d):
    prefixRows 𝕜 h*(prefixRows 𝕜 h)ᴴ=1:=embeddingRows_gram _

def centralAtom (𝕜:Type*)[RCLike 𝕜]{d e r:ℕ}(hd:r≤d)(he:r≤e):Matrix (Fin e) (Fin d) 𝕜:=
  (prefixRows 𝕜 he)ᴴ*prefixRows 𝕜 hd

def frameAtom {d e r:ℕ}(hd:r≤d)(he:r≤e)(U:UG 𝕜 d)(V:UG 𝕜 e):
    Matrix (Fin e) (Fin d) 𝕜:=V.val*centralAtom 𝕜 hd he*U.valᴴ

lemma prefixRows_norm {r d:ℕ}(h:r≤d):‖prefixRows 𝕜 h‖≤1:=by
  have he:=Matrix.l2_opNorm_conjTranspose_mul_self ((prefixRows 𝕜 h)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose,prefixRows_gram,Matrix.l2_opNorm_conjTranspose] at he
  have h1:‖(1:Matrix (Fin r) (Fin r) 𝕜)‖≤1:=unitary_norm_map_one (1:UG 𝕜 r)
  nlinarith [norm_nonneg (prefixRows 𝕜 h)]

lemma frameAtom_norm {d e r:ℕ}(hd:r≤d)(he:r≤e)(U:UG 𝕜 d)(V:UG 𝕜 e):
    ‖frameAtom hd he U V‖≤1:=by
  unfold frameAtom centralAtom
  have hP:‖(prefixRows 𝕜 he)ᴴ*prefixRows 𝕜 hd‖≤1:=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ (by rw [Matrix.l2_opNorm_conjTranspose];exact prefixRows_norm he)
       (norm_nonneg _) (prefixRows_norm hd))
  have hV:=Matrix.l2_opNorm_mul V.val ((prefixRows 𝕜 he)ᴴ*prefixRows 𝕜 hd)
  have hVU:‖V.val*((prefixRows 𝕜 he)ᴴ*prefixRows 𝕜 hd)‖≤1:=
    hV.trans (mul_le_one₀ (unitary_norm_map_one V) (norm_nonneg _) hP)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hVU (norm_nonneg _) (by rw [Matrix.l2_opNorm_conjTranspose];exact unitary_norm_map_one U))

lemma frameAtom_rank {d e r:ℕ}(hd:r≤d)(he:r≤e)(U:UG 𝕜 d)(V:UG 𝕜 e):
    (frameAtom hd he U V).rank≤r:=by
  unfold frameAtom centralAtom
  exact ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (Matrix.rank_mul_le_right _ _))).trans (by simpa using Matrix.rank_le_card_height (prefixRows 𝕜 hd))

end
end R450
