module
public import R587.PublicPaperVocabulary
public import R587.ActualAmplifiedHilbert
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open Matrix Set Filter
variable {Γ:Type*}[Group Γ][DecidableEq Γ] {k:ℕ}

theorem ampBlock_mul (A B:Matrix (Fin k) (Fin k) (GroupOp Γ)):
    ampBlock (A*B)=ampBlock A*ampBlock B:=by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext;intro i
  rw [ampBlock_apply]
  change (∑ j:Fin k,(A*B) i j (x j))=ampBlock A (ampBlock B x) i
  rw [ampBlock_apply]
  simp only [Matrix.mul_apply,_root_.sum_apply,map_sum,ampBlock_apply]
  rw [Finset.sum_comm]
  rfl

theorem ampBlock_one :
    ampBlock (1:Matrix (Fin k) (Fin k) (GroupOp Γ))=1:=by
  apply ContinuousLinearMap.ext;intro x
  apply PiLp.ext;intro i
  rw [ampBlock_apply]
  change (∑ j:Fin k,(1:Matrix (Fin k) (Fin k) (GroupOp Γ)) i j (x j))=x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    rw [Matrix.one_apply_ne (Ne.symm hbi)]
    rfl
  · simp

theorem ampBlock_star (A:Matrix (Fin k) (Fin k) (GroupOp Γ)):
    ampBlock (star A)=star (ampBlock A):=by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,ampBlock (star A) x⟫_ℂ=⟪y,ContinuousLinearMap.adjoint (ampBlock A) x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply,ampBlock_apply,inner_sum,sum_inner,Matrix.star_apply]
  simp_rw [show ∀(s t:Fin k), (star (A t s)) (x t)=ContinuousLinearMap.adjoint (A t s) (x t) from fun s t=>rfl,
    ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]

theorem ampVectorTrace_tracial (A B:Matrix (Fin k) (Fin k) (GroupOp Γ))
    (hA:∀i j,A i j∈groupVN Γ)(hB:∀i j,B i j∈groupVN Γ):
    ampVectorTrace (ampBlock A*ampBlock B)=ampVectorTrace (ampBlock B*ampBlock A):=by
  rw [←ampBlock_mul,←ampBlock_mul,ampVectorTrace_block,ampVectorTrace_block]
  congr 1
  unfold groupVectorTrace
  simp only [Matrix.mul_apply,_root_.sum_apply,inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change groupVectorTrace (A j i*B i j)=groupVectorTrace (B i j*A j i)
  exact groupVectorTrace_tracial _ _ (hA j i) (hB i j)

theorem ampTracialLp_identity_two (hk:0<k):
    ampTracialLp 2 (1:Matrix (Fin k) (Fin k) (GroupOp Γ))=1:=by
  rw [ampTracialLp_two]
  have h (j:Fin k):∑ i:Fin k,‖(1:Matrix (Fin k) (Fin k) (GroupOp Γ)) i j deltaIdentity‖^2=1:=by
    rw [Finset.sum_eq_single j]
    · simp [deltaIdentity]
    · intro i hi hij;rw [Matrix.one_apply_ne hij];simp
    · simp
  simp_rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp only [nsmul_eq_mul,mul_one]
  rw [inv_mul_cancel₀ (show (k:ℝ)≠0 by exact_mod_cast hk.ne'),Real.sqrt_one]

theorem actualBallProjection_zero_column (r N:ℕ):
    actualBallProjection r N (0:GroupOp (RankFree r)) deltaIdentity=0:=by
  apply lp.ext;funext g
  rw [actualBallProjection_coeff]
  split_ifs <;> rfl

theorem actualAmplifiedBallProjection_identity_two (r N k:ℕ)(hk:0<k):
    ampTracialLp 2 (actualAmplifiedBallProjection r N k
      (1:Matrix (Fin k) (Fin k) (GroupOp (RankFree r))))=1:=by
  rw [←ampTracialLp_identity_two (Γ:=RankFree r) hk,ampTracialLp_two,ampTracialLp_two]
  congr 1
  congr 1
  apply Finset.sum_congr rfl;intro j hj
  apply Finset.sum_congr rfl;intro i hi
  unfold actualAmplifiedBallProjection
  by_cases hij:i=j
  · subst i; simp only [Matrix.one_apply_eq,actualBallProjection_one_column];rfl
  · rw [Matrix.one_apply_ne hij,actualBallProjection_zero_column]
    rfl

-- R587.ballAmplifiedBounds is defined in the literal public mathematical vocabulary.

-- R587.ballAmplifiedNorm is defined in the literal public mathematical vocabulary.

theorem actualBallAmplifiedNorm_two (r N:ℕ):
    ballAmplifiedNorm r N 2=1:=by
  have h:IsLeast (ballAmplifiedBounds r N 2) 1:=by
    refine ⟨⟨by norm_num,?_⟩,?_⟩
    · intro k hk A hA
      simpa only [one_mul] using actualAmplifiedBallProjection_two_contract r N k A
    · intro C hC
      have h1:∀i j:Fin 1,(1:Matrix (Fin 1) (Fin 1) (GroupOp (RankFree r))) i j∈groupVN (RankFree r):=by
        intro i j
        rw [show i=j from Subsingleton.elim _ _,Matrix.one_apply_eq]
        exact one_mem _
      have z:=hC.2 1 (by norm_num) 1 h1
      rw [actualAmplifiedBallProjection_identity_two r N 1 (by norm_num),
        ampTracialLp_identity_two (by norm_num),mul_one] at z
      exact z
  exact h.csInf_eq

end R587
