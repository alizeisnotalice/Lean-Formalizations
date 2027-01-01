module
public import R587.PublicPaperVocabulary
public import R587.ActualGroupTrace
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open Set Filter
-- R587.RankFree is defined in the literal public mathematical vocabulary.

-- R587.freeWordBall is defined in the literal public mathematical vocabulary.

theorem mem_freeWordBall (r N:ℕ)(g:RankFree r):
    g∈freeWordBall r N ↔ FreeGroup.norm g≤N:=by
  constructor
  · intro h
    unfold freeWordBall at h
    obtain ⟨k,hk,hf⟩:=Finset.mem_biUnion.mp h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hf
    have hn:=FreeGroup.norm_mk_le (L₁:=List.ofFn f)
    simp only [List.length_ofFn] at hn
    exact hn.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · intro hg
    unfold freeWordBall
    refine Finset.mem_biUnion.mpr ⟨g.toWord.length,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hg),?_⟩
    apply Finset.mem_image.mpr
    refine ⟨List.get g.toWord,Finset.mem_univ _,?_⟩
    rw [List.ofFn_get,FreeGroup.mk_toWord]

-- R587.ballCoefficients is defined in the literal public mathematical vocabulary.

theorem ballCoefficients_apply (r N:ℕ)(A:GroupOp (RankFree r))(g:RankFree r):
    ballCoefficients r N A g=if FreeGroup.norm g≤N then (A deltaIdentity) g else 0:=by
  unfold ballCoefficients
  rw [Finsupp.finsetSum_apply]
  by_cases h:FreeGroup.norm g≤N
  · rw [if_pos h,Finset.sum_eq_single_of_mem g ((mem_freeWordBall r N g).mpr h)]
    · simp
    · intro x hx hxg; exact Finsupp.single_eq_of_ne' hxg
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x hx
    have hxg:x≠g:=by
      intro he; subst x; exact h ((mem_freeWordBall r N g).mp hx)
    exact Finsupp.single_eq_of_ne' hxg

-- R587.actualBallProjection is defined in the literal public mathematical vocabulary.

theorem actualBallProjection_mem (r N:ℕ)(A:GroupOp (RankFree r)):
    actualBallProjection r N A∈groupVN (RankFree r):=
  groupAlgebraOp_mem_groupVN _

theorem actualBallProjection_coeff (r N:ℕ)(A:GroupOp (RankFree r))(g:RankFree r):
    (actualBallProjection r N A deltaIdentity) g=if FreeGroup.norm g≤N then (A deltaIdentity) g else 0:=by
  rw [actualBallProjection,groupAlgebraOp_deltaIdentity,ballCoefficients_apply]

-- R587.groupTracialLp is defined in the literal public mathematical vocabulary.

theorem groupTracialLp_two {Γ:Type*}[Group Γ][DecidableEq Γ](A:GroupOp Γ):
    groupTracialLp 2 A=‖A deltaIdentity‖:=by
  unfold groupTracialLp
  have h22:(2:ℝ)/2=1:=by norm_num
  simp only [h22,Real.rpow_one]
  have hf:(fun t:ℝ=>Real.rpow t 1)=(fun t:ℝ=>t):=by funext t;exact Real.rpow_one t
  rw [hf,cfc_id' ℝ (star A*A) (IsSelfAdjoint.star_mul_self _),groupVectorTrace_star_mul]
  rw [Complex.ofReal_re]
  change (‖A deltaIdentity‖^2)^((1:ℝ)/2)=‖A deltaIdentity‖
  rw [←Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem groupTracialLp_one_two {Γ:Type*}[Group Γ][DecidableEq Γ]:
    groupTracialLp 2 (1:GroupOp Γ)=1:=by
  rw [groupTracialLp_two]
  change ‖(deltaIdentity:GroupHilbert Γ)‖=1
  simp [deltaIdentity]

theorem actualBallProjection_two_contract (r N:ℕ)(A:GroupOp (RankFree r)):
    groupTracialLp 2 (actualBallProjection r N A)≤groupTracialLp 2 A:=by
  rw [groupTracialLp_two,groupTracialLp_two]
  apply lp.norm_mono (by norm_num)
  intro g
  rw [actualBallProjection_coeff]
  split_ifs <;> simp

theorem actualBallProjection_one_column (r N:ℕ):
    (actualBallProjection r N (1:GroupOp (RankFree r))) deltaIdentity=deltaIdentity:=by
  apply lp.ext
  funext g
  rw [actualBallProjection_coeff]
  change (if FreeGroup.norm g≤N then (deltaIdentity:GroupHilbert (RankFree r)) g else 0)=_
  by_cases hg:g=1
  · subst g; simp
  · unfold deltaIdentity
    rw [lp.single_apply_ne _ _ _ hg]
    split_ifs <;> rfl

theorem actualBallProjection_one_norm (r N:ℕ):
    groupTracialLp 2 (actualBallProjection r N (1:GroupOp (RankFree r)))=1:=by
  rw [groupTracialLp_two,actualBallProjection_one_column]
  simpa [deltaIdentity]

-- R587.ballOrdinaryBounds is defined in the literal public mathematical vocabulary.

-- R587.ballOrdinaryNorm is defined in the literal public mathematical vocabulary.

theorem actualBallOrdinaryNorm_two (r N:ℕ):
    ballOrdinaryNorm r N 2=1:=by
  have h:IsLeast (ballOrdinaryBounds r N 2) 1:=by
    refine ⟨⟨by norm_num,?_⟩,?_⟩
    · intro A hA;simpa only [one_mul] using actualBallProjection_two_contract r N A
    · intro C hC
      have z:=hC.2 1 (one_mem (groupVN (RankFree r)))
      rw [actualBallProjection_one_norm,groupTracialLp_one_two,mul_one] at z
      exact z
  exact h.csInf_eq
end R587
