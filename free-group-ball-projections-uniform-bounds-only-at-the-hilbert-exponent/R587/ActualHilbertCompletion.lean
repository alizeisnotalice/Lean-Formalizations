module
public import R587.ActualGroupBall
@[expose] public section
noncomputable section
namespace R587
open Filter Set
open scoped InnerProductSpace ENNReal BigOperators
variable {Γ:Type*}[Group Γ][DecidableEq Γ]

/-- The actual bounded algebra embeds densely into its canonical tracial
Hilbert space. Finitely supported basis vectors are genuine group
algebra operators, not an independently chosen abstract model. -/
theorem groupVN_column_dense :
    DenseRange (fun A:{A:GroupOp Γ // A∈groupVN Γ}=>A.val deltaIdentity) :=by
  intro x
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  have H:HasSum (fun g:Γ=>lp.single 2 g (x g)) x:=lp.hasSum_single (by norm_num) x
  apply mem_closure_of_tendsto H
  apply Filter.Eventually.of_forall
  intro s
  let f:Γ→₀ℂ:=∑g∈s,Finsupp.single g (x g)
  refine ⟨⟨groupAlgebraOp f,groupAlgebraOp_mem_groupVN f⟩,?_⟩
  apply lp.ext
  funext t
  change (groupAlgebraOp f deltaIdentity) t=(∑ g∈s,lp.single 2 g (x g)) t
  rw [groupAlgebraOp_deltaIdentity]
  unfold f
  rw [Finsupp.finsetSum_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases he:t=g
  · subst t; simp
  · rw [lp.single_apply_ne _ _ _ he,Finsupp.single_eq_of_ne he]

/-- Orthogonal coordinate projection on the actual full tracial L²
completion, i.e. the counting-measure Hilbert space. -/
def hilbertBallLinear (r N:ℕ):
    GroupHilbert (RankFree r) →ₗ[ℂ] GroupHilbert (RankFree r) where
  toFun x:=⟨fun g=>if FreeGroup.norm g≤N then x g else 0,by
    apply memℓp_gen
    have h:Summable (fun g:RankFree r=>‖x g‖^(2:ℝ≥0∞).toReal):=(lp.memℓp x).summable (by norm_num)
    apply Summable.of_nonneg_of_le (fun _=>Real.rpow_nonneg (norm_nonneg _) _) _ h
    intro g
    split_ifs <;> simp⟩
  map_add' x y:=by
    apply lp.ext;funext g
    by_cases h:FreeGroup.norm g≤N <;> simp [h]
  map_smul' c x:=by
    apply lp.ext;funext g
    by_cases h:FreeGroup.norm g≤N <;> simp [h]

@[simp] theorem hilbertBallLinear_apply (r N:ℕ)(x:GroupHilbert (RankFree r))(g:RankFree r):
    (hilbertBallLinear r N x) g=if FreeGroup.norm g≤N then x g else 0:=rfl

theorem hilbertBallLinear_norm (r N:ℕ)(x:GroupHilbert (RankFree r)):
    ‖hilbertBallLinear r N x‖≤1*‖x‖:=by
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro g
  rw [hilbertBallLinear_apply]
  split_ifs <;> simp

def hilbertBallProjection (r N:ℕ):
    GroupOp (RankFree r):=(hilbertBallLinear r N).mkContinuous 1 (hilbertBallLinear_norm r N)

theorem hilbertBallProjection_extend (r N:ℕ)(A:GroupOp (RankFree r)):
    hilbertBallProjection r N (A deltaIdentity)=actualBallProjection r N A deltaIdentity:=by
  apply lp.ext
  funext g
  rw [actualBallProjection_coeff]
  rfl

theorem hilbertBallProjection_fixed_delta (r N:ℕ):
    hilbertBallProjection r N (deltaIdentity:GroupHilbert (RankFree r))=deltaIdentity:=by
  have :=hilbertBallProjection_extend r N (1:GroupOp (RankFree r))
  rw [actualBallProjection_one_column] at this
  exact this

/-- The full L² Hilbert completion has exact operator norm one at every
integer radius, uniformly even when no rank lower bound is needed. -/
theorem hilbertBallProjection_norm_one (r N:ℕ):
    ‖hilbertBallProjection r N‖=1:=by
  have hupper:‖hilbertBallProjection r N‖≤1:=LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hz:‖(deltaIdentity:GroupHilbert (RankFree r))‖=1:=by simp [deltaIdentity]
  have hlower:=ContinuousLinearMap.le_opNorm (hilbertBallProjection r N) (deltaIdentity:GroupHilbert (RankFree r))
  rw [hilbertBallProjection_fixed_delta,hz,mul_one] at hlower
  exact le_antisymm hupper hlower

end R587
