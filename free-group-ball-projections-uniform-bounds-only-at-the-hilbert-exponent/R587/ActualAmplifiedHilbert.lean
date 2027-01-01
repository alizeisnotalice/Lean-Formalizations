module
public import R587.PublicPaperVocabulary
public import R587.ActualHilbertCompletion
@[expose] public section
noncomputable section
namespace R587
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open Matrix Set Filter
variable {Γ:Type*}[Group Γ][DecidableEq Γ] {k:ℕ}
-- R587.AmpHilbert is defined in the literal public mathematical vocabulary.
-- R587.AmpOp is defined in the literal public mathematical vocabulary.

-- R587.ampInjIso is defined in the literal public mathematical vocabulary.

-- R587.ampInj is defined in the literal public mathematical vocabulary.

@[simp] theorem ampInj_apply (i j:Fin k)(x:GroupHilbert Γ):
    ampInj i x j=if j=i then x else 0:=by
  change (PiLp.single (β:=fun _ :Fin k=>GroupHilbert Γ) 2 i x) j=_
  simp

-- R587.ampBlock is defined in the literal public mathematical vocabulary.

theorem ampBlock_apply (A:Matrix (Fin k) (Fin k) (GroupOp Γ))(x:AmpHilbert Γ k)(i:Fin k):
    ampBlock A x i=∑ j:Fin k,A i j (x j):=by
  unfold ampBlock
  change ((∑ t:Fin k,∑ j:Fin k,(ampInj t).comp ((A t j).comp (PiLp.proj (𝕜:=ℂ) 2 (fun _ :Fin k=>GroupHilbert Γ) j))) x).ofLp i=_
  simp only [_root_.sum_apply,ContinuousLinearMap.comp_apply,WithLp.ofLp_sum,Finset.sum_apply,ampInj_apply,PiLp.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

theorem ampBlock_inj (A:Matrix (Fin k) (Fin k) (GroupOp Γ))(j i:Fin k)(x:GroupHilbert Γ):
    ampBlock A (ampInj j x) i=A i j x:=by
  rw [ampBlock_apply]
  simp only [ampInj_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj; simp [hbj]
  · simp

-- R587.ampVectorTrace is defined in the literal public mathematical vocabulary.

theorem ampVectorTrace_block (A:Matrix (Fin k) (Fin k) (GroupOp Γ)):
    ampVectorTrace (ampBlock A)=(k:ℂ)⁻¹*∑j:Fin k,groupVectorTrace (A j j):=by
  unfold ampVectorTrace groupVectorTrace
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [PiLp.inner_apply]
  simp only [ampInj_apply,ampBlock_inj]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj; simp [hbj]
  · simp

-- R587.ampTracialLp is defined in the literal public mathematical vocabulary.

theorem ampVectorTrace_star_mul (A:AmpOp Γ k):
    (ampVectorTrace (star A*A)).re=(k:ℝ)⁻¹*∑j:Fin k,‖A (ampInj j (deltaIdentity:GroupHilbert Γ))‖^2:=by
  unfold ampVectorTrace
  have h (j:Fin k):⟪ampInj j (deltaIdentity:GroupHilbert Γ),(star A*A) (ampInj j deltaIdentity)⟫_ℂ=
      (‖A (ampInj j deltaIdentity)‖^2:ℝ):=by
    change ⟪ampInj j (deltaIdentity:GroupHilbert Γ),ContinuousLinearMap.adjoint A (A (ampInj j deltaIdentity))⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [h]
  rw [←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re]

theorem ampTracialLp_two (A:Matrix (Fin k) (Fin k) (GroupOp Γ)):
    ampTracialLp 2 A=Real.sqrt ((k:ℝ)⁻¹*∑j:Fin k,∑i:Fin k,‖A i j deltaIdentity‖^2):=by
  unfold ampTracialLp
  have h22:(2:ℝ)/2=1:=by norm_num
  simp only [h22]
  have hf:(fun t:ℝ=>Real.rpow t 1)=(fun t:ℝ=>t):=by funext t;exact Real.rpow_one t
  rw [hf,cfc_id' ℝ (star (ampBlock A)*ampBlock A) (IsSelfAdjoint.star_mul_self _),ampVectorTrace_star_mul]
  change ((k:ℝ)⁻¹*∑j:Fin k,‖ampBlock A (ampInj j deltaIdentity)‖^2)^((1:ℝ)/2)=_
  rw [←Real.sqrt_eq_rpow]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [ampBlock_inj]

-- R587.actualAmplifiedBallProjection is defined in the literal public mathematical vocabulary.

theorem actualAmplifiedBallProjection_two_contract (r N k:ℕ)
    (A:Matrix (Fin k) (Fin k) (GroupOp (RankFree r))):
    ampTracialLp 2 (actualAmplifiedBallProjection r N k A)≤ampTracialLp 2 A:=by
  rw [ampTracialLp_two,ampTracialLp_two]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg k))
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro i hi
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [←groupTracialLp_two,←groupTracialLp_two]
  exact actualBallProjection_two_contract r N (A i j)

end R587
