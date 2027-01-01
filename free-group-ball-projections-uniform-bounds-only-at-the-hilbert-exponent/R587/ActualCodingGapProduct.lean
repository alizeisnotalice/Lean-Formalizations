module
public import R587.PublicPaperVocabulary
public import R587.ActualCodingPattern
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
variable {n k:ℕ}

-- R587.PaperGenerator.gapChoice is defined in the literal public mathematical vocabulary.

theorem gapChoice_inverse (d:ℕ)(U:Fin d → Fin n×Bool)(i j:Fin d)
    (hij:j.val=i.val+1)(hU:U j=flipLetter (U i)):
    gapChoice d U j.castSucc=true:=by
  unfold gapChoice
  have hc:0 < j.castSucc.val ∧ j.castSucc.val < d:=by
    change 0 < j.val ∧ j.val < d
    exact ⟨by omega,j.isLt⟩
  rw [dif_pos hc]
  have h₁:(⟨j.castSucc.val,hc.2⟩:Fin d)=j:=Fin.ext rfl
  have h₂:(⟨j.castSucc.val-1,by omega⟩:Fin d)=i:=Fin.ext (by simp;omega)
  rw [show (⟨j.castSucc.val,hc.2⟩:Fin d)=j from h₁,
    show (⟨j.castSucc.val-1,_⟩:Fin d)=i from h₂]
  simp [hU]

/-- Actual finite product probability conditioned on a fixed skeleton.
The rule for every identity-free inverse gap is the original centered
coefficient law; the initial and final gaps are uncentered. -/
def gapProduct (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool):
    Measure (Fin (d+1) → FreeGroup TargetLetter):=
  Measure.pi (fun j=>(gapLaw D (gapChoice d U j)).toMeasure)

instance gapProduct_probability (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool):
    IsProbabilityMeasure (gapProduct D d U):=by
  unfold gapProduct
  infer_instance

theorem gapProduct_eval_law (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool)(j:Fin (d+1)):
    HasLaw (fun g:Fin (d+1) → FreeGroup TargetLetter=>g j)
      (gapLaw D (gapChoice d U j)).toMeasure (gapProduct D d U):=
  (measurePreserving_eval (fun j=>(gapLaw D (gapChoice d U j)).toMeasure) j).hasLaw

theorem gapProduct_indep (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool):
    iIndepFun (fun j (g:Fin (d+1) → FreeGroup TargetLetter)=>g j) (gapProduct D d U):=by
  unfold gapProduct
  exact iIndepFun_pi (X:=fun _=>id) (fun _=>aemeasurable_id)

theorem gapCentered_coeff_identity (D:SmallRadialProjection k):
    (D.centered deltaIdentity) 1=0:=by
  unfold SmallRadialProjection.centered
  have H:=D.trace
  rw [groupVectorTrace_eq_coeff] at H
  rw [_root_.sub_apply,_root_.smul_apply]
  change (D.Q deltaIdentity) 1-(1/(k:ℝ))•(deltaIdentity:GroupHilbert FreeRankTwo) 1=_
  rw [H,deltaIdentity,lp.single_apply_self]
  simp [Complex.real_smul]

theorem gapCentered_probability_identity (D:SmallRadialProjection k):
    (gapLaw D true).toMeasure ({1}:Set FreeRankTwo)=0:=by
  rw [PMF.toMeasure_apply_singleton _ _ (by trivial),gapLaw_apply]
  change ENNReal.ofReal (gapNuCenteredReal D 1)=0
  unfold gapNuCenteredReal
  rw [gapCentered_coeff_identity]
  simp

/-- With probability one the genuine random word is reduced. This
verifies the nonidentity inverse-gap requirement rather than assuming
it for the independently sampled laws. -/
theorem gapProduct_valid_ae (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool):
    ∀ᵐg ∂gapProduct D d U,skeletonValid d U g:=by
  unfold skeletonValid
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij:j.val=i.val+1
  · by_cases hU:U j=flipLetter (U i)
    · have h:=gapProduct_eval_law D d U j.castSucc
      rw [gapChoice_inverse d U i j hij hU] at h
      have hzero:(gapProduct D d U) {g|g j.castSucc=1}=0:=by
        rw [h.measure_eq (show MeasurableSet ({1}:Set FreeRankTwo) by trivial)]
        exact gapCentered_probability_identity D
      have hz:∀ᵐg ∂gapProduct D d U,g j.castSucc≠1:=by
        rw [ae_iff]
        simpa only [not_ne_iff] using hzero
      exact hz.mono (fun g hg _ _=>hg)
    · exact Eventually.of_forall (fun g _ h=>False.elim (hU h))
  · exact Eventually.of_forall (fun g h=>False.elim (hij h))

theorem gapProduct_patternClean_ae (D:SmallRadialProjection k)(d:ℕ)(U:Fin d → Fin n×Bool):
    ∀ᵐg ∂gapProduct D d U,cleanWord (patternOfGaps (k:=k) d U g).word:=
  (gapProduct_valid_ae D d U).mono (fun g hg=>patternOfGaps_clean d U g hg)

/-- The actual conditional (7.3) for the same real isolated gap length
which appears in (8.4). -/
theorem gapProduct_length_concentration {C₁ ε:ℝ}(h₁:0 ≤ C₁)(hε:0 < ε)
    {N:ℕ}(hN:2 ≤ N)(D:SmallRadialProjection k)(d:ℕ)(hd:(d:ℝ)+1 ≤ C₁*N)
    (U:Fin d → Fin n×Bool):
    (gapProduct D d U).real {g|
      gapConcentrationC 7 C₁ ε*N*gapRoot k*(1+Real.log (2*N)/k) < 
        |(((patternOfGaps (k:=k) d U g).gaps.map isolatedGapLength).sum:ℝ)-
          ((d:ℝ)+1)*actualGapCenter 7 C₁ ε N D (isolatedLengthReal n k)|} ≤ ε:=by
  have H:=actual_gap_concentration (C₀:=7) (C₁:=C₁) (ε:=ε)
    (by norm_num) h₁ hε hN D (isolatedLengthReal n k)
    (isolatedLengthReal_nonneg (n:=n) (k:=k)) (isolatedLengthReal_le (n:=n) (k:=k)) isolatedLengthReal_one
    (gapProduct D d U) (d+1) (by push_cast;exact hd) (gapChoice d U)
    (fun j g=>g j) (fun j=>measurable_pi_apply j) (gapProduct_eval_law D d U)
    (fun i j hij=>(gapProduct_indep D d U).indepFun hij)
  simpa only [patternOfGaps_isolated_sum,Nat.cast_add,Nat.cast_one] using H

end PaperGenerator
end R587
