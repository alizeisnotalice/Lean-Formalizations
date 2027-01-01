module
public import R587.ActualCornerLabelSupport
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set CStarMatrix
open scoped CStarAlgebra ComplexOrder
variable {n k:ℕ}
set_option maxHeartbeats 1000000

def paperLabelledValue (D:SmallRadialProjection k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D))):PaperVN n k:=
  labelMatrix (paperRowLabels n k) (paperColLabels n k) (paperProjection n D) X

theorem paperLabelledValue_coeff_sum (D:SmallRadialProjection k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))(g:PaperGroup n k):
    groupVNCoeffCLM g (paperLabelledValue D X)=∑i:Fin k,∑j:Fin k,
      groupVNCoeffCLM ((FreeGroup.of (.row i))⁻¹*g*(FreeGroup.of (.col j))⁻¹) (X i j:PaperVN n k):=by
  unfold paperLabelledValue labelMatrix
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact groupVNCoeffCLM_unitary_mul _ _ _ _

theorem paperLabelledValue_coeff (D:SmallRadialProjection k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0)
    (i j:Fin k)(g:PaperGroup n k)(hg:g∈paperMiddleGroup n k):
    groupVNCoeffCLM (labelledGroupWord i j g) (paperLabelledValue D X)=
      groupVNCoeffCLM g (X i j:PaperVN n k):=by
  classical
  rw [paperLabelledValue_coeff_sum]
  have hOff:∀l m:Fin k,l≠i∨m≠j→
      groupVNCoeffCLM ((FreeGroup.of (.row l))⁻¹*labelledGroupWord i j g*(FreeGroup.of (.col m))⁻¹)
        (X l m:PaperVN n k)=0:=by
    intro l m hlm
    let h:PaperGroup n k:=(FreeGroup.of (.row l))⁻¹*labelledGroupWord i j g*(FreeGroup.of (.col m))⁻¹
    have hx:h∉paperMiddleGroup n k:=by
      intro hh
      have he:labelledGroupWord i j g=labelledGroupWord l m h:=by simp only [h,labelledGroupWord];group
      obtain ⟨hl,hm,_⟩:=labelledGroupWord_unique hg hh he
      exact hlm.elim (fun hz=>hz hl.symm) (fun hz=>hz hm.symm)
    exact hX l m h hx
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · congr 1
      unfold labelledGroupWord
      group
    · intro m hm hne
      exact hOff i m (Or.inr hne)
    · simp
  · intro l hl hne
    exact Finset.sum_eq_zero (fun m _=>hOff l m (Or.inl hne))
  · simp

theorem paperLabelledValue_coeff_off (D:SmallRadialProjection k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0)
    {g:PaperGroup n k}(hg:¬∃i j:Fin k,∃h:PaperGroup n k,h∈paperMiddleGroup n k∧labelledGroupWord i j h=g):
    groupVNCoeffCLM g (paperLabelledValue D X)=0:=by
  rw [paperLabelledValue_coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  let h:PaperGroup n k:=(FreeGroup.of (.row i))⁻¹*g*(FreeGroup.of (.col j))⁻¹
  have hx:h∉paperMiddleGroup n k:=by
    intro hh
    apply hg
    refine ⟨i,j,h,hh,?_⟩
    unfold labelledGroupWord h
    group
  exact hX i j h hx

end PaperGenerator
end R587
