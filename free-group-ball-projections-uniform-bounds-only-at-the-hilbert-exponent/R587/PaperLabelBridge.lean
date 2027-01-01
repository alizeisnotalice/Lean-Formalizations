module
public import R587.PublicPaperVocabulary
public import R587.ActualLabelMapLemma
@[expose] public section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
noncomputable section
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
-- R587.paperMatrixNorm is defined in the literal public mathematical vocabulary.
theorem paperMatrixNorm_eq (τ:ComplexTracialState A)(hk:0<k)(X:CStarMatrix (Fin k) (Fin k) A)(p:ℝ):
  paperMatrixNorm τ X p=freeTracialNorm (matrixTracialState τ hk).realTrace X p:=by
  unfold paperMatrixNorm freeTracialNorm freeMoment
  rfl
theorem paperLemma7_1 (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hk:0<k)(hT:τ.realTrace Q.val=(k:ℝ)⁻¹)
    (hMem:Q.val∈F 0)(a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (ha:∀i,τ.complexTrace (a i:A)=0)(hb:∀j,τ.complexTrace (b j:A)=0)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q))(hX:∀i j,(X i j:A)∈F 0):
    freeTracialNorm τ.realTrace (labelMatrix a b Q X) 2=
      paperMatrixNorm (actualCornerTrace τ Q hQ) X 2 ∧
    (∀p:ℝ,1≤p→freeTracialNorm τ.realTrace (labelMatrix a b Q X) p≤
      4*paperMatrixNorm (actualCornerTrace τ Q hQ) X p) ∧
    ‖labelMatrix a b Q X‖≤4*‖X‖:=by
  simp only [paperMatrixNorm_eq _ hk]
  exact actual_label_map_lemma7_1 τ F hF Q hQ hk hT hMem a b hA hB ha hb hAA hBB X hX

end
end R587
