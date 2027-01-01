module
public import R587.ActualPaperGroupFactors
public import R587.ActualLabelMapLemma
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {n k:ℕ}

def paperRowLabels (n k:ℕ):Fin k→unitary (PaperVN n k):=fun i=>paperUnitary (.row i)
def paperColLabels (n k:ℕ):Fin k→unitary (PaperVN n k):=fun j=>paperUnitary (.col j)

theorem paperUnitary_star_mul_trace {a b:PaperGenerator n k}(hab:a≠b):
    groupVNComplexTrace.complexTrace (star (paperUnitary a:PaperVN n k)*(paperUnitary b:PaperVN n k))=0:=by
  change groupVNComplexTrace.complexTrace ((star (paperUnitary a)*paperUnitary b:unitary (PaperVN n k)):PaperVN n k)=0
  let e:=groupLeftUnitaryHom (Γ:=PaperGroup n k)
  change groupVNComplexTrace.complexTrace (((e (FreeGroup.of a))⁻¹*e (FreeGroup.of b):unitary (PaperVN n k)):PaperVN n k)=0
  rw [←e.map_inv,←e.map_mul]
  change groupVNComplexTrace.complexTrace (groupLeftUnitary ((FreeGroup.of a)⁻¹*FreeGroup.of b):PaperVN n k)=0
  rw [groupLeftUnitary_trace]
  have H:(FreeGroup.of a)⁻¹*FreeGroup.of b≠1:=by
    intro h
    apply hab
    exact FreeGroup.of_injective (inv_mul_eq_one.mp h)
  rw [if_neg H]

theorem paperUnitary_mul_star_trace {a b:PaperGenerator n k}(hab:a≠b):
    groupVNComplexTrace.complexTrace ((paperUnitary a:PaperVN n k)*star (paperUnitary b:PaperVN n k))=0:=by
  rw [groupVNComplexTrace.tracial,paperUnitary_star_mul_trace hab.symm]

theorem actual_paper_label_map (D:SmallRadialProjection k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0):
    let hQ:=show 0<groupVNComplexTrace.realTrace (paperProjection n D).val from by
      rw [paperProjection_realTrace];exact inv_pos.mpr D.k_pos
    let hk:=show 0<k from by have :=D.k_ge;omega
    let a:=paperRowLabels n k
    let b:=paperColLabels n k
    freeTracialNorm groupVNComplexTrace.realTrace (labelMatrix a b (paperProjection n D) X) 2=
      freeTracialNorm (matrixTracialState (actualCornerTrace groupVNComplexTrace (paperProjection n D) hQ) hk).realTrace X 2 ∧
    (∀p:ℝ,1≤p→freeTracialNorm groupVNComplexTrace.realTrace (labelMatrix a b (paperProjection n D) X) p≤
      4*freeTracialNorm (matrixTracialState (actualCornerTrace groupVNComplexTrace (paperProjection n D) hQ) hk).realTrace X p) ∧
    ‖labelMatrix a b (paperProjection n D) X‖≤4*‖X‖:=by
  dsimp only
  apply actual_label_map_lemma7_1 groupVNComplexTrace (paperLabelAlgebra n k) paperLabelAlgebra_free (paperProjection n D)
    _ _ (paperProjection_realTrace n D) (paperBaseEmbed_mem_label _) (paperRowLabels n k) (paperColLabels n k)
    (fun i=>paperUnitary_label (.row i)) (fun j=>paperUnitary_label (.col j))
    (fun i=>paperUnitary_centered (.row i)) (fun j=>paperUnitary_centered (.col j))
    (fun i l h=>paperUnitary_star_mul_trace (by intro he;exact h (PaperGenerator.row.inj he)))
    (fun j m h=>paperUnitary_mul_star_trace (by intro he;exact h (PaperGenerator.col.inj he).symm))
    X hX

end PaperGenerator
end R587
