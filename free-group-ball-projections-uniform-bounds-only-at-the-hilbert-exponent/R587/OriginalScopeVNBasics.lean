module
public import R587.PublicPaperVocabulary
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

abbrev VNOp (H:Type u)[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]:=H→L[ℂ]H

abbrev VNAlgebraType (M:VonNeumannAlgebra H):=↥M.toStarSubalgebra

instance VNAlgebraType_closed (M:VonNeumannAlgebra H):
    IsClosed (M.toStarSubalgebra:Set (VNOp H)):=by
  change IsClosed M.carrier
  rw [←M.centralizer_centralizer']
  exact Set.isClosed_centralizer _

end R587
