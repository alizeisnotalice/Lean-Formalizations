module
public import R533.ActualContactSelectionRule
public import R533.ActualContactDegreeIdentity

@[expose] public section
namespace R533.Actual
open Polynomial Finset Set
open scoped BigOperators
noncomputable section

theorem contactFaceHeight_le_normalized_diameter {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4):
    contactFaceHeight (contactFace (fourTuple A B H) j)≤H:=by
  unfold contactFaceHeight contactFace
  refine (Nat.div_le_self _ _).trans ?_
  have hB(i:Fin 4):0≤fourTuple A B H i∧fourTuple A B H i≤(H:ℤ):=by
    have hAB:=hn.2.1
    have hBH:=hn.2.2.1
    fin_cases i <;> simp[fourTuple] <;> omega
  simp only[Function.comp_apply]
  have hi:=hB (j.succAbove 2)
  have hj:=hB (j.succAbove 0)
  omega

/-- The literal Chebyshev faces and product in the original algorithm add at
most linear degree and five interior factors. This receiver consumes only
the individual checked contact projection count. -/
theorem actualFourCandidate_degree_of_factors {A B H C:ℕ}(hn:normalizedTuple A B H)
    (hFac:∀m∈Finset.Icc 2 (min 6 H),(actualFourEliminantFactor (fourTuple A B H) m).natDegree≤C*(H+1)^6):
    (actualFourCandidate A B H).natDegree≤(5*C+5)*(H+1)^6:=by
  have hRaw:=actualFourRawCandidate_ne_zero hn
  have hD:actualFourCandidate A B H∣actualFourRawCandidate A B H:=UniqueFactorizationMonoid.radical_dvd_self
  have hd:=natDegree_le_of_dvd hD hRaw
  have hF(j:Fin 4):(contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j))).natDegree≤H:=by
    have h:2≤contactFaceHeight (contactFace (fourTuple A B H) j):=
      (actual_face_sidon_formula _ ((fourTuple_strictMono hn).comp (Fin.strictMono_succAbove j))).1
    rw[contactFaceFactor_degree (by omega)]
    exact contactFaceHeight_le_normalized_diameter hn j
  have hFace:(∏j:Fin 4,contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j))).natDegree≤4*H:=by
    calc
      _≤∑j:Fin 4,(contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j))).natDegree:=natDegree_prod_le _ _
      _≤∑_j:Fin 4,H:=Finset.sum_le_sum fun j _=>hF j
      _=_:=by simp
  have hNc:(Finset.Icc 2 (min 6 H)).card≤5:=by
    rw[Nat.card_Icc]
    omega
  have hInt:(∏m∈Finset.Icc 2 (min 6 H),actualFourEliminantFactor (fourTuple A B H) m).natDegree≤5*(C*(H+1)^6):=by
    calc
      _≤∑m∈Finset.Icc 2 (min 6 H),(actualFourEliminantFactor (fourTuple A B H) m).natDegree:=natDegree_prod_le _ _
      _≤∑_m∈Finset.Icc 2 (min 6 H),C*(H+1)^6:=Finset.sum_le_sum hFac
      _=(Finset.Icc 2 (min 6 H)).card*(C*(H+1)^6):=by simp
      _≤_:=Nat.mul_le_mul_right _ hNc
  have hX:(X-1:ℚ[X]).natDegree=1:=by simpa using (natDegree_X_sub_C (1:ℚ))
  have hR:(actualFourRawCandidate A B H).natDegree≤1+4*H+5*(C*(H+1)^6):=by
    unfold actualFourRawCandidate
    exact (natDegree_mul_le).trans (Nat.add_le_add ((natDegree_mul_le).trans (Nat.add_le_add hX.le hFace)) hInt)
  refine hd.trans (hR.trans ?_)
  have hPow:H+1≤(H+1)^6:=by
    nth_rw 1 [←pow_one (H+1)]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith only [hPow]

end
end R533.Actual
