module
public import R604.ActualMarkerGroupCarrier

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def cadZeroVectorGraph (m n:ℕ):SAExpr (m+n):=
  SAExpr.fixedAll (fun i:Fin n=>.eqZero (MvPolynomial.X (Fin.natAdd m i)))

theorem cadZeroVectorGraph_exact (m n:ℕ)(y:Ambient m)(v:Ambient n):
    (cadZeroVectorGraph m n).holds (concatAmbient y v)↔v=0:=by
  unfold cadZeroVectorGraph
  rw [SAExpr.fixedAll_exact]
  constructor
  · intro h
    ext i
    have H:=h i
    change MvPolynomial.eval _ _=0 at H
    simpa [concatAmbient] using H
  · rintro rfl i
    change MvPolynomial.eval _ _=0
    simp [concatAmbient]

theorem cadZeroVectorGraph_single (m n:ℕ):cadVectorFiberGraph (n:=m) (m:=n) (cadZeroVectorGraph m n):=by
  intro y u v hu hv
  exact ((cadZeroVectorGraph_exact m n y u).mp hu).trans ((cadZeroVectorGraph_exact m n y v).mp hv).symm

theorem cadZeroVectorGraph_bound (m n:ℕ):
    (cadZeroVectorGraph m n).size≤1+2*n∧(cadZeroVectorGraph m n).degree≤1:=by
  unfold cadZeroVectorGraph
  have H:=SAExpr.fixedAll_bound (D:=1) (fun i:Fin n=>SAExpr.eqZero (MvPolynomial.X (R:=ℝ) (Fin.natAdd m i))) (by
    intro i;simp [SAExpr.size,SAExpr.degree])
  simpa [mul_comm] using H

def markerPaddedVector {n b:ℕ}(U:Fin (b+1)→Ambient n)(j:Fin n):Ambient n:=
  if h:j.val<b+1 then U ⟨j.val,h⟩ else 0

def markerPaddedCoeff {n b:ℕ}(q:Fin (b+1)→ℝ)(j:Fin n):ℝ:=
  if h:j.val<b+1 then q ⟨j.val,h⟩ else 0

theorem marker_padded_expansion {n b:ℕ}(hm:b+1≤n)(U:Fin (b+1)→Ambient n)(q:Fin (b+1)→ℝ)(v:Ambient n)
    (hSum:v=∑j:Fin (b+1),q j • U j):
    v=∑j:Fin n,markerPaddedCoeff (n:=n) q j • markerPaddedVector U j:=by
  rw [hSum]
  let H:=fun j:ℕ=>if h:j<b+1 then q ⟨j,h⟩ • U ⟨j,h⟩ else (0:Ambient n)
  have hF:∀j:Fin (b+1),q j • U j=H j.val:=fun j=>by unfold H;rw [dif_pos j.isLt]
  have hF':∀j:Fin n,markerPaddedCoeff q j • markerPaddedVector U j=H j.val:=by
    intro j
    unfold markerPaddedCoeff markerPaddedVector H
    split <;> simp_all
  simp_rw [hF,hF',Fin.sum_univ_eq_sum_range H]
  rw [←Finset.sum_subset (Finset.range_subset_range.mpr hm)]
  intro j hj hj'
  have h:j≥b+1:=by simpa using hj'
  unfold H
  rw [dif_neg (not_lt_of_ge h)]

theorem marker_padded_good {n b:ℕ}(U:Fin (b+1)→Ambient n)(q:Fin (b+1)→ℝ)(v:Ambient n)
    (ξ:Ambient n)(B:ℝ)(hB:0≤B)
    (hGood:∀j,|q j*⟪ξ,U j⟫_ℝ|≤B*|⟪ξ,v⟫_ℝ|):
    ∀j:Fin n,|markerPaddedCoeff q j*⟪ξ,markerPaddedVector U j⟫_ℝ|≤B*|⟪ξ,v⟫_ℝ|:=by
  intro j
  unfold markerPaddedCoeff markerPaddedVector
  by_cases h:j.val<b+1
  · rw [dif_pos h,dif_pos h];exact hGood ⟨j.val,h⟩
  · rw [dif_neg h,dif_neg h];simp only [zero_mul,abs_zero];exact mul_nonneg hB (abs_nonneg _)

end
end R604
