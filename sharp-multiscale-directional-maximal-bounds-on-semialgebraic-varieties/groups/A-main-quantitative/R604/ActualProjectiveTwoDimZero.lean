module
public import R604.ActualZeroDimensionalFibers

@[expose] public section
namespace R604
open Set
noncomputable section

def projectiveTwoPath (i:Fin 2):Fin 2→Polynomial ℝ:=
  fun j=>if j=i then 1 else Polynomial.X

theorem projectiveTwoPath_degree (i j:Fin 2):(projectiveTwoPath i j).natDegree≤1:=by
  unfold projectiveTwoPath
  split <;> simp

theorem projectiveTwoPath_hits (v:Ambient 2) (hv:IsProjectiveRep v):
    ∃i:Fin 2,∃t:ℝ,polynomialPath (projectiveTwoPath i) t=v:=by
  obtain ⟨i,hi,hv⟩:=hv
  let j:Fin 2:=if i=0 then 1 else 0
  have hj:j≠i:=by fin_cases i <;> simp [j]
  refine ⟨i,v j,?_⟩
  ext k
  change (projectiveTwoPath i k).eval (v j)=v k
  unfold projectiveTwoPath
  split
  · rename_i h
    rw [h,Polynomial.eval_one,hi]
  · rename_i h
    have hK:k=j:=by fin_cases i <;> fin_cases k <;> simp_all [j]
    rw [Polynomial.eval_X,hK]

/-- Exact zero-dimensional projective carriers in the plane have at
most 2D² points. No separation or generic-position hypothesis is used. -/
theorem actual_projectiveTwo_zero_card {D:ℕ} (Z:Set (Ambient 2))
    (hRep:∀v∈Z,IsProjectiveRep v) (hSA:SemialgebraicComplexity D Z)
    (hDim:realDimensionLE Z 0):
    Z.Finite∧Z.ncard≤2*D^2:=by
  classical
  obtain ⟨a,haS,haD,rfl⟩:=hSA
  let T:=fun i:Fin 2=>univariateCutRoots (a.polynomialAtoms (projectiveTwoPath i))
  have hT:∀i,(T i).card≤D^2:=by
    intro i
    unfold T
    calc
      _≤ (a.polynomialAtoms (projectiveTwoPath i)).card*(a.degree*1):=
        univariateCutRoots_card _ (a.polynomialAtoms_degree _ (projectiveTwoPath_degree i))
      _≤D^2:=by rw [mul_one,pow_two];exact Nat.mul_le_mul ((a.polynomialAtoms_card _).trans haS) haD
  let U:Finset (Ambient 2):=Finset.univ.biUnion (fun i=> (T i).image (polynomialPath (projectiveTwoPath i)))
  have hSub:a.denotation⊆(U:Set (Ambient 2)):=by
    intro v hv
    obtain ⟨i,t,ht⟩:=projectiveTwoPath_hits v (hRep v hv)
    let j:Fin 2:=if i=0 then 1 else 0
    have hj:j≠i:=by fin_cases i <;> simp [j]
    have hX:projectiveTwoPath i j=Polynomial.X:=if_neg hj
    have ht':polynomialPath (projectiveTwoPath i) t∈a.denotation:=ht ▸ hv
    have H:=actual_zero_dimensional_path a hDim (projectiveTwoPath i) j hX ht'
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,H,ht⟩⟩
  refine ⟨U.finite_toSet.subset hSub,(Set.ncard_le_ncard hSub U.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc
    _≤∑i:Fin 2, ((T i).image (polynomialPath (projectiveTwoPath i))).card:=Finset.card_biUnion_le
    _≤∑i:Fin 2,D^2:=Finset.sum_le_sum (fun i hi=>Finset.card_image_le.trans (hT i))
    _=2*D^2:=by simp

end
end R604
