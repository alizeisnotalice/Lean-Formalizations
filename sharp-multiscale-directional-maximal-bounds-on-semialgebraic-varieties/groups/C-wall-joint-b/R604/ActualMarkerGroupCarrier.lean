module
public import R604.ActualMarkerFarVectorGraph

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def cadGroupColumnSubst (m n d:ℕ)(j:Fin d):Fin (m+n)→MvPolynomial (Fin (m+d*n)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd (d*n) i))
    (fun i=>MvPolynomial.X (Fin.natAdd m (finProdFinEquiv (j,i))))

theorem cadGroupColumnSubst_degree (m n d:ℕ)(j:Fin d)(i:Fin (m+n)):
    (cadGroupColumnSubst m n d j i).totalDegree≤1:=by
  induction i using Fin.addCases <;> simp [cadGroupColumnSubst]

def markerGroupDecode {n d:ℕ}(v:Ambient (d*n))(j:Fin d):Ambient n:=
  WithLp.toLp 2 (fun i=>v (finProdFinEquiv (j,i)))

def markerGroupEncode {n d:ℕ}(V:Fin d→Ambient n):Ambient (d*n):=
  WithLp.toLp 2 (fun i=>V (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem markerGroupDecode_encode {n d:ℕ}(V:Fin d→Ambient n)(i:Fin d):
    markerGroupDecode (markerGroupEncode V) i=V i:=by
  ext k
  simp only [markerGroupDecode,markerGroupEncode,PiLp.toLp_apply,Equiv.symm_apply_apply]

theorem markerGroupEncode_decode {n d:ℕ}(v:Ambient (d*n)):
    markerGroupEncode (markerGroupDecode v)=v:=by
  ext k
  simp only [markerGroupEncode,markerGroupDecode,PiLp.toLp_apply]
  rw [show (finProdFinEquiv.symm k).1= (finProdFinEquiv.symm k).1 by rfl]
  have H:((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2)=finProdFinEquiv.symm k:=Prod.eta _
  rw [H,Equiv.apply_symm_apply]

theorem cadGroupColumnSubst_eval {m n d:ℕ}(j:Fin d)(y:Ambient m)(v:Ambient (d*n)):
    saPolynomialMap (cadGroupColumnSubst m n d j) (concatAmbient y v)=concatAmbient y (markerGroupDecode v j):=by
  ext i
  induction i using Fin.addCases <;> simp [saPolynomialMap,saEval,cadGroupColumnSubst,concatAmbient,markerGroupDecode]

def cadMarkerGroupGraphFormula {m n d:ℕ}(B:Fin d→SAExpr (m+n)):SAExpr (m+d*n):=
  SAExpr.fixedAll (fun j=>(B j).subst (cadGroupColumnSubst m n d j))

theorem cadMarkerGroupGraphFormula_exact {m n d:ℕ}(B:Fin d→SAExpr (m+n))(y:Ambient m)(v:Ambient (d*n)):
    (cadMarkerGroupGraphFormula B).holds (concatAmbient y v)↔
      ∀j:Fin d,(B j).holds (concatAmbient y (markerGroupDecode v j)):=by
  simp [cadMarkerGroupGraphFormula,SAExpr.fixedAll_exact,SAExpr.subst_holds,cadGroupColumnSubst_eval]

theorem ambient_dimension_le (m:ℕ)(S:Set (Ambient m)):realDimensionLE S m:=by
  intro j hj H
  obtain ⟨e,he⟩:=H
  exact (not_le_of_gt hj) (by simpa using Fintype.card_le_of_embedding e)

def cadMarkerGroupBudgetPoly (m n d:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly m (d*n)).comp (1+Polynomial.C d*(X+1))+(1+Polynomial.C d*(X+1))

/-- Combine the true single-valued comparison vector graphs into
one real group carrier over the original lower-dimensional y,
with actual polynomial graph and domain complexity. No extra
independent parameter is introduced by the interval endpoints,
sample marker or the selected far witness. -/
theorem actual_marker_group_carrier {m n d E:ℕ}(B:Fin d→SAExpr (m+n))
    (hB:∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j))
    (hBS:∀j,(B j).size≤E)(hBD:∀j,(B j).degree≤E):
    ∃S:Set (Ambient m),∃V:Ambient m→Fin d→Ambient n,
      GroupCarrier ((cadMarkerGroupBudgetPoly m n d).eval E) m S V∧
      ∀y:Ambient m,∀U:Fin d→Ambient n,(∀j,(B j).holds (concatAmbient y (U j)))↔y∈S∧V y=U:=by
  let G:=cadMarkerGroupGraphFormula B
  have hG:=SAExpr.fixedAll_bound (D:=E) (fun j=>(B j).subst (cadGroupColumnSubst m n d j)) (by
    intro j
    exact ⟨by simpa [SAExpr.subst_size] using hBS j,(SAExpr.subst_degree _ (cadGroupColumnSubst_degree m n d j) _).trans (by simpa using hBD j)⟩)
  have hGS:G.size≤1+d*(E+1):=by simpa [G,cadMarkerGroupGraphFormula] using hG.1
  have hGD:G.degree≤1+d*(E+1):=by
    -- Empty vector tuples use a truth formula of degree zero.
    by_cases hd:d=0
    · subst d;simp [G,cadMarkerGroupGraphFormula,SAExpr.fixedAll,SAExpr.andList,SAExpr.degree]
    · exact hG.2.trans (by have h:=Nat.one_le_iff_ne_zero.mpr hd; nlinarith)
  obtain ⟨P,hPS,hPD,hP⟩:=actual_cad_quantitative_block_existential G hGS hGD
  let S:=P.denotation
  let V:=fun y:Ambient m=>fun j:Fin d=>if h:∃w:Ambient n,(B j).holds (concatAmbient y w) then Classical.choose h else 0
  have hE:(cadMarkerGroupBudgetPoly m n d).eval E=
      cadExistBlockBudget m (d*n) (1+d*(E+1))+(1+d*(E+1)):=by
    simp [cadMarkerGroupBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]
  have hEq:∀y:Ambient m,∀U:Fin d→Ambient n,(∀j,(B j).holds (concatAmbient y (U j)))↔y∈S∧V y=U:=by
    intro y U
    constructor
    · intro h
      have hy:y∈S:=by
        change P.holds y
        apply (hP y).mpr
        refine ⟨markerGroupEncode U,(cadMarkerGroupGraphFormula_exact B y _).mpr (fun j=>?_ )⟩
        rw [markerGroupDecode_encode]
        exact h j
      refine ⟨hy,?_⟩
      funext j
      have h':∃w:Ambient n,(B j).holds (concatAmbient y w):=⟨U j,h j⟩
      unfold V
      rw [dif_pos h']
      exact hB j y _ _ (Classical.choose_spec h') (h j)
    · rintro ⟨hy,rfl⟩
      obtain ⟨u,hu⟩:=(hP y).mp hy
      have hu':∀j,(B j).holds (concatAmbient y (markerGroupDecode u j)):=(cadMarkerGroupGraphFormula_exact B y u).mp hu
      intro j
      have h':∃w:Ambient n,(B j).holds (concatAmbient y w):=⟨markerGroupDecode u j,hu' j⟩
      unfold V
      rw [dif_pos h']
      exact Classical.choose_spec h'
  have hGraph:G.denotation=groupGraphPoint V '' S:=by
    ext x
    obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=d*n) x
    change G.holds (concatAmbient y (WithLp.toLp 2 v))↔_
    constructor
    · intro h
      have h':=(cadMarkerGroupGraphFormula_exact B y _).mp h
      obtain ⟨hy,hV⟩:=(hEq y _).mp h'
      refine ⟨y,hy,?_⟩
      change concatAmbient y (markerGroupEncode (V y))=concatAmbient y (WithLp.toLp 2 v)
      rw [hV,markerGroupEncode_decode]
    · rintro ⟨z,hz,he⟩
      change concatAmbient z (markerGroupEncode (V z))=concatAmbient y (WithLp.toLp 2 v) at he
      obtain ⟨rfl,hv⟩:=concatAmbient_injective_pair he
      rw [←hv,cadMarkerGroupGraphFormula_exact]
      intro j
      rw [markerGroupDecode_encode]
      exact (hEq z _).mpr ⟨hz,rfl⟩ j
  refine ⟨S,V,⟨⟨P,?_,?_,rfl⟩,⟨G,?_,?_,hGraph⟩,ambient_dimension_le m S⟩,hEq⟩
  all_goals rw [hE] <;> omega

end
end R604
