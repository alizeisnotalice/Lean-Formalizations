module
public import R604.ActualAffineColumnQE

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem finite_choices_padded {L:ℕ}(C:Finset ℝ)(hC:C.card≤L):
    ∃s:Fin L→ℝ,∀q∈C,∃i,s i=q:=by
  let e: (↥C) ↪ Fin L := (Fintype.equivFin (↥C)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hC))
  let s:Fin L→ℝ:=fun i=>if h:∃r:↥C,e r=i then (Classical.choose h).val else 0
  refine ⟨s,fun q hq=>⟨e ⟨q,hq⟩,?_⟩⟩
  have h:∃r:↥C,e r=e ⟨q,hq⟩:=⟨⟨q,hq⟩,rfl⟩
  have H:Classical.choose h=(⟨q,hq⟩:↥C):=e.injective (Classical.choose_spec h)
  unfold s
  rw [dif_pos h,H]

def cadMarkerAffineBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (m+2) n).comp (X+2)

def cadMarkerTranslationLengthPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationAllCandidatesCardPoly m).comp (cadMarkerAffineBudgetPoly m n)+1

def cadMarkerTranslationConstantPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationConstantPoly m).comp (cadMarkerAffineBudgetPoly m n)

/-- The analytic far-basis induction's scalar translation input is
actually obtained from the already verified uniform Lemma 5.2, for
every affine functional on each true normalized fiber vector graph. -/
theorem actual_far_translation_from_column_graphs {m n E:ℕ}{a c:ℝ}
    (D:FiberChainData n a c)(hac:a<c)(y:Ambient m)
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
    (hy:y∈V)(hS:Ioo a c⊆S y)
    (hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
    (A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j≤D.b,(A j).size≤E)(hAD:∀j≤D.b,(A j).degree≤E)
    (hA:∀j≤D.b,∀z:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A j).holds (concatAmbient (cadTuplePoint z ![t]) v)↔z∈V∧t∈S z∧v=X j z t):
    FarScalarTranslation D ((cadMarkerTranslationLengthPoly m n).eval E)
      (((cadMarkerTranslationConstantPoly m n).eval E:ℕ):ℝ):=by
  intro j hj ell q df hDer
  have H:=actual_affine_column_graph_quantitative V S (X j) (A j) (hAS j hj) (hAD j hj) (hA j hj) ell q
  have hSize:(cadMarkerAffineBudgetPoly m n).eval E=(cadExistBlockBudgetPoly (m+2) n).eval (E+2):=by
    simp [cadMarkerAffineBudgetPoly,Polynomial.eval_comp]
  rw [←hSize] at H
  obtain ⟨B,hBS,hBD,C,hC,hTrans⟩:=actual_lemma_5_2_uniform_full H
  have hCard: (C y a c a c).card≤(cadMarkerTranslationLengthPoly m n).eval E:=by
    have H:=(hC y hy a c a c).1
    simp [cadMarkerTranslationLengthPoly,Polynomial.eval_comp]
    omega
  obtain ⟨s,hs⟩:=finite_choices_padded (C y a c a c) hCard
  refine ⟨s,fun t ht=>?_⟩
  have hD:∀u∈Ioo a c,HasDerivAt (fun t=>ell (X j y t)+q) (df u) u:=by
    intro u hu
    apply (hDer u hu).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
    rw [hX j hj z hz]
  obtain ⟨v,hv,hvB⟩:=hTrans y hy a c a c hac hS (subset_rfl) (fun u hu=>(hD u hu).differentiableAt) t ht
  obtain ⟨i,hi⟩:=hs v hv
  refine ⟨i,?_⟩
  rw [hi,←hX j hj t ht]
  simpa [cadMarkerTranslationConstantPoly,Polynomial.eval_comp,(hD t ht).deriv] using hvB

end
end R604
