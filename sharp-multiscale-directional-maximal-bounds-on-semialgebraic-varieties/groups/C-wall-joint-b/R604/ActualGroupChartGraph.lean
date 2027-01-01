module
public import R604.ActualCADSemialgebraicPartition
public import R604.ActualMarkerGroupCarrier

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def groupChartEmbedding {a k:ℕ}(e:Fin k↪Fin a)(d:ℕ):Fin (k+d)↪Fin (a+d) where
  toFun:=Fin.addCases (fun i=>Fin.castAdd d (e i)) (Fin.natAdd a)
  inj':=by
    intro i j h
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp only [Fin.addCases_left] at h
      exact congrArg (Fin.castAdd d) (e.injective (Fin.ext (congrArg (fun i:Fin (a+d)=>i.val) h)))
    · simp only [Fin.addCases_left,Fin.addCases_right] at h
      have H:=congrArg (fun i:Fin (a+d)=>i.val) h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at H
      exact (by omega:False).elim
    · simp only [Fin.addCases_left,Fin.addCases_right] at h
      have H:=congrArg (fun i:Fin (a+d)=>i.val) h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at H
      exact (by omega:False).elim
    · simp only [Fin.addCases_right] at h
      exact congrArg (Fin.natAdd k) (Fin.ext (by
        have H:=congrArg (fun i:Fin (a+d)=>i.val) h
        simpa only [Fin.val_natAdd,Nat.add_left_cancel_iff] using H))

theorem groupChartEmbedding_concat {a k d:ℕ}(e:Fin k↪Fin a)(x:Ambient a)(v:Ambient d):
    coordinateProjection (groupChartEmbedding e d) (concatAmbient x v)=
      concatAmbient (coordinateProjection e x) v:=by
  ext i
  induction i using Fin.addCases <;> simp [groupChartEmbedding,coordinateProjection,concatAmbient]

def groupChartRestriction {a d:ℕ}(A:SAExpr a):SAExpr (a+d):=
  A.subst (fun i=>MvPolynomial.X (Fin.castAdd d i))

theorem groupChartRestriction_exact {a d:ℕ}(A:SAExpr a)(x:Ambient a)(v:Ambient d):
    (groupChartRestriction A).holds (concatAmbient x v)↔A.holds x:=by
  unfold groupChartRestriction
  rw [SAExpr.subst_holds]
  have h:saPolynomialMap (fun i:Fin a=>MvPolynomial.X (Fin.castAdd d i)) (concatAmbient x v)=x:=by
    ext i;simp [saPolynomialMap,saEval,concatAmbient]
  rw [h]

theorem groupChartRestriction_bound {a d D:ℕ}(A:SAExpr a)(hS:A.size≤D)(hD:A.degree≤D):
    (groupChartRestriction (d:=d) A).size≤D∧(groupChartRestriction (d:=d) A).degree≤D:=by
  unfold groupChartRestriction
  refine ⟨by simpa [SAExpr.subst_size] using hS,?_⟩
  exact (SAExpr.subst_degree (L:=1) _ (fun i=>by simp) _).trans (by simpa using hD)

/-- Transfer the actual group graph to the true free-coordinate chart
using only coordinate projection and exact QE. Original directions
are not changed, and the ambient parameter dimension can be arbitrary. -/
theorem actual_group_chart_graph {a n s D B:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient n}
    (h:GroupCarrier D a S V)(A:SAExpr a)(hAS:A.size≤B)(hAD:A.degree≤B)
    (hSub:A.denotation⊆S)(C:CADFreeChart A.denotation):
    GroupCarrier (cadExistBlockBudget (C.m+s*n) (a+s*n) (D+B+2*(C.m+s*n)+4)
      +cadExistBlockBudget C.m a (B+2*C.m+2)) C.m C.U (V∘C.f):=by
  obtain ⟨G,hGS,hGD,hG⟩:=h.2.1
  let H:SAExpr (a+s*n):=.conj G (groupChartRestriction A)
  have hR:=groupChartRestriction_bound (d:=s*n) A hAS hAD
  have hHS:H.size≤D+B+2:=by unfold H;simp only [SAExpr.size];omega
  have hHD:H.degree≤D+B+2:=by unfold H;simp only [SAExpr.degree];exact max_le (by omega) (by omega)
  have hH:H.denotation=groupGraphPoint V '' A.denotation:=by
    ext w
    constructor
    · intro hw
      change G.holds w ∧ (groupChartRestriction A).holds w at hw
      change w∈G.denotation ∧ _ at hw
      rw [hG] at hw
      obtain ⟨hW,hA⟩:=hw
      obtain ⟨x,hx,rfl⟩:=hW
      have hGraph:groupGraphPoint V x=concatAmbient x (markerGroupEncode (V x)):=rfl
      rw [hGraph,groupChartRestriction_exact] at hA
      exact ⟨x,hA,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      change G.holds (groupGraphPoint V x)∧(groupChartRestriction A).holds (groupGraphPoint V x)
      constructor
      · change groupGraphPoint V x∈G.denotation
        rw [hG]
        exact ⟨x,hSub hx,rfl⟩
      · change (groupChartRestriction A).holds (concatAmbient x (markerGroupEncode (V x)))
        exact (groupChartRestriction_exact A x _).mpr hx
  obtain ⟨J,hJS,hJD,hJ⟩:=actual_cad_coordinate_quantitative_qe H hHS hHD (groupChartEmbedding C.e (s*n))
  have hImage:coordinateProjection (groupChartEmbedding C.e (s*n)) '' H.denotation=
      groupGraphPoint (V∘C.f) '' C.U:=by
    rw [hH]
    ext w
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have hx':x∈C.f '' C.U:=C.range_eq.symm ▸ hx
      obtain ⟨u,hu,rfl⟩:=hx'
      refine ⟨u,hu,?_⟩
      change concatAmbient u (markerGroupEncode (V (C.f u)))=
        coordinateProjection (groupChartEmbedding C.e (s*n)) (concatAmbient (C.f u) (markerGroupEncode (V (C.f u))))
      rw [groupChartEmbedding_concat,C.inverse_coordinates u hu]
    · rintro ⟨u,hu,rfl⟩
      refine ⟨groupGraphPoint V (C.f u),⟨C.f u,C.mapsTo hu,rfl⟩,?_⟩
      change coordinateProjection (groupChartEmbedding C.e (s*n)) (concatAmbient (C.f u) (markerGroupEncode (V (C.f u))))=
        concatAmbient u (markerGroupEncode (V (C.f u)))
      rw [groupChartEmbedding_concat,C.inverse_coordinates u hu]
  have hU:=C.domain_quantitative ⟨A,hAS,hAD,rfl⟩
  rw [hImage] at hJ
  obtain ⟨U,hUS,hUD,hUE⟩:=hU
  have hBudget:D+B+2+2*(C.m+s*n)+2=D+B+2*(C.m+s*n)+4:=by omega
  rw [hBudget] at hJS hJD
  exact ⟨⟨U,by omega,by omega,hUE⟩,⟨J,by omega,by omega,hJ⟩,ambient_dimension_le _ _⟩

end
end R604
