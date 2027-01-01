module
public import R604.ActualUnivariateCut

@[expose] public section
namespace R604
open Set
open scoped Topology
noncomputable section

def cutRank (T:Finset ℝ)(x:ℝ):Fin (T.card+1):=
    ⟨(T.filter (·<x)).card,Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

def cutLabel (T:Finset ℝ)(x:ℝ):Fin (T.card+1)×Bool:=
  (cutRank T x, decide (x∈T))

theorem cutRank_equal_no_root {T:Finset ℝ}{x y:ℝ}(hxy:x≤y)
    (hRank:cutRank T x=cutRank T y):
    ∀z∈Ico x y,z∉T:=by
  have hSub:T.filter (·<x)⊆T.filter (·<y):=by
    intro z hz
    obtain ⟨hT,hLt⟩:=Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hT,hLt.trans_le hxy⟩
  have hCard:(T.filter (·<x)).card=(T.filter (·<y)).card:=congrArg Fin.val hRank
  have hEq:=Finset.eq_of_subset_of_card_le hSub hCard.ge
  intro z hz hT
  have H:z∈T.filter (·<y):=Finset.mem_filter.mpr ⟨hT,hz.2⟩
  rw [←hEq] at H
  exact hz.1.not_gt (Finset.mem_filter.mp H).2

theorem cutLabel_equal_no_root {T:Finset ℝ}{x y:ℝ}(hxy:x<y)
    (hLabel:cutLabel T x=cutLabel T y):
    ∀z∈Icc x y,z∉T:=by
  have hRank:=congrArg Prod.fst hLabel
  have hI:=cutRank_equal_no_root hxy.le hRank
  have hx:=hI x ⟨le_rfl,hxy⟩
  have hy:y∉T:=by
    have H:=congrArg Prod.snd hLabel
    simpa [cutLabel,hx] using H.symm
  intro z hz
  rcases lt_or_eq_of_le hz.2 with h|rfl
  · exact hI z ⟨hz.1,h⟩
  · exact hy

def SAExpr.scalarSet (a:SAExpr 1):Set ℝ:=
  {t|a.holds (scalarPoint t)}

theorem SAExpr.same_label_interval_subset (a:SAExpr 1){x y:ℝ}
    (hx:x∈a.scalarSet)(hxy:x≤y)(hLabel:cutLabel a.realCut x=cutLabel a.realCut y):
    Icc x y⊆a.scalarSet:=by
  intro z hz
  rcases lt_or_eq_of_le hxy with hs|rfl
  · have hNo:=cutLabel_equal_no_root hs hLabel
    have H:=a.same_on_cut_free hz.1 (fun t ht=>hNo t ⟨ht.1,ht.2.trans hz.2⟩)
    exact H.mp hx
  · have H:z=x:=le_antisymm hz.2 hz.1
    exact H.symm ▸ hx

theorem SAExpr.same_label_component (a:SAExpr 1){x y:ℝ}
    (hx:x∈a.scalarSet)(hy:y∈a.scalarSet)
    (hLabel:cutLabel a.realCut x=cutLabel a.realCut y):
    connectedComponentIn a.scalarSet x=connectedComponentIn a.scalarSet y:=by
  rcases le_total x y with hxy|hyx
  · have hI:=a.same_label_interval_subset hx hxy hLabel
    have H:=isPreconnected_Icc.subset_connectedComponentIn
      (show x∈Icc x y from ⟨le_rfl,hxy⟩) hI
    exact connectedComponentIn_eq (H (show y∈Icc x y from ⟨hxy,le_rfl⟩))
  · have hI:=a.same_label_interval_subset hy hyx hLabel.symm
    have H:=isPreconnected_Icc.subset_connectedComponentIn
      (show y∈Icc y x from ⟨le_rfl,hyx⟩) hI
    exact (connectedComponentIn_eq (H (show x∈Icc y x from ⟨hyx,le_rfl⟩))).symm

def actualRealComponents (S:Set ℝ):Type:=
  {C:Set ℝ//∃x∈S,C=connectedComponentIn S x}

/-- Count actual connected components of a genuine one-variable
Boolean polynomial formula by injecting each component into a
finite ordered root-cut label. No general CAD premise is used. -/
theorem actual_univariate_component_bound (a:SAExpr 1):
    Finite (actualRealComponents a.scalarSet) ∧
      Nat.card (actualRealComponents a.scalarSet)≤2*(a.size*a.degree+1):=by
  classical
  let C:=actualRealComponents a.scalarSet
  have hRep:∀K:C,∃x∈a.scalarSet,K.val=connectedComponentIn a.scalarSet x:=fun K=>K.property
  choose rep hrep hEq using hRep
  let f:C→Fin (a.realCut.card+1)×Bool:=fun K=>cutLabel a.realCut (rep K)
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    rw [hEq K,hEq K']
    exact a.same_label_component (hrep K) (hrep K') h
  have : Finite C:=Finite.of_injective f hf
  refine ⟨inferInstance,?_⟩
  have H:=Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at H
  rw [mul_comm] at H
  exact H.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right a.realCut_card _))

/-- True one-dimensional version of the polynomial branch count with
arbitrary real coefficients and arbitrary quantifier-free Boolean
complexity, all L >= 1. Both finiteness and the component count
are explicit; the count is linear in wall degree. -/
theorem actual_line_semialgebraic_branch_count {S:Set (Ambient 1)}{D L:ℕ}
    (hS:SemialgebraicComplexity D S)(P:MvPolynomial (Fin 1) ℝ)
    (hP:P.totalDegree≤L)(hL:1≤L):
    let A:={t:ℝ|scalarPoint t∈S ∧ saEval P (scalarPoint t)≠0}
    Finite (actualRealComponents A) ∧
      Nat.card (actualRealComponents A)≤2*((D+3)*(D+1)+1)*L:=by
  obtain ⟨a,ha,hDa,rfl⟩:=hS
  let b:=SAExpr.conj a (SAExpr.neg (SAExpr.eqZero P))
  have hEq:b.scalarSet={t:ℝ|scalarPoint t∈a.denotation ∧ saEval P (scalarPoint t)≠0}:=by
    ext t
    rfl
  have H:=actual_univariate_component_bound b
  rw [hEq] at H
  refine ⟨H.1,H.2.trans ?_⟩
  have hSize:b.size≤D+3:=by simp [b,SAExpr.size];omega
  have hDeg:b.degree≤(D+1)*L:=by
    simp [b,SAExpr.degree]
    constructor
    · exact hDa.trans (by nlinarith)
    · exact hP.trans (by nlinarith)
  have HH:=Nat.mul_le_mul hSize hDeg
  have hF:b.size*b.degree+1≤((D+3)*(D+1)+1)*L:=by
    rw [← Nat.mul_assoc] at HH
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 hF

end
end R604
