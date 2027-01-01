module
public import R604.PublicPaperVocabulary
public import R604.ActualScalarParameterFibers

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: scalarPoint

def mvToUnivariate (p:MvPolynomial (Fin 1) ℝ):Polynomial ℝ:=
  MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p

theorem mvToUnivariate_ne_zero {p:MvPolynomial (Fin 1) ℝ}(hp:p≠0):
    mvToUnivariate p≠0:=by
  intro he
  apply hp
  exact (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective (he.trans (map_zero _).symm)

theorem mvToUnivariate_degree (p:MvPolynomial (Fin 1) ℝ):
    (mvToUnivariate p).natDegree≤p.totalDegree:=by
  by_contra! H
  have hNZ:(mvToUnivariate p).coeff (mvToUnivariate p).natDegree≠0:=by
    rw [Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h
    rw [h,Polynomial.natDegree_zero] at H
    omega
  unfold mvToUnivariate at hNZ
  rw [MvPolynomial.coeff_uniqueAlgEquiv] at hNZ
  have hmem:=MvPolynomial.mem_support_iff.mpr hNZ
  have HI:=MvPolynomial.le_totalDegree hmem
  exact H.not_ge (by simpa [mvToUnivariate,Finsupp.sum_single_index] using HI)

theorem mvToUnivariate_eval (p:MvPolynomial (Fin 1) ℝ)(t:ℝ):
    (mvToUnivariate p).eval t=saEval p (scalarPoint t):=by
  change (mvToUnivariate p).eval₂ (RingHom.id ℝ) t =
    p.eval₂ (RingHom.id ℝ) (fun _=>t)
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv

def SAExpr.realCut (a:SAExpr 1):Finset ℝ:=
  (mvToUnivariate a.cutPolynomial).roots.toFinset

theorem SAExpr.realCut_card (a:SAExpr 1):a.realCut.card≤a.size*a.degree:=by
  unfold SAExpr.realCut
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    ((mvToUnivariate_degree _).trans a.cutPolynomial_degree))

theorem SAExpr.realCut_nonzero (a:SAExpr 1){t:ℝ}(ht:t∉a.realCut)
    (p:MvPolynomial (Fin 1) ℝ)(hp:p∈a.atoms)(hne:p≠0):saEval p (scalarPoint t)≠0:=by
  intro hz
  apply ht
  unfold SAExpr.realCut
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (mvToUnivariate_ne_zero a.cutPolynomial_ne_zero)).mpr
  rw [Polynomial.IsRoot,mvToUnivariate_eval]
  unfold saEval SAExpr.cutPolynomial
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp,hne⟩) hz

/-- On every genuine cut-free interval, the full Boolean description
has a constant value, including atoms which vanish identically. -/
theorem SAExpr.same_on_cut_free (a:SAExpr 1){x y:ℝ}(hxy:x≤y)
    (hNo:∀t∈Icc x y,t∉a.realCut):
    a.holds (scalarPoint x)↔a.holds (scalarPoint y):=by
  have hEval : ∀p∈a.atoms,
      (saEval p (scalarPoint x)=0↔saEval p (scalarPoint y)=0) ∧
      (0<saEval p (scalarPoint x)↔0<saEval p (scalarPoint y)):=by
    intro p hp
    by_cases hZ:p=0
    · simp [hZ,saEval]
    have hx:=a.realCut_nonzero (hNo x ⟨le_rfl,hxy⟩) p hp hZ
    have hy:=a.realCut_nonzero (hNo y ⟨hxy,le_rfl⟩) p hp hZ
    refine ⟨iff_of_false hx hy,?_⟩
    have hC:Continuous (fun t:ℝ=>saEval p (scalarPoint t)):=by
      simp_rw [←mvToUnivariate_eval]
      exact Polynomial.continuous _
    constructor
    · intro hxP
      by_contra! hyP
      obtain ⟨z,hz,h0⟩:=intermediate_value_Icc' hxy hC.continuousOn
        (show (0:ℝ)∈Icc (saEval p (scalarPoint y)) (saEval p (scalarPoint x)) from ⟨hyP,hxP.le⟩)
      exact a.realCut_nonzero (hNo z hz) p hp hZ h0
    · intro hyP
      by_contra! hxP
      obtain ⟨z,hz,h0⟩:=intermediate_value_Icc hxy hC.continuousOn
        (show (0:ℝ)∈Icc (saEval p (scalarPoint x)) (saEval p (scalarPoint y)) from ⟨hxP,hyP.le⟩)
      exact a.realCut_nonzero (hNo z hz) p hp hZ h0
  clear hNo hxy
  induction a with
  | truth|falsity=>simp [SAExpr.holds]
  | eqZero p=>exact (hEval p (Finset.mem_singleton_self _)).1
  | gtZero p=>exact (hEval p (Finset.mem_singleton_self _)).2
  | neg a ih=>exact not_congr (ih hEval)
  | conj a b ia ib|disj a b ia ib=>
    have ha:=ia (fun p hp=>hEval p (Finset.mem_union_left _ hp))
    have hb:=ib (fun p hp=>hEval p (Finset.mem_union_right _ hp))
    simp only [SAExpr.holds,ha,hb]

end
end R604
