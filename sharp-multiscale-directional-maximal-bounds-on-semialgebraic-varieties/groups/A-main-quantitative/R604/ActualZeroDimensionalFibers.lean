module
public import R604.ActualPolynomialPath

@[expose] public section
namespace R604
open Set Metric
noncomputable section

/-- A hit outside the actual root roster would produce an open interval
of hits along the polynomial path. For a coordinate parametrization
that contradicts the literal dimension-zero predicate. -/
theorem actual_zero_dimensional_path {n:ℕ} (a:SAExpr n)
    (hDim:realDimensionLE a.denotation 0) (g:Fin n→Polynomial ℝ)
    (j:Fin n) (hj:g j=Polynomial.X):
    {t:ℝ|polynomialPath g t∈a.denotation}⊆
      (univariateCutRoots (a.polynomialAtoms g):Set ℝ):=by
  intro t ht
  by_contra hcut
  let T: Set ℝ := (univariateCutRoots (a.polynomialAtoms g):Set ℝ)
  have hOpen:IsOpen Tᶜ:=(Finset.finite_toSet _).isClosed.isOpen_compl
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.mp hOpen t hcut
  have hAll:∀u∈Ioo (t-ε) (t+ε),polynomialPath g u∈a.denotation:=by
    intro u hu
    have hControl:∀s∈uIcc t u,s∉T:=by
      intro s hs
      have hmin: min t u≤s:=hs.1
      have hmax:s≤max t u:=hs.2
      have H:|s-t|<ε:=abs_lt.mpr ⟨
        by rcases min_cases t u with h|h <;> rw [h.1] at hmin <;> linarith [hu.1],
        by rcases max_cases t u with h|h <;> rw [h.1] at hmax <;> linarith [hu.2]⟩
      exact hBall (by simpa [Metric.mem_ball,Real.dist_eq] using H)
    rcases le_total t u with h|h
    · have hNo:∀s∈Icc t u,s∉univariateCutRoots (a.polynomialAtoms g):=by
        intro s hs;exact hControl s (by rwa [uIcc_of_le h])
      exact (a.polynomialPath_sign g h hNo).mp ht
    · have hNo:∀s∈Icc u t,s∉univariateCutRoots (a.polynomialAtoms g):=by
        intro s hs;exact hControl s (by rwa [uIcc_comm,uIcc_of_le h])
      exact (a.polynomialPath_sign g h hNo).mpr ht
  let e:Fin 1↪Fin n:=⟨fun _=>j,fun _ _ _=>Subsingleton.elim _ _⟩
  have hImage:realLineIso '' Ioo (t-ε) (t+ε)⊆coordinateProjection e '' a.denotation:=by
    rintro x ⟨s,hs,rfl⟩
    refine ⟨polynomialPath g s,hAll s hs,?_⟩
    ext i
    change (g j).eval s=s
    rw [hj,Polynomial.eval_X]
  have hNon:(realLineIso '' Ioo (t-ε) (t+ε)).Nonempty:=⟨realLineIso t,t,⟨by linarith,by linarith⟩,rfl⟩
  have hOpen':IsOpen (realLineIso '' Ioo (t-ε) (t+ε)):=realLineIso.toHomeomorph.isOpenMap _ isOpen_Ioo
  have hInt:(interior (coordinateProjection e '' a.denotation)).Nonempty:=hNon.mono (interior_maximal hImage hOpen')
  exact hDim 1 (by norm_num) ⟨e,hInt⟩

theorem zero_dimensional_polynomial_path_card {n:ℕ} (a:SAExpr n)
    (hDim:realDimensionLE a.denotation 0) (g:Fin n→Polynomial ℝ)
    (j:Fin n) (hj:g j=Polynomial.X) {L:ℕ} (hg:∀i,(g i).natDegree≤L):
    ({t:ℝ|polynomialPath g t∈a.denotation}).Finite∧
      ({t:ℝ|polynomialPath g t∈a.denotation}).ncard≤a.size*a.degree*L:=by
  have hSub:=actual_zero_dimensional_path a hDim g j hj
  have hF:((univariateCutRoots (a.polynomialAtoms g):Finset ℝ):Set ℝ).Finite:=Finset.finite_toSet _
  refine ⟨hF.subset hSub,(Set.ncard_le_ncard hSub hF).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc
    _≤(a.polynomialAtoms g).card*(a.degree*L):=univariateCutRoots_card _ (a.polynomialAtoms_degree g hg)
    _≤a.size*a.degree*L:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_right _ (a.polynomialAtoms_card g)

end
end R604
