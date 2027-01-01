module
public import R604.ActualBivariateQuantitativeQE

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

theorem bivariateSylvester_mixed_degree {p q:RealBivariate}{M L m n:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q L)
    (i j:Fin (m+n)):
    (Polynomial.sylvester p q m n i j).natDegree≤Fin.addCases (fun _=>L) (fun _=>M) j:=by
  induction j using Fin.addCases <;> simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
    split_ifs <;> first | exact hp.2 _ | exact hq.2 _ | simp

/-- Exact Sylvester column count preserves separate degrees,
so fixed carrier degree times variable wall degree is linear. -/
theorem bivariateResultant_mixed_degree {p q:RealBivariate}{M L:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q L):
    (Polynomial.resultant p q).natDegree≤2*M*L:=by
  let m:=p.natDegree
  let n:=q.natDegree
  unfold Polynomial.resultant
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ hσ
  have H:((∏i:Fin (m+n),Polynomial.sylvester p q m n (σ i) i):Polynomial ℝ).natDegree≤m*L+n*M:=by
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply (Finset.sum_le_sum fun i _=>bivariateSylvester_mixed_degree hp hq (σ i) i).trans
    rw [Fin.sum_univ_add]
    change (∑i:Fin m,Fin.addCases (motive:=fun _=>ℕ) (fun _=>L) (fun _=>M) (Fin.castAdd n i))+(∑i:Fin n,Fin.addCases (motive:=fun _=>ℕ) (fun _=>L) (fun _=>M) (Fin.natAdd m i))≤m*L+n*M
    simp

  apply Polynomial.natDegree_mul_le.trans
  have hSign:(↑(Equiv.Perm.sign σ):Polynomial ℝ).natDegree=0:=by simp
  rw [hSign,zero_add]
  exact H.trans (by dsimp [m,n];nlinarith [hp.1,hq.1,Nat.mul_le_mul_right L hp.1,Nat.mul_le_mul_right M hq.1])

theorem bivariate_projection_mixed_cut {p q:RealBivariate}{M L:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q L)
    (hDeg:p.natDegree≠0∨q.natDegree≠0)
    (h:IsCoprime (p.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      (q.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))):
    ∃E:Finset ℝ,E.card≤2*M*L∧∀t y:ℝ,bivariateEval p t y=0→bivariateEval q t y=0→t∈E:=by
  refine ⟨(Polynomial.resultant p q).roots.toFinset,?_ ,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (bivariateResultant_mixed_degree hp hq))
  · intro t y hx hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (bivariateResultant_ne_zero h)]
    exact bivariateResultant_root_all hDeg hx hy

theorem actual_irreducible_branch_mixed_cut {p q:RealBivariate}{M L:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)
    (hP:bivariateDegreeLE p M)(hQ:bivariateDegreeLE q L):
    (∀t y:ℝ,bivariateEval p t y=0→bivariateEval q t y=0)∨
     ∃E:Finset ℝ,E.card≤2*M*L∧∀t y:ℝ,bivariateEval p t y=0→bivariateEval q t y=0→t∈E:=by
  let φ:=algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hPrim:=bivariate_irreducible_primitive hp hDeg
  have hIrred:Irreducible (p.map φ):=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial ℝ)) hPrim).mp hp
  rcases dvd_or_isCoprime (p.map φ) (q.map φ) hIrred with hD|hC
  · left
    obtain ⟨r,rfl⟩:=Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hPrim hD
    intro t y h
    rw [bivariateEval_mul,h,zero_mul]
  · right
    exact bivariate_projection_mixed_cut hP hQ (Or.inl hDeg.ne') hC

end
end R604
