module
public import R604.ActualBivariateIrreducibleCut
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

@[expose] public section
namespace R604
open Set Polynomial UniqueFactorizationMonoid
noncomputable section

def bivariateFactorSize (p:RealBivariate):ℕ:=p.natDegree+(Bivariate.swap p).natDegree

theorem bivariateFactorSize_mul {p q:RealBivariate}(hp:p≠0)(hq:q≠0):
    bivariateFactorSize (p*q)=bivariateFactorSize p+bivariateFactorSize q:=by
  unfold bivariateFactorSize
  rw [Polynomial.natDegree_mul hp hq,map_mul,Polynomial.natDegree_mul
    (show Bivariate.swap p≠0 by simpa using (Bivariate.swap (R:=ℝ)).injective.ne hp)
    (show Bivariate.swap q≠0 by simpa using (Bivariate.swap (R:=ℝ)).injective.ne hq)]
  omega

theorem bivariateFactorSize_unit {p:RealBivariate}(hp:IsUnit p):bivariateFactorSize p=0:=by
  unfold bivariateFactorSize
  have h:IsUnit (Bivariate.swap p):=hp.map (Bivariate.swap (R:=ℝ)).toRingHom
  rw [Polynomial.natDegree_eq_zero_of_isUnit hp,Polynomial.natDegree_eq_zero_of_isUnit h]

theorem bivariateFactorSize_irreducible {p:RealBivariate}(hp:Irreducible p):
    1≤bivariateFactorSize p:=by
  by_contra! h
  have H:p.natDegree=0∧(Bivariate.swap p).natDegree=0:=by unfold bivariateFactorSize at h;omega
  have hD:∀i,(p.coeff i).natDegree≤0:=(bivariate_swap_degree_iff p 0).mp H.2.le
  have hpC:p=Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)):=by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero H.1,Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hD 0))]
  have hne:(p.coeff 0).coeff 0≠0:=by
    intro h;rw [h,C_0,C_0] at hpC
    exact hp.ne_zero hpC
  exact hp.not_isUnit (hpC ▸ Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)))

theorem bivariateFactorSize_prod (E:Multiset RealBivariate)(hE:∀p∈E,p≠0):
    bivariateFactorSize E.prod=(E.map bivariateFactorSize).sum:=by
  induction E using Multiset.induction_on with
  | empty=>simp [bivariateFactorSize]
  | cons p E ih=>
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,
      bivariateFactorSize_mul (hE _ (Multiset.mem_cons_self _ _))
        (Multiset.prod_ne_zero (fun h=>hE _ (Multiset.mem_cons_of_mem h) rfl))]
    congr 1
    exact ih (fun q hq=>hE q (Multiset.mem_cons_of_mem hq))

theorem bivariateFactorSize_factors {p:RealBivariate}(hp:p≠0):
    (normalizedFactors p).card≤bivariateFactorSize p:=by
  let E:=normalizedFactors p
  obtain ⟨u,hu⟩:=prod_normalizedFactors hp
  have hAll:∀q∈E,q≠0:=fun q hq=>(irreducible_of_normalized_factor _ hq).ne_zero
  have hProduct:E.prod≠0:=Multiset.prod_ne_zero (fun h=>hAll _ h rfl)
  have h:=bivariateFactorSize_prod E hAll
  have H:bivariateFactorSize p=bivariateFactorSize E.prod:=by
    rw [←hu,bivariateFactorSize_mul hProduct (Units.ne_zero u),bivariateFactorSize_unit u.isUnit,add_zero]
  rw [H,h]
  have hsum:∀E:Multiset RealBivariate,(∀q∈E,Irreducible q)→E.card≤(E.map bivariateFactorSize).sum:=by
    intro E
    induction E using Multiset.induction_on with
    | empty=>simp
    | cons q E ih=>
      intro hE
      simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
      have hq:=bivariateFactorSize_irreducible (hE q (Multiset.mem_cons_self _ _))
      have HE:=ih (fun p hp=>hE _ (Multiset.mem_cons_of_mem hp))
      omega
  exact hsum E fun q hq=>irreducible_of_normalized_factor _ hq

/-- Complete finite irreducible factor roster of size at most 2M,
with actual preservation of each bivariate degree bound. -/
theorem bivariate_factor_roster {p:RealBivariate}{M:ℕ}(hp:p≠0)(hD:bivariateDegreeLE p M):
    ∃F:Finset RealBivariate,F.card≤2*M∧
      (∀q∈F,Irreducible q∧bivariateDegreeLE q M)∧
      ∀t y:ℝ,bivariateEval p t y=0→∃q∈F,bivariateEval q t y=0:=by
  let E:=normalizedFactors p
  let F:=E.toFinset
  refine ⟨F,?_,?_,?_⟩
  · apply (Multiset.toFinset_card_le _).trans ((bivariateFactorSize_factors hp).trans ?_)
    unfold bivariateFactorSize
    have H:=(bivariate_swap_degree_iff p M).mpr hD.2
    have H':=hD.1
    omega
  · intro q hq
    have hq':q∈E:=Multiset.mem_toFinset.mp hq
    exact ⟨irreducible_of_normalized_factor _ hq',bivariate_factor_degree hp hD (dvd_of_mem_normalizedFactors hq')⟩
  · intro t y h
    obtain ⟨u,hu⟩:=prod_normalizedFactors hp
    have huπ:bivariateEval (u:RealBivariate) t y≠0:=by
      intro hz
      have H:bivariateEval ((u:RealBivariate)*(↑(u⁻¹):RealBivariate)) t y=1:=by
        simp [bivariateEval,bivariateAt]
      rw [bivariateEval_mul,hz,zero_mul] at H
      norm_num at H
    rw [←hu,bivariateEval_mul] at h
    have hProd: bivariateEval E.prod t y=0:=(mul_eq_zero.mp h).resolve_right huπ
    have H:∀E:Multiset RealBivariate,bivariateEval E.prod t y=(E.map fun q=>bivariateEval q t y).prod:=by
      intro E
      induction E using Multiset.induction_on with
      | empty=>simp [bivariateEval,bivariateAt]
      | cons q E ih=>simp [bivariateEval_mul,ih]
    rw [H] at hProd
    have hv:=Multiset.prod_eq_zero_iff.mp hProd
    obtain ⟨q,hq,hq0⟩:=Multiset.mem_map.mp hv
    exact ⟨q,Multiset.mem_toFinset.mpr hq,hq0⟩

end
end R604
