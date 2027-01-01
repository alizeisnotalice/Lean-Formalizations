module
public import R604.ActualBivariateFactorRoster

@[expose] public section
namespace R604
open Set Polynomial UniqueFactorizationMonoid
noncomputable section

def bivariateFactors (p:RealBivariate):Finset RealBivariate:=(normalizedFactors p).toFinset

theorem bivariateFactors_card {p:RealBivariate}{M:ℕ}(hp:p≠0)(hD:bivariateDegreeLE p M):
    (bivariateFactors p).card≤2*M:=by
  unfold bivariateFactors
  apply (Multiset.toFinset_card_le _).trans ((bivariateFactorSize_factors hp).trans ?_)
  unfold bivariateFactorSize
  have H:=(bivariate_swap_degree_iff p M).mpr hD.2
  have H':=hD.1
  omega

theorem bivariateFactors_properties {p q:RealBivariate}{M:ℕ}(hp:p≠0)(hD:bivariateDegreeLE p M)
    (hq:q∈bivariateFactors p):Irreducible q∧bivariateDegreeLE q M:=by
  have hq':q∈normalizedFactors p:=Multiset.mem_toFinset.mp hq
  exact ⟨irreducible_of_normalized_factor _ hq',bivariate_factor_degree hp hD (dvd_of_mem_normalizedFactors hq')⟩

theorem bivariateFactors_root {p:RealBivariate}(hp:p≠0){t y:ℝ}(h:bivariateEval p t y=0):
    ∃q∈bivariateFactors p,bivariateEval q t y=0:=by
  let E:=normalizedFactors p
  obtain ⟨u,hu⟩:=prod_normalizedFactors hp
  have huπ:bivariateEval (u:RealBivariate) t y≠0:=by
    intro hz
    have H:bivariateEval ((u:RealBivariate)*(↑(u⁻¹):RealBivariate)) t y=1:=by simp [bivariateEval,bivariateAt]
    rw [bivariateEval_mul,hz,zero_mul] at H
    norm_num at H
  rw [←hu,bivariateEval_mul] at h
  have hProd:bivariateEval E.prod t y=0:=(mul_eq_zero.mp h).resolve_right huπ
  have H:∀E:Multiset RealBivariate,bivariateEval E.prod t y=(E.map fun q=>bivariateEval q t y).prod:=by
    intro E
    induction E using Multiset.induction_on with
    | empty=>simp [bivariateEval,bivariateAt]
    | cons q E ih=>simp [bivariateEval_mul,ih]
  rw [H] at hProd
  obtain ⟨q,hq,hq0⟩:=Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hProd)
  exact ⟨q,Multiset.mem_toFinset.mpr hq,hq0⟩

theorem bivariateFactors_coprime {p q r:RealBivariate}(hq:q∈bivariateFactors p)(hr:r∈bivariateFactors p)
    (hne:q≠r)(hDeg:0<q.natDegree):
    IsCoprime (q.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      (r.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))) :=by
  have hq':q∈normalizedFactors p:=Multiset.mem_toFinset.mp hq
  have hr':r∈normalizedFactors p:=Multiset.mem_toFinset.mp hr
  have Hq:=irreducible_of_normalized_factor _ hq'
  have Hr:=irreducible_of_normalized_factor _ hr'
  let φ:=algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hPrim:=bivariate_irreducible_primitive Hq hDeg
  have hIrred:Irreducible (q.map φ):=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial ℝ)) hPrim).mp Hq
  apply hIrred.coprime_iff_not_dvd.mpr
  intro hD
  have h:=Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hPrim hD
  have hAssoc:=Hq.associated_of_dvd Hr h
  have heq:=normalize_eq_normalize_iff.mpr hAssoc.dvd_dvd
  rw [normalize_normalized_factor _ hq',normalize_normalized_factor _ hr'] at heq
  exact hne heq

/-- The projection cut for a factor roster contains the vertical
factor zeros and every pair intersection between distinct factors
with at least one positive Y degree. -/
theorem actual_bivariate_factor_selection_cut {p:RealBivariate}{M:ℕ}(hp:p≠0)(hD:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)∧
      (∀q∈bivariateFactors p,∀t y:ℝ,q.natDegree=0→bivariateEval q t y=0→t∈T)∧
      ∀q∈bivariateFactors p,∀r∈bivariateFactors p,q≠r→0<q.natDegree→
        ∀t y:ℝ,bivariateEval q t y=0→bivariateEval r t y=0→t∈T:=by
  classical
  let F:=bivariateFactors p
  let V:=F.filter (fun q=>q.natDegree=0)
  let W:= (F.product F).filter (fun qr=>qr.1≠qr.2∧0<qr.1.natDegree)
  let E:=fun q:RealBivariate=>(q.coeff 0).roots.toFinset
  let G:=fun qr:RealBivariate×RealBivariate=>(qr.1.resultant qr.2).roots.toFinset
  let T:=V.biUnion E∪W.biUnion G
  have hE:∀q∈V,(E q).card≤M:=by
    intro q hq
    have h:=Finset.mem_filter.mp hq
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((bivariateFactors_properties hp hD h.1).2.2 0))
  have hG:∀qr∈W,(G qr).card≤2*M^2:=by
    intro qr hqr
    have h:=Finset.mem_filter.mp hqr
    have h':=Finset.mem_product.mp h.1
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (bivariateResultant_degree (bivariateFactors_properties hp hD h'.1).2 (bivariateFactors_properties hp hD h'.2).2))
  have hVC:(V.biUnion E).card≤(2*M)*M:=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum hE).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (bivariateFactors_card hp hD))
  have hWC:(W.biUnion G).card≤(2*M)^2*(2*M^2):=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum hG).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply Nat.mul_le_mul_right
    apply (Finset.card_filter_le _ _).trans
    change (F ×ˢ F).card≤_
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul (bivariateFactors_card hp hD) (bivariateFactors_card hp hD)
  refine ⟨T,(Finset.card_union_le _ _).trans (Nat.add_le_add hVC hWC),?_,?_⟩
  · intro q hq t y h0 hR
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨q,Finset.mem_filter.mpr ⟨hq,h0⟩,?_⟩
    have hNe:q.coeff 0≠0:=by
      intro hz
      have H:=Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hz,C_0] at H
      exact (bivariateFactors_properties hp hD hq).1.ne_zero H
    change t∈(q.coeff 0).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hNe]
    rwa [Polynomial.eq_C_of_natDegree_eq_zero h0,bivariateEval,bivariateAt,Polynomial.map_C,Polynomial.eval_C] at hR
  · intro q hq r hr hne hdeg t y hqR hrR
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨(q,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,hr⟩,hne,hdeg⟩,?_⟩
    change t∈(q.resultant r).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (bivariateResultant_ne_zero (bivariateFactors_coprime hq hr hne hdeg))]
    exact bivariateResultant_root_all (Or.inl hdeg.ne') hqR hrR

end
end R604
