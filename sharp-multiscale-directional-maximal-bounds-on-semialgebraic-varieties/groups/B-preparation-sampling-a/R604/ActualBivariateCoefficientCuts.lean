module
public import R604.ActualBivariateLogPreparation
public import R604.ActualRootLogDerivative

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def bivariateCoeffCut (p:RealBivariate)(M:ℕ):Finset ℝ:=
  (Finset.range (M+1)).biUnion (fun i=>((p.coeff i).map Complex.ofRealHom).roots.toFinset.image Complex.re)

theorem bivariateCoeffCut_card {p:RealBivariate}{M:ℕ}(hP:bivariateDegreeLE p M):
    (bivariateCoeffCut p M).card≤(M+1)*M:=by
  unfold bivariateCoeffCut
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum fun i _=>Finset.card_image_le.trans
     ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (hP.2 i))))).trans
  simp

theorem bivariateCoeffCut_dist {p:RealBivariate}{M:ℕ}{a c t:ℝ}(ht:t∈Ioo a c)
    (hNo:∀x∈Ioo a c,x∉bivariateCoeffCut p M):
    ∀i:Fin (M+1),∀z∈((p.coeff i.val).map Complex.ofRealHom).roots,
       markerDistance a c t≤|t-z.re|:=by
  intro i z hz
  have hm:z.re∈bivariateCoeffCut p M:=Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,
    Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hz)⟩
  have hzOut:z.re∉Ioo a c:=fun h=>hNo z.re h hm
  by_cases h:z.re≤a
  · rw [abs_of_nonneg (by linarith [ht.1])]
    exact (min_le_left _ _).trans (by linarith)
  · have h':c≤z.re:=by by_contra! h';exact hzOut ⟨lt_of_not_ge h,h'⟩
    rw [abs_of_nonpos (by linarith [ht.2])]
    exact (min_le_right _ _).trans (by linarith)

theorem bivariateEval_coeff_sum {p:RealBivariate}{M:ℕ}(hP:bivariateDegreeLE p M)(t y:ℝ):
    bivariateEval p t y=∑i:Fin (M+1),(p.coeff i.val).eval t*y^i.val:=by
  unfold bivariateEval bivariateAt
  rw [Polynomial.eval_eq_sum_range' (show (p.map (Polynomial.evalRingHom t)).natDegree<M+1 from
    lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hP.1) (Nat.lt_succ_self _))]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_map]
  rfl

theorem bivariateCoeff_nonzero {p:RealBivariate}{M:ℕ}(hp:p≠0)(hP:bivariateDegreeLE p M):
    ∃i:Fin (M+1),p.coeff i.val≠0:=
  ⟨⟨p.natDegree,Nat.lt_succ_of_le hP.1⟩,by simpa using Polynomial.leadingCoeff_ne_zero.mpr hp⟩

/-- Actual logarithmic relative derivative estimate with all
one-variable algebraic cuts produced explicitly, not postulated.
The remaining general SA task is to supply the algebraic root
description and differentiable branch in each parameter chart. -/
theorem actual_irreducible_bivariate_logder {p:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)(hP:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤8*(3*M+1)^2+(M+1)*M∧
      ∀a c:ℝ,a<c→(∀u∈Ioo a c,u∉T)→∀g g':ℝ→ℝ,
      (∀u∈Ioo a c,HasDerivAt g (g' u) u)→(∀u∈Ioo a c,g u≠0)→
      (∀u∈Ioo a c,bivariateEval p u (g u)=0)→
      ∀t∈Ioo a c,|g' t/g t|≤20*((M:ℝ)+1)^4/markerDistance a c t:=by
  obtain ⟨T₀,hT₀,H₀⟩:=actual_irreducible_log_preparation hp hDeg hP
  let T₁:=bivariateCoeffCut p M
  refine ⟨T₀∪T₁,(Finset.card_union_le _ _).trans (Nat.add_le_add hT₀ (bivariateCoeffCut_card hP)),?_⟩
  intro a c hac hNo g g' hg hg0 hRoot t ht
  let d:=markerDistance a c t
  have hd:0<d:=markerDistance_pos ht
  have hNo₀:∀u∈Ioo a c,u∉T₀:=fun u hu h=>hNo u hu (Finset.mem_union_left _ h)
  have hNo₁:∀u∈Ioo a c,u∉T₁:=fun u hu h=>hNo u hu (Finset.mem_union_right _ h)
  have hMon:=H₀ a c hac hNo₀ g g' hg hg0 hRoot
  have hCoef:=bivariateCoeffCut_dist ht hNo₁
  let r:=d/(10*((M:ℝ)+1))
  have hr:r<d:=by
    unfold r
    exact div_lt_self hd (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hSub:Icc (t-r) (t+r)⊆Ioo a c:=by
    intro u hu
    have h₁:d≤t-a:=min_le_left _ _
    have h₂:d≤c-t:=min_le_right _ _
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h:=actual_root_log_derivative (fun i:Fin (M+1)=>p.coeff i.val)
    (fun i=>hP.2 i.val) hd hCoef (bivariateCoeff_nonzero hp.ne_zero hP) g g'
    (fun u hu=>hg u (hSub hu)) (fun u hu=>hg0 u (hSub hu))
    (fun u hu=>by rw [←bivariateEval_coeff_sum hP];exact hRoot u (hSub hu))
    (hMon.imp (fun h=>h.mono hSub) (fun h=>h.mono hSub))
  convert h using 1
  push_cast
  ring

end
end R604
