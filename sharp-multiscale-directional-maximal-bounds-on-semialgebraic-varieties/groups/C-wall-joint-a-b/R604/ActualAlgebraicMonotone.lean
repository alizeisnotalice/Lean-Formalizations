module
public import R604.ActualSASubstitution

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

/-- Quantitative monotonicity of arbitrary differentiable
algebraic branches, splitting into constant pieces or strictly
monotone pieces with nonvanishing derivative. -/
theorem actual_irreducible_monotone {p:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)(hP:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤4*M^2∧∀a c:ℝ,a<c→(∀t∈Ioo a c,t∉T)→
      ∀g g':ℝ→ℝ,(∀t∈Ioo a c,HasDerivAt g (g' t) t)→
      (∀t∈Ioo a c,bivariateEval p t (g t)=0)→
      (∀t∈Ioo a c,g t=g ((a+c)/2))∨
        ((∀t∈Ioo a c,g' t≠0)∧(StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c))):=by
  obtain ⟨T₀,hT₀,H₀⟩:=bivariate_projection_cut hP (bivariateDY_degree hP) (Or.inl hDeg.ne') (bivariate_derivative_coprime hp hDeg)
  rcases actual_irreducible_branch_cut hp hDeg hP (bivariateDX_degree hP) with hZero|⟨T₁,hT₁,H₁⟩
  · refine ⟨T₀,hT₀.trans (by omega),?_⟩
    intro a c hac hNo g g' hg hRoot
    have hDer:∀t∈Ioo a c,g' t=0:=by
      intro t ht
      have hY:bivariateEval (bivariateDY p) t (g t)≠0:=fun h=>hNo t ht (H₀ t (g t) (hRoot t ht) h)
      have H:=bivariate_implicit_derivative (hg t ht) (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact hRoot x hx)
      rw [hZero _ _ (hRoot t ht),zero_add] at H
      exact (mul_eq_zero.mp H).resolve_left hY
    left;intro t ht
    have hMid:(a+c)/2∈Ioo a c:=⟨by linarith,by linarith⟩
    have H:∀u∈uIcc ((a+c)/2) t,HasDerivAt g 0 u:=by
      intro u hu
      rw [uIcc] at hu
      have hu':u∈Ioo a c:=⟨(lt_min hMid.1 ht.1).trans_le hu.1,hu.2.trans_lt (max_lt hMid.2 ht.2)⟩
      simpa only [hDer u hu'] using hg u hu'
    have H':=intervalIntegral.integral_eq_sub_of_hasDerivAt H (intervalIntegrable_const (c:=(0:ℝ)))
    simp only [intervalIntegral.integral_const,smul_zero] at H'
    exact sub_eq_zero.mp H'.symm
  · refine ⟨T₀∪T₁,(Finset.card_union_le _ _).trans (by omega),?_⟩
    intro a c hac hNo g g' hg hRoot
    have hY:∀t∈Ioo a c,bivariateEval (bivariateDY p) t (g t)≠0:=fun t ht h=>hNo t ht (Finset.mem_union_left _ (H₀ t (g t) (hRoot t ht) h))
    have hX:∀t∈Ioo a c,bivariateEval (bivariateDX p) t (g t)≠0:=fun t ht h=>hNo t ht (Finset.mem_union_right _ (H₁ t (g t) (hRoot t ht) h))
    have hEq:∀t∈Ioo a c,g' t= -bivariateEval (bivariateDX p) t (g t)/bivariateEval (bivariateDY p) t (g t):=by
      intro t ht
      have H:=bivariate_implicit_derivative (hg t ht) (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact hRoot x hx)
      apply (eq_div_iff (hY t ht)).mpr
      linarith
    have hG:∀t∈Ioo a c,g' t≠0:=fun t ht=>by rw [hEq t ht];exact div_ne_zero (neg_ne_zero.mpr (hX t ht)) (hY t ht)
    have hC:ContinuousOn g (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
    have hC':ContinuousOn g' (Ioo a c):=by
      have H:ContinuousOn (fun t=> -bivariateEval (bivariateDX p) t (g t)/bivariateEval (bivariateDY p) t (g t)) (Ioo a c):=
        ((bivariateEval_continuous _).comp_continuousOn (continuous_id.continuousOn.prodMk hC)).neg.div
          ((bivariateEval_continuous _).comp_continuousOn (continuous_id.continuousOn.prodMk hC)) hY
      exact H.congr (fun t ht=>hEq t ht)
    -- A continuous nonzero derivative cannot change sign.
    let t₀:ℝ:=(a+c)/2
    have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
    have hSame:∀t∈Ioo a c,0<g' t↔0<g' t₀:=by
      intro t ht
      have H:∀u v:ℝ,u∈Ioo a c→v∈Ioo a c→u≤v→(0<g' u↔0<g' v):=by
        intro u v hu hv huv
        have hI:Icc u v⊆Ioo a c:=fun x hx=>⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩
        constructor
        · intro h;by_contra! h'
          obtain ⟨x,hx,hz⟩:=intermediate_value_Icc' huv (hC'.mono hI) (show (0:ℝ)∈Icc (g' v) (g' u) from ⟨h',h.le⟩)
          exact hG x (hI hx) hz
        · intro h;by_contra! h'
          obtain ⟨x,hx,hz⟩:=intermediate_value_Icc huv (hC'.mono hI) (show (0:ℝ)∈Icc (g' u) (g' v) from ⟨h',h.le⟩)
          exact hG x (hI hx) hz
      rcases le_total t t₀ with h|h
      · exact H t t₀ ht ht₀ h
      · exact (H t₀ t ht₀ ht h).symm
    refine Or.inr ⟨hG,?_⟩
    have hDiff:DifferentiableOn ℝ g (interior (Ioo a c)):=fun t ht=>(hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    by_cases h:0<g' t₀
    · left
      apply strictMonoOn_of_deriv_pos (convex_Ioo a c) hC
      intro t ht
      rw [(hg t (interior_subset ht)).deriv]
      exact (hSame t (interior_subset ht)).mpr h
    · right
      apply strictAntiOn_of_deriv_neg (convex_Ioo a c) hC
      intro t ht
      rw [(hg t (interior_subset ht)).deriv]
      exact lt_of_le_of_ne (le_of_not_gt (fun H=>h ((hSame t (interior_subset ht)).mp H))) (hG t (interior_subset ht))

theorem actual_algebraic_monotone {p:RealBivariate}{M:ℕ}
    (hp:p≠0)(hP:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(4*M^2)∧
      ∀a c:ℝ,a<c→(∀t∈Ioo a c,t∉T)→
        ∀g g':ℝ→ℝ,(∀t∈Ioo a c,HasDerivAt g (g' t) t)→
        (∀t∈Ioo a c,bivariateEval p t (g t)=0)→
        (∀t∈Ioo a c,g t=g ((a+c)/2))∨
        ((∀t∈Ioo a c,g' t≠0)∧(StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c))):=by
  classical
  obtain ⟨T₀,hT₀,H₀⟩:=actual_bivariate_branch_fixed hp hP
  let F:=(bivariateFactors p).filter (fun q=>0<q.natDegree)
  have h:∀q∈F,∃T:Finset ℝ,T.card≤4*M^2∧∀a c:ℝ,a<c→(∀t∈Ioo a c,t∉T)→
        ∀g g':ℝ→ℝ,(∀t∈Ioo a c,HasDerivAt g (g' t) t)→
        (∀t∈Ioo a c,bivariateEval q t (g t)=0)→
        (∀t∈Ioo a c,g t=g ((a+c)/2))∨
        ((∀t∈Ioo a c,g' t≠0)∧(StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c))):=by
    intro q hq
    have H:=Finset.mem_filter.mp hq
    have hQ:=bivariateFactors_properties hp hP H.1
    exact actual_irreducible_monotone hQ.1 H.2 hQ.2
  choose U hU HU using h
  let T₁:=F.biUnion (fun q=>if h:q∈F then U q h else ∅)
  have hT₁:T₁.card≤(2*M)*(4*M^2):=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun q hq=>by rw [dif_pos hq];exact hU q hq)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (bivariateFactors_card hp hP))
  refine ⟨T₀∪T₁,(Finset.card_union_le _ _).trans (Nat.add_le_add hT₀ hT₁),?_⟩
  intro a c hac hNo g g' hg hRoot
  obtain ⟨q,hq,hDeg,hRootQ⟩:=H₀ (Ioo a c) isPreconnected_Ioo (nonempty_Ioo.mpr hac)
      (fun t ht h=>hNo t ht (Finset.mem_union_left _ h)) g
      (fun t ht=>(hg t ht).continuousAt.continuousWithinAt) hRoot
  have hqF:q∈F:=Finset.mem_filter.mpr ⟨hq,hDeg⟩
  have hNoU:∀t∈Ioo a c,t∉U q hqF:=by
    intro t ht h
    apply hNo t ht
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨q,hqF,by rw [dif_pos hqF];exact h⟩
  exact HU q hqF a c hac hNoU g g' hg hRootQ

end
end R604
