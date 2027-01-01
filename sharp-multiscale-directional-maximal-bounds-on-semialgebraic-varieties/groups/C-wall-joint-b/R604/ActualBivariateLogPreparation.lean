module
public import R604.ActualBivariateLogNumerator

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem bivariate_derivative_coprime {p:RealBivariate}(hp:Irreducible p)(hD:0<p.natDegree):
    IsCoprime (p.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      ((bivariateDY p).map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))):=by
  let φ:=algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hPrim:=bivariate_irreducible_primitive hp hD
  have hIrred:Irreducible (p.map φ):=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial ℝ)) hPrim).mp hp
  apply hIrred.coprime_iff_not_dvd.mpr
  intro h
  have H:=Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hPrim h
  have hNe:p.derivative≠0:=Polynomial.derivative_ne_zero.mpr hD.ne'
  have hdeg:=Polynomial.natDegree_le_of_dvd H hNe
  have hLt:=Polynomial.natDegree_derivative_lt hD.ne'
  exact hLt.not_ge hdeg

def CommonWeakSign (f:ℝ→ℝ)(S:Set ℝ):Prop:=
  (∀x∈S,0≤f x)∨(∀x∈S,f x≤0)

theorem commonWeakSign_mul {f g:ℝ→ℝ}{S:Set ℝ}
    (hf:CommonWeakSign f S)(hg:CommonWeakSign g S):CommonWeakSign (fun x=>f x*g x) S:=by
  rcases hf with hf|hf <;> rcases hg with hg|hg
  · exact Or.inl fun x hx=>mul_nonneg (hf x hx) (hg x hx)
  · exact Or.inr fun x hx=>mul_nonpos_of_nonneg_of_nonpos (hf x hx) (hg x hx)
  · exact Or.inr fun x hx=>mul_nonpos_of_nonpos_of_nonneg (hf x hx) (hg x hx)
  · exact Or.inl fun x hx=>mul_nonneg_of_nonpos_of_nonpos (hf x hx) (hg x hx)

theorem commonWeakSign_div {f g:ℝ→ℝ}{S:Set ℝ}
    (hf:CommonWeakSign f S)(hg:CommonWeakSign g S):CommonWeakSign (fun x=>f x/g x) S:=by
  rcases hf with hf|hf <;> rcases hg with hg|hg
  · exact Or.inl fun x hx=>div_nonneg (hf x hx) (hg x hx)
  · exact Or.inr fun x hx=>div_nonpos_of_nonneg_of_nonpos (hf x hx) (hg x hx)
  · exact Or.inr fun x hx=>div_nonpos_of_nonpos_of_nonneg (hf x hx) (hg x hx)
  · exact Or.inl fun x hx=>by change 0≤f x/g x;rw [div_eq_mul_inv];exact mul_nonneg_of_nonpos_of_nonpos (hf x hx) (inv_nonpos.mpr (hg x hx))

theorem commonWeakSign_neg {f:ℝ→ℝ}{S:Set ℝ}(h:CommonWeakSign f S):CommonWeakSign (fun x=> -f x) S:=by
  rcases h with h|h
  · exact Or.inr fun x hx=>neg_nonpos.mpr (h x hx)
  · exact Or.inl fun x hx=>neg_nonneg.mpr (h x hx)

theorem bivariate_branch_weakSign {p q:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)(hP:bivariateDegreeLE p M)(hQ:bivariateDegreeLE q M):
    ∃T:Finset ℝ,T.card≤2*M^2∧∀a c:ℝ,a<c→(∀t∈Ioo a c,t∉T)→
      ∀g:ℝ→ℝ,ContinuousOn g (Ioo a c)→(∀t∈Ioo a c,bivariateEval p t (g t)=0)→
      CommonWeakSign (fun t=>bivariateEval q t (g t)) (Ioo a c):=by
  obtain ⟨T,hT,H⟩:=actual_irreducible_branch_sign hp hDeg hP hQ
  refine ⟨T,hT,?_⟩
  intro a c hac hNo g hg hRoot
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  have hSame:∀t∈Ioo a c,0<bivariateEval q t (g t)↔0<bivariateEval q t₀ (g t₀):=by
    intro t ht
    by_cases h:t≤t₀
    · have hI:Icc t t₀⊆Ioo a c:=fun x hx=>⟨ht.1.trans_le hx.1,hx.2.trans_lt ht₀.2⟩
      exact (H t t₀ h (fun x hx=>hNo x (hI hx)) g (hg.mono hI) (fun t ht=>hRoot t (hI ht))).2
    · have hI:Icc t₀ t⊆Ioo a c:=fun x hx=>⟨ht₀.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
      exact (H t₀ t (le_of_not_ge h) (fun x hx=>hNo x (hI hx)) g (hg.mono hI) (fun t ht=>hRoot t (hI ht))).2.symm
  by_cases h:0<bivariateEval q t₀ (g t₀)
  · exact Or.inl fun t ht=>((hSame t ht).mpr h).le
  · exact Or.inr fun t ht=>le_of_not_gt (fun h'=>h ((hSame t ht).mp h'))

/-- Quantitative monotonicity preparation for the logarithmic
derivative on a genuine irreducible algebraic branch. The cut is
the union of four explicit resultant rosters and works for all
subintervals avoiding it. -/
theorem actual_irreducible_log_preparation {p:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)(hP:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤8*(3*M+1)^2∧∀a c:ℝ,a<c→(∀t∈Ioo a c,t∉T)→
    ∀g g':ℝ→ℝ,(∀t∈Ioo a c,HasDerivAt g (g' t) t)→(∀t∈Ioo a c,g t≠0)→
      (∀t∈Ioo a c,bivariateEval p t (g t)=0)→
      (MonotoneOn (fun t=>|g' t/g t|) (Ioo a c)∨AntitoneOn (fun t=>|g' t/g t|) (Ioo a c)):=by
  let M':=3*M+1
  have hP':bivariateDegreeLE p M':=bivariateDegreeLE_mono hP (by dsimp [M'];omega)
  have hX:bivariateDegreeLE (bivariateDX p) M':=bivariateDegreeLE_mono (bivariateDX_degree hP) (by dsimp [M'];omega)
  have hY:bivariateDegreeLE (bivariateDY p) M':=bivariateDegreeLE_mono (bivariateDY_degree hP) (by dsimp [M'];omega)
  have hB:bivariateDegreeLE (bivariateLogDen p) M':=bivariateDegreeLE_mono (bivariateLogDen_degree hP) (by dsimp [M'];omega)
  have hN:=bivariateLogNumer_degree hP
  obtain ⟨T₀,hT₀,H₀⟩:=bivariate_projection_cut hP' hY (Or.inl hDeg.ne') (bivariate_derivative_coprime hp hDeg)
  obtain ⟨T₁,hT₁,H₁⟩:=bivariate_branch_weakSign hp hDeg hP' hX
  obtain ⟨T₃,hT₃,H₃⟩:=bivariate_branch_weakSign hp hDeg hP' hB
  obtain ⟨T₄,hT₄,H₄⟩:=bivariate_branch_weakSign hp hDeg hP' hN
  -- Separate Y nonvanishing from its sign by using continuity of the
  -- original graph; the Y-sign cut already includes its zeros.
  refine ⟨T₀∪T₁∪T₃∪T₄,?_,?_⟩
  · have H:((T₀∪T₁∪T₃∪T₄):Finset ℝ).card≤T₀.card+T₁.card+T₃.card+T₄.card:=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    exact H.trans (by dsimp [M'] at *;omega)
  intro a c hac hNo g g' hg hg0 hRoot
  have hCont:ContinuousOn g (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  have hNo₀:∀t∈Ioo a c,t∉T₀:=fun t ht h=>hNo t ht (by simp [h])
  have hNo₁:∀t∈Ioo a c,t∉T₁:=fun t ht h=>hNo t ht (by simp [h])
  have hNo₃:∀t∈Ioo a c,t∉T₃:=fun t ht h=>hNo t ht (by simp [h])
  have hNo₄:∀t∈Ioo a c,t∉T₄:=fun t ht h=>hNo t ht (by simp [h])
  let A:=fun t=>bivariateEval (bivariateDX p) t (g t)
  let B:=fun t=>bivariateEval (bivariateLogDen p) t (g t)
  let N:=fun t=>bivariateEval (bivariateLogNumer p) t (g t)
  let Y:=fun t=>bivariateEval (bivariateDY p) t (g t)
  have hY0:∀t∈Ioo a c,Y t≠0:=fun t ht h=>hNo₀ t ht (H₀ t (g t) (hRoot t ht) h)
  have hS₁:CommonWeakSign A (Ioo a c):=H₁ a c hac hNo₁ g hCont hRoot
  have hS₃:CommonWeakSign B (Ioo a c):=H₃ a c hac hNo₃ g hCont hRoot
  have hS₄:CommonWeakSign N (Ioo a c):=H₄ a c hac hNo₄ g hCont hRoot
  -- Y never vanishes, so its sign is constant by the intermediate value theorem.
  have hYC:ContinuousOn Y (Ioo a c):=(bivariateEval_continuous _).comp_continuousOn (continuous_id.continuousOn.prodMk hCont)
  have hSY:CommonWeakSign Y (Ioo a c):=by
    let t₀:ℝ:=(a+c)/2
    have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
    by_cases h:0≤Y t₀
    · left;intro t ht
      by_contra! h'
      by_cases hOrder:t₀≤t
      · have hI:Icc t₀ t⊆Ioo a c:=fun x hx=>⟨ht₀.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
        obtain ⟨u,hu,hz⟩:=intermediate_value_Icc' hOrder (hYC.mono hI) (show (0:ℝ)∈Icc (Y t) (Y t₀) from ⟨h'.le,h⟩)
        exact hY0 u (hI hu) hz
      · have hI:Icc t t₀⊆Ioo a c:=fun x hx=>⟨ht.1.trans_le hx.1,hx.2.trans_lt ht₀.2⟩
        obtain ⟨u,hu,hz⟩:=intermediate_value_Icc (le_of_not_ge hOrder) (hYC.mono hI) (show (0:ℝ)∈Icc (Y t) (Y t₀) from ⟨h'.le,h⟩)
        exact hY0 u (hI hu) hz
    · right;intro t ht
      by_contra! h'
      by_cases hOrder:t₀≤t
      · have hI:Icc t₀ t⊆Ioo a c:=fun x hx=>⟨ht₀.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
        obtain ⟨u,hu,hz⟩:=intermediate_value_Icc hOrder (hYC.mono hI) (show (0:ℝ)∈Icc (Y t₀) (Y t) from ⟨le_of_not_ge h,h'.le⟩)
        exact hY0 u (hI hu) hz
      · have hI:Icc t t₀⊆Ioo a c:=fun x hx=>⟨ht.1.trans_le hx.1,hx.2.trans_lt ht₀.2⟩
        obtain ⟨u,hu,hz⟩:=intermediate_value_Icc' (le_of_not_ge hOrder) (hYC.mono hI) (show (0:ℝ)∈Icc (Y t₀) (Y t) from ⟨le_of_not_ge h,h'.le⟩)
        exact hY0 u (hI hu) hz
  let F:=fun t=> -A t/B t
  have hEq:∀t∈Ioo a c,g' t/g t=F t:=by
    intro t ht
    exact bivariate_implicit_log_derivative (hg t ht)
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact hRoot x hx) (hY0 t ht) (hg0 t ht)
  have hDer:∀t∈Ioo a c,HasDerivAt F (N t/(Y t*(B t)^2)) t:=by
    intro t ht
    exact bivariate_log_ratio_deriv (hg t ht)
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact hRoot x hx) (hY0 t ht) (hg0 t ht)
  have hFSign:CommonWeakSign F (Ioo a c):=commonWeakSign_div (commonWeakSign_neg hS₁) hS₃
  have hDSign:CommonWeakSign (fun t=>N t/(Y t*(B t)^2)) (Ioo a c):=
    commonWeakSign_div hS₄ (commonWeakSign_mul hSY (Or.inl fun _ _=>sq_nonneg _))
  have hFC:ContinuousOn F (Ioo a c):=fun t ht=>(hDer t ht).continuousAt.continuousWithinAt
  have hFD:DifferentiableOn ℝ F (interior (Ioo a c)):=fun t ht=>(hDer t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hMon:MonotoneOn F (Ioo a c)∨AntitoneOn F (Ioo a c):=by
    rcases hDSign with h|h
    · left;exact monotoneOn_of_deriv_nonneg (convex_Ioo a c) hFC hFD (fun t ht=>by rw [(hDer t (interior_subset ht)).deriv];exact h t (interior_subset ht))
    · right;exact antitoneOn_of_deriv_nonpos (convex_Ioo a c) hFC hFD (fun t ht=>by rw [(hDer t (interior_subset ht)).deriv];exact h t (interior_subset ht))
  rcases hFSign with hS|hS <;> rcases hMon with hM|hM
  · left;intro t ht u hu htu;change |g' t/g t|≤|g' u/g u|;rw [hEq t ht,hEq u hu,abs_of_nonneg (hS t ht),abs_of_nonneg (hS u hu)];exact hM ht hu htu
  · right;intro t ht u hu htu;change |g' u/g u|≤|g' t/g t|;rw [hEq t ht,hEq u hu,abs_of_nonneg (hS t ht),abs_of_nonneg (hS u hu)];exact hM ht hu htu
  · right;intro t ht u hu htu;change |g' u/g u|≤|g' t/g t|;rw [hEq t ht,hEq u hu,abs_of_nonpos (hS t ht),abs_of_nonpos (hS u hu)];exact neg_le_neg (hM ht hu htu)
  · left;intro t ht u hu htu;change |g' t/g t|≤|g' u/g u|;rw [hEq t ht,hEq u hu,abs_of_nonpos (hS t ht),abs_of_nonpos (hS u hu)];exact neg_le_neg (hM ht hu htu)

end
end R604
