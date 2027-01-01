module
public import R604.ActualQuantitativeAnalyticDomain

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def scalarLogderCutBudget (D:ℕ):ℕ:=
  1+scalarAnalyticCutBudget D+algebraicLogCutBudget (D^2)

def scalarLogderConstant (D:ℕ):ℝ:=20*((D^2:ℝ)+1)^4

def ScalarLogderPrepared (g:ℝ→ℝ)(J:Set ℝ)(d:ℝ→ℝ)(D:ℕ):Prop:=
  (∀t∈J,AnalyticAt ℝ g t)∧
    ((∀t∈J,g t=0)∨
      ((∀t∈J,g t≠0)∧∀t∈J,|deriv g t/g t|≤scalarLogderConstant D/d t))

set_option maxHeartbeats 1500000 in
/-- For every actual semialgebraic scalar graph, the single finite
cut guarantees analyticity and the relative derivative bound on
every bounded surviving subinterval. This is unconditional on the
input function's prior smoothness. -/
theorem actual_scalar_analytic_logder {g:ℝ→ℝ}{S:Set ℝ}{D:ℕ}
    (hS:SemialgebraicComplexity D (scalarGraphOn g S)):
    ∃T:Finset ℝ,T.card≤scalarLogderCutBudget D∧0∈T∧
      (∀t∈S,t∉T→AnalyticAt ℝ g t)∧
      ∀a c:ℝ,a<c→Ioo a c⊆S→(∀t∈Ioo a c,t∉T)→
        ScalarLogderPrepared g (Ioo a c) (markerDistance a c) D:=by
  classical
  obtain ⟨Ta,hTa,HA⟩:=actual_quantitative_analytic_graph_domain hS
  obtain ⟨p,hp,hD,hEq⟩:=actual_semialgebraic_graph_polynomial hS (scalarGraph_lastCoordinate g S)
  let q:=mvToBivariate p
  have hq:q≠0:=by intro h;exact hp (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hDQ:bivariateDegreeLE q (D^2):=bivariateDegreeLE_mono (mvToBivariate_degree p) hD
  obtain ⟨Tb,hTb,HB⟩:=actual_algebraic_logder hq hDQ
  let T:=insert 0 (Ta∪Tb)
  have hT:T.card≤scalarLogderCutBudget D:=by
    unfold T scalarLogderCutBudget
    have h:=(Finset.card_insert_le (0:ℝ) (Ta∪Tb)).trans
      (Nat.add_le_add_right (Finset.card_union_le Ta Tb) 1)
    change Tb.card≤algebraicLogCutBudget (D^2) at hTb
    omega
  have hA:∀t∈S,t∉T→AnalyticAt ℝ g t:=by
    intro t ht hno
    exact HA t ht (fun hz=>hno (by simp [T,hz]))
  refine ⟨T,hT,by simp [T],hA,?_⟩
  intro a c hac hSub hNo
  refine ⟨fun t ht=>hA t (hSub ht) (hNo t ht),?_⟩
  have H:=HB a c hac (fun t ht hz=>hNo t ht (by simp [T,hz])) g (deriv g)
    (fun t ht=>(hA t (hSub ht) (hNo t ht)).differentiableAt.hasDerivAt) ?_
  · simpa [scalarLogderConstant] using H
  · intro t ht
    rw [show q=mvToBivariate p from rfl,mvToBivariate_eval]
    exact hEq _ ⟨t,hSub ht,rfl⟩

/-- A one-sided unbounded interval inherits the bound with exactly
the distance to its finite original endpoint, not an arbitrary
finite truncation. -/
theorem scalarLogder_right_ray {g:ℝ→ℝ}{D:ℕ}{a:ℝ}
    (h:∀c>a,ScalarLogderPrepared g (Ioo a c) (markerDistance a c) D):
    ScalarLogderPrepared g (Ioi a) (fun t=>t-a) D:=by
  constructor
  · intro t ht
    exact (h (t+1) (by linarith [show a<t from ht])).1 t ⟨ht,by linarith⟩
  · let t₀:=a+1
    have ht₀:a<t₀:=by dsimp [t₀];linarith
    by_cases h0:g t₀=0
    · left
      intro t ht
      let c:=max t t₀+1
      have htc:t<c:=by dsimp [c];linarith [le_max_left t t₀]
      have h0c:t₀<c:=by dsimp [c];linarith [le_max_right t t₀]
      rcases (h c (ht₀.trans h0c)).2 with hz|⟨hn,_⟩
      · exact hz t ⟨ht,htc⟩
      · exact (hn t₀ ⟨ht₀,h0c⟩ h0).elim
    · right
      have H:∀t∈Ioi a,g t≠0∧|deriv g t/g t|≤scalarLogderConstant D/(t-a):=by
        intro t ht
        let c:=max (2*t-a) t₀+1
        have ht':a<t:=ht
        have htc:t<c:=by dsimp [c];linarith [le_max_left (2*t-a) t₀]
        have h0c:t₀<c:=by dsimp [c];linarith [le_max_right (2*t-a) t₀]
        rcases (h c (ht₀.trans h0c)).2 with hz|⟨hn,hB⟩
        · exact (h0 (hz t₀ ⟨ht₀,h0c⟩)).elim
        · refine ⟨hn t ⟨ht,htc⟩,?_⟩
          have hd:markerDistance a c t=t-a:=min_eq_left (by dsimp [c];linarith [le_max_left (2*t-a) t₀])
          simpa [hd] using hB t ⟨ht,htc⟩
      exact ⟨fun t ht=>(H t ht).1,fun t ht=>(H t ht).2⟩

theorem scalarLogder_left_ray {g:ℝ→ℝ}{D:ℕ}{c:ℝ}
    (h:∀a<c,ScalarLogderPrepared g (Ioo a c) (markerDistance a c) D):
    ScalarLogderPrepared g (Iio c) (fun t=>c-t) D:=by
  constructor
  · intro t ht
    exact (h (t-1) (by linarith [show t<c from ht])).1 t ⟨by linarith,ht⟩
  · let t₀:=c-1
    have ht₀:t₀<c:=by dsimp [t₀];linarith
    by_cases h0:g t₀=0
    · left
      intro t ht
      let a:=min t t₀-1
      have hat:a<t:=by dsimp [a];linarith [min_le_left t t₀]
      have ha0:a<t₀:=by dsimp [a];linarith [min_le_right t t₀]
      rcases (h a (ha0.trans ht₀)).2 with hz|⟨hn,_⟩
      · exact hz t ⟨hat,ht⟩
      · exact (hn t₀ ⟨ha0,ht₀⟩ h0).elim
    · right
      have H:∀t∈Iio c,g t≠0∧|deriv g t/g t|≤scalarLogderConstant D/(c-t):=by
        intro t ht
        let a:=min (2*t-c) t₀-1
        have ht':t<c:=ht
        have hat:a<t:=by dsimp [a];linarith [min_le_left (2*t-c) t₀]
        have ha0:a<t₀:=by dsimp [a];linarith [min_le_right (2*t-c) t₀]
        rcases (h a (ha0.trans ht₀)).2 with hz|⟨hn,hB⟩
        · exact (h0 (hz t₀ ⟨ha0,ht₀⟩)).elim
        · refine ⟨hn t ⟨hat,ht⟩,?_⟩
          have hd:markerDistance a c t=c-t:=min_eq_right (by dsimp [a];linarith [min_le_left (2*t-c) t₀])
          simpa [hd] using hB t ⟨hat,ht⟩
      exact ⟨fun t ht=>(H t ht).1,fun t ht=>(H t ht).2⟩

/-- Original Lemma 5.1 scalar analytic refinement and quantitative
inequality with finite-endpoint convention on both unbounded rays.
The cut includes zero, so the whole line is handled by the two rays.
The polynomial bound is uniform for each real fiber. -/
theorem actual_lemma_5_1_scalar {g:ℝ→ℝ}{S:Set ℝ}{D:ℕ}
    (hS:SemialgebraicComplexity D (scalarGraphOn g S)):
    ∃T:Finset ℝ,T.card≤scalarLogderCutBudget D∧0∈T∧
      (∀a c:ℝ,a<c→Ioo a c⊆S→(∀t∈Ioo a c,t∉T)→
        ScalarLogderPrepared g (Ioo a c) (markerDistance a c) D)∧
      (∀a:ℝ,Ioi a⊆S→(∀t∈Ioi a,t∉T)→ScalarLogderPrepared g (Ioi a) (fun t=>t-a) D)∧
      ∀c:ℝ,Iio c⊆S→(∀t∈Iio c,t∉T)→ScalarLogderPrepared g (Iio c) (fun t=>c-t) D:=by
  obtain ⟨T,hT,h0,hA,H⟩:=actual_scalar_analytic_logder hS
  refine ⟨T,hT,h0,H,?_,?_⟩
  · intro a hs hno
    apply scalarLogder_right_ray
    intro c hac
    exact H a c hac (fun t ht=>hs ht.1) (fun t ht=>hno t ht.1)
  · intro c hs hno
    apply scalarLogder_left_ray
    intro a hac
    exact H a c hac (fun t ht=>hs ht.2) (fun t ht=>hno t ht.2)

end
end R604
