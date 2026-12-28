module
public import R545.ActualFiniteMapDirectional

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

theorem actual_vector_jet_explicit_tube {d n:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀(z:EVec d) (r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (F:EVec d → EVec n) (e:ℕ → EVec d) (he:∀j,‖e j‖=1)
    (K U:Set (EVec d)) (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    (l:ℕ) (hF:ContDiffOn ℝ (l+1:ℕ) F U){m:ℝ}(hm:0 < m)
    {a B r:ℝ}(ha:0 < a)(hB:0 ≤ B)(hr:0 < r)
    (hBall:∀x∈K,ball x a⊆U)
    (hDer:∀j < l+1,∀x∈U,HasFDerivAt (vectorJet F e j) (vectorJetDerivative F e j x) x)
    (hUni:∀ε>0,∃r'>0,∀x∈K,∀y∈ball x r',‖vectorJetDerivative F e l y-vectorJetDerivative F e l x‖≤ε)
    (hTop:∀x∈K,∀y∈ball x r,‖vectorJetDerivative F e l y-vectorJetDerivative F e l x‖≤(ell:ℝ)*m)
    (hLow:∀j < l,∀x∈K,∀y∈ball x a,‖vectorJetDerivative F e j y-vectorJetDerivative F e j x‖ ≤ B*dist y x):
    ∀(θ:EVec n),‖θ‖=1 → ∀(S:Set (EVec d)),S⊆K → (∀x∈S,m ≤ |⟪θ,vectorJet F e (l+1) x⟫|) → ∀b v:ℝ,0 < v → v < 1 → μ (S∩{x| |⟪θ,F x⟫-b| ≤ v}) ≤ ENNReal.ofReal (finiteOrderCoeff d (ell:ℝ) ρ C r₀ a m r B l*v^(finiteOrderExponent ρ l)):=by
  intro θ hθ S hS hTopValue b v hv hv1
  let f (j:ℕ) (x:EVec d):ℝ:=⟪θ,vectorJet F e j x⟫
  let L (j:ℕ) (x:EVec d):EVec d→L[ℝ] ℝ:=(innerSL ℝ θ).comp (vectorJetDerivative F e j x)
  have hVar (j:ℕ) (x y:EVec d):‖L j y-L j x‖ ≤ ‖vectorJetDerivative F e j y-vectorJetDerivative F e j x‖:=
    actual_inner_derivative_bound θ hθ _ _
  have hChain:ActualDerivativeChain S a (l+1) f L e m:=by
    refine ⟨ha,fun j _=>he j,?_,?_,hTopValue,?_,?_⟩
    · intro j hj x hx y hy
      exact (innerSL ℝ θ).hasFDerivAt.comp y (hDer j hj y (hBall x (hS hx) hy))
    · intro j hj x hx;rfl
    · intro ε hε
      obtain ⟨δ,hδ,h⟩:=hUni ε hε
      exact ⟨δ,hδ,fun x hx y hy=>(hVar _ x y).trans (by simpa using h x (hS hx) y hy)⟩
    · exact ⟨B,hB,fun j hj x hx y hy=>(hVar _ x y).trans (hLow j (by omega) x (hS hx) y hy)⟩
  have hh:=actual_finite_order_tube_explicit μ hell hρ hC hr₀ hpert S (hK.totallyBounded.subset hS) hm l f L e hChain
    hr hB (fun x hx y hy=>(hVar _ x y).trans (hTop x (hS hx) y hy))
    (fun j hj x hx y hy=>(hVar _ x y).trans (hLow j hj x (hS hx) y hy)) b v hv hv1
  exact hh

end
end R545.Actual
