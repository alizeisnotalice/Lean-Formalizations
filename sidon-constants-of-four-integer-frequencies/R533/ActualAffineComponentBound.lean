module
public import R533.ActualAffineComponentBoundCore
public import R533.ActualBezoutIndependentClasses
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial
open scoped BigOperators
variable {K ι ν : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]

/-- Fully unconditional weighted affine component bound, valid even with
positive-dimensional components and arbitrary many equations. The factor
2^n arises only from choosing the transcendence-coordinate subset. -/
theorem affine_weighted_component_bound (f : ν → MvPolynomial ι K)
    (w d : ι → ℕ) (D : ℕ) (hf : ∀ i,weightedTotalDegree w (f i) ≤ D)
    (hw : ∀ i,0<w i) (hD : ∀ i,w i*d i=D) :
    (Ideal.span (Set.range f)).minimalPrimes.ncard ≤
      2^(Fintype.card ι) * ∏ j : ι,((∑ k : ι,w k*(d k-1))/w j+1) := by
  classical
  apply affine_weighted_component_core f w d D hf
  intro s _ g hg
  let J := Ideal.span (Set.range g)
  let A := affineIsolated J
  letI : Fintype A := (affineIsolated_finite J).fintype
  have H := Actual.bezout_isolated_maximal_bound
    (fun i : (sᶜ : Set ι) => w i) (fun i : (sᶜ : Set ι) => d i) D
    (fun i=>hw i) (fun i=>hD i) g hg
    (fun i : A => (i : Ideal _)) (fun i=>i.property.2) (fun i=>i.property.1)
    Subtype.val_injective
  change A.ncard ≤ _
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact H

end R533
