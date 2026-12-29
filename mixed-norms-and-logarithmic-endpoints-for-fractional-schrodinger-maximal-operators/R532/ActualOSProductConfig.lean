module
public import R532.ActualSPAllScales
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section

def osProductDist (δ:ℝ)(p q:ℤ × ℤ):ℝ:=
  max |δ*(p.1:ℝ)-δ*(q.1:ℝ)| |δ*(p.2:ℝ)-δ*(q.2:ℝ)|

def osProductTubeNC (δ ε s:ℝ)(A:Finset (ℤ × ℤ)):Prop:=
  ∀r≥δ,∀p∈A,((A.filter (fun q=>osProductDist δ p q ≤ r)).card:ℝ) ≤ δ^(-ε)*r^s*A.card

/-- The actual horizontal product geometry at the end of the original
OS29 Appendix A.6. Integer labels are physical lower corners with
spacing δ; the residual is the necessary consequence of true tube
membership (original (A.37)). All bounds are relative count growth and
allow the small fixed exponent losses introduced by prior refinements.
The coordinate interval for horizontal rows allows [0,3] as in (A.32). -/
structure OSProductConfig (s τ ε:ℝ)(n:ℕ) where
  Y : Finset ℕ
  X : ℕ→Finset ℕ
  R : ℕ→ℕ→Finset (ℤ × ℤ)
  Y_box : Y⊆Finset.range (2^n)
  Y_pos : (spPowDelta n)^(-τ+ε) ≤ (Y.card:ℝ)
  Y_nc : spDiscreteNC (spPowDelta n) ε τ Y
  X_box : ∀y∈Y,X y⊆Finset.range (4*2^n)
  X_pos : ∀y∈Y,(spPowDelta n)^(-s+ε) ≤ ((X y).card:ℝ)
  X_upper : ∀y∈Y,((X y).card:ℝ) ≤ (spPowDelta n)^(-s-ε)
  X_nc : ∀y∈Y,spDiscreteNC (spPowDelta n) ε s (X y)
  R_pos : ∀y∈Y,∀x∈X y,(spPowDelta n)^(-s+ε) ≤ ((R y x).card:ℝ)
  R_upper : ∀y∈Y,∀x∈X y,((R y x).card:ℝ) ≤ (spPowDelta n)^(-s-ε)
  R_nc : ∀y∈Y,∀x∈X y,osProductTubeNC (spPowDelta n) ε s (R y x)
  R_box : ∀y∈Y,∀x∈X y,∀p∈R y x, |p.1| ≤ (2^n:ℤ) ∧ |p.2| ≤ (6*2^n:ℤ)
  R_residual : ∀y∈Y,∀x∈X y,∀p∈R y x,
    |spPowDelta n*(p.1:ℝ)*(spPowDelta n*(y:ℝ))+spPowDelta n*(p.2:ℝ)-spPowDelta n*(x:ℝ)| ≤ 2*spPowDelta n

def OSProductConfig.row {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n)(y:ℕ):Finset (ℤ × ℤ):=
  (D.X y).biUnion (D.R y)

def OSProductConfig.tubes {s τ ε:ℝ}{n:ℕ}(D:OSProductConfig s τ ε n):Finset (ℤ × ℤ):=
  D.Y.biUnion D.row

end
end R532
