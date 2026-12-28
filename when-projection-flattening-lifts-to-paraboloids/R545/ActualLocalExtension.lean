module
public import R545.ActualLocalPerturbation

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section

/-- Local-only perturbation statement, with the same constants and
the original measured tube. The extension is the actual scalar
Lipschitz extension furnished by McShane, not a new hypothesis. -/
theorem actual_local_perturbation_on {d:ℕ}(c:ℝ) (φ:ℝ → ℝ) (hmod:ancModulus φ):
    ∃ ell:NNReal,∃ρ C:ℝ,0<ell ∧ 0<ρ ∧ 0<C ∧
      ∀(μ:Measure (EVec d))[IsProbabilityMeasure μ],∀r₀:ℝ,
      supportedEuclideanANC μ c r₀ φ →
      ∀ (e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d→ℝ) (S:Set (EVec d)),LipschitzOnWith ell E S →
      ∀(z:EVec d) (r t:ℝ),0<r → r≤r₀ → 0<t → t<1 → ball z r⊆S →
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤
        ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)):=by
  obtain ⟨ell,ρ,C,hell,hρ,hC,hMain⟩:=actual_local_perturbation (d:=d) c φ hmod
  refine ⟨ell,ρ,C,hell,hρ,hC,?_⟩
  intro μ _ r₀ hANC e he b E S hE z r t hr hr₀ ht ht1 hS
  obtain ⟨E',hE',hEq⟩:=hE.extend_real
  have hSet:perturbTube (affinePerturbed e b E) z r (t*r)=
      perturbTube (affinePerturbed e b E') z r (t*r):=by
    ext y
    constructor <;> rintro ⟨hy,hy'⟩
    · refine ⟨hy,?_⟩
      change |affinePerturbed e b E' y|≤t*r
      have hh:affinePerturbed e b E y=affinePerturbed e b E' y:=by
        unfold affinePerturbed
        rw[hEq (hS hy)]
      rw[←hh];exact hy'
    · refine ⟨hy,?_⟩
      change |affinePerturbed e b E y|≤t*r
      have hh:affinePerturbed e b E y=affinePerturbed e b E' y:=by
        unfold affinePerturbed
        rw[hEq (hS hy)]
      rw[hh];exact hy'
  rw[hSet]
  exact hMain μ r₀ hANC e he b E' hE' z r t hr hr₀ ht ht1

end
end R545.Actual
