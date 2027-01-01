module
public import Gap.Geometry.CommonM6Summability

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Set Moving Endpoint Selection Recovery Comparison Heat Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_m13_mass_fisher (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) {K : ℝ} (hK : commonTimeErrorMass Q≤K) :
    let M := ∫x,Q.weight x∂weighted ρ
    let F := ∫x,commonFisherBase Q x∂weighted ρ
    let R := ∫x,commonRelativeStrain Q x∂weighted ρ
    0≤M ∧ 0≤F ∧ 0≤R ∧ M≤K ∧ F≤K ∧ R≤K ∧ (Q.law univ).toReal=M := by
  intro M F R
  have hM : 0≤M := integral_nonneg (Q.weight_bounded hs.le).1
  have hR : 0≤R := integral_nonneg_of_ae (common_relative_strain Q hs).2.1
  have hEq : F=M+R := integral_add (commonWeight_integrable Q hs.le) (common_relative_strain Q hs).1
  have hF : 0≤F := hEq.symm ▸ add_nonneg hM hR
  have hRem : 0≤(1+Q.U^4)*commonCorrectionMass Q := mul_nonneg (by positivity) (commonCorrectionMass_nonneg Q)
  change M+F+(1+Q.U^4)*commonCorrectionMass Q≤K at hK
  refine ⟨hM,hF,hR,by linarith only [hK,hF,hRem],by linarith only [hK,hM,hRem],
    by linarith only [hEq,hK,hM,hRem],?_⟩
  rw [common_law_univ_eq_mass Q hs,ENNReal.toReal_ofReal hM]

end YauGap.Geometry
