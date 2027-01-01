module

public import Gap.Geometry.ActualCommonM6
public import Gap.Moving.W16InitialEnergyBudget
public import Gap.Moving.WeakNormalDefect

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM6CurlCoeff (b M : ℝ) : ℝ := 2+144*M^2+b⁻¹^2*M^4

def commonM6TimeCoeff (ε M : ℝ) : ℝ := (146+2*commonAuxiliaryCorrectionCoeff ε)*M^2

def commonM6LinearCoeff (a b M₀ : ℝ) (D : ℝ≥0) (ε M : ℝ) : ℝ :=
  ((commonCutoffNearCoeff (96*b)+angularCutoffFarCoeff (96*b))+
    commonBandLength (a/4) (96*b)*M₀+
    commonPositivePrimitiveConstant (a/4) (96*b)*(8*Real.exp 2/ε)+
    commonCutoffErrorConstant (96*b) D/3+4*b*commonBandLength (a/4) (96*b))*M^2

def commonM6ComponentCoeff (a b M₀ : ℝ) (D : ℝ≥0) (D₃ D₀ ε bᵢ M : ℝ) : ℝ :=
  1+|commonM6TimeCoeff ε M|+|commonM6LinearCoeff a b M₀ D ε M|+
    145*M^2+|commonBandLength 1 64*145+1| * M^2+
    Real.sqrt D₃*Real.sqrt (commonM6CurlCoeff bᵢ M)+
    |D₀| * Real.sqrt (commonBandLength 1 64*commonM6CurlCoeff bᵢ M+M^2)

theorem commonM6ComponentCoeff_nonneg (a b M₀ : ℝ) (D : ℝ≥0) (D₃ D₀ ε bᵢ M : ℝ) :
    0 ≤ commonM6ComponentCoeff a b M₀ D D₃ D₀ ε bᵢ M := by
  unfold commonM6ComponentCoeff
  positivity

theorem common_m6_component_costs (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {T : ℝ} (hT : T ≤ 1) (y : ι → RoundDomain n) (K : ι → ℝ) (i : ι)
    (hY : weightedH2Value p (X.component i).q = weightedH2X p pair.1.continuous s (y i))
    (hK : ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    (hL : ⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
      ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ ≤ K i)
    (hY' : s*‖roundH2Gradient (y i)‖^2 ≤ K i) :
    let O := X.component i
    (∫ x,O.weight x ∂weighted ρ) ≤ O.M^2*K i ∧
    (∫ x,componentFisherBase O x ∂weighted ρ) ≤ 145*O.M^2*K i ∧
    (∫ x,chargeDefectDensity ρ (weightedH2Value p O.q) A x ∂round n) ≤ s*K i ∧
    commonComponentGlobalCurlBudget X T y i ≤ commonM6CurlCoeff O.b O.M*s*K i := by
  intro O
  obtain ⟨_,hMass,hFish,_⟩ := actual_obstacle_mass_budget hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg
    O.u O.q O.source_bound hK O.obstacle_eq hE
  have hUi : ∀ᵐ x ∂weighted ρ, weightedH2Value p O.u x ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hq
    exact hx.trans ((le_abs_self _).trans hq)
  have hW : Integrable O.weight (weighted ρ) := obstacleWeight_integrable p pair O.u O.b O.M hUi
  have hF := obstacleRelativeEnergy_integrable p pair O.u O.b O.M hUi
  have hMass' : (∫ x,O.weight x ∂weighted ρ) ≤ O.M^2*K i := hMass
  have hF' : (∫ x,obstacleRelativeEnergy O.b p A O.u x ∂weighted ρ) ≤ 144*O.M^2*K i := hFish
  have hG := actual_W16_initial_energy_budget hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg hT O.u O.q (y i)
    O.source_bound hY hK hE hL hY' O.obstacle_eq
  refine ⟨hMass',?_,?_,?_⟩
  · unfold componentFisherBase
    rw [integral_add hW hF]
    linarith only [hMass',hF']
  · have h := weighted_normal_defect_charge_budget hn p pair hs (y i) O.q hY hL
    apply le_trans _ h
    rw [normalDefect]
    apply le_of_eq
    exact integral_congr_ae (ae_of_all _ fun x => by unfold chargeDefectDensity; ring)
  · exact hG

end YauGap.Geometry
