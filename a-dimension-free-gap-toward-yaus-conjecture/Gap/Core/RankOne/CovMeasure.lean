module
public import Gap.Core.RankOne.Measurable

/-! # Measurability of the covariant differential and physical energy -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {X : Type*} [MeasurableSpace X] {U : X → Amb n → Amb n} {L : X → ℝ}

def derivative (U : Amb n → Amb n) (x : Amb n) := Geometry.tensorCoordinates (covD U x)

theorem derivative_continuous {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (derivative Y) :=
  Geometry.tensorCoordinates.continuous_of_finiteDimensional.comp (contDiff_covD hY).continuous

theorem coordinates_measurable {ι : Type*} [Fintype ι]
    {G : X → EuclideanSpace ℝ ι} (hG : ∀ i, Measurable (fun x => G x i)) :
    Measurable G := by
  have h₁ : Measurable (fun x i => G x i) := Measurable.of_eval hG
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous.measurable.comp h₁

theorem direction_measurable (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) (a : Amb n) :
    Measurable (fun q : X × Amb n => fderiv ℝ (U q.1) q.2 (proj q.2 a)) := by
  have hm : Measurable (fun q : X × Amb n => proj q.2 a) :=
    (continuous_proj.clm_apply (continuous_const (y := a))).measurable.comp measurable_snd
  exact measurable_parameter_derivative hU measurable_fst measurable_snd hm fun q =>
    (hd q.1).differentiable (by simp) q.2

theorem component_measurable (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) (a b : Amb n) :
    Measurable (fun q : X × Amb n => ⟪b,covD (U q.1) q.2 a⟫_ℝ) := by
  have hp : Continuous (fun q : Amb n × Amb n => ⟪b,proj q.1 q.2⟫_ℝ) :=
    (continuous_const (y := b)).inner ((continuous_proj.comp continuous_fst).clm_apply continuous_snd)
  have he (Y : Amb n → Amb n) (x : Amb n) : covD Y x a = proj x (fderiv ℝ Y x (proj x a)) := rfl
  simp_rw [he]
  have hm := hp.measurable.comp (measurable_snd.prodMk (direction_measurable hU hd a))
  simpa only [Function.comp_def] using hm

theorem derivative_measurable (hU : Measurable (Function.uncurry U)) (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => derivative (U q.1) q.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  exact coordinates_measurable (G := fun q : X × Amb n => derivative (U q.1) q.2)
    (fun i => component_measurable hU hd (e i.1) (e i.2))

theorem hOne_measurable (hU : Measurable (Function.uncurry U)) (hd : ∀ r, ContDiff ℝ ∞ (U r))
    (hL : Measurable L) : Measurable (fun t => hOne (L t) (U t)) := by
  have hD := derivative_measurable hU hd
  have hd' : Measurable (fun q : X × Amb n => hsSq (covD (U q.1) q.2)) :=
    hD.norm.pow_const (2 : ℕ)
  have hu' : Measurable (fun q : X × Amb n => ‖U q.1 q.2‖^2) := hU.norm.pow_const (2 : ℕ)
  exact Real.continuous_sqrt.measurable.comp
    (hd'.stronglyMeasurable.integral_prod_right'.measurable.add
      (hL.inv.mul hu'.stronglyMeasurable.integral_prod_right'.measurable))

end YauGap.RankOne
