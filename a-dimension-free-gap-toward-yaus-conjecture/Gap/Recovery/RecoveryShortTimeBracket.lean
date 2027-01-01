module

public import Gap.Recovery.ActualClippedBracketLimit
public import Gap.Recovery.ShortTimeChargeRecovery

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

theorem observationLaw_ae_time (h u : ℝ) :
    ∀ᵐ p ∂L.observationLaw h u, 0 < p.2.1 ∧ p.2.2.1 ∈ Ioc h (2*h) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply recoveryBracketAreaLaw_ae L.indices L.weight L.T h (round n)
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_Ioc.preimage measurable_snd.snd.fst))
  intro i hi
  filter_upwards [logTime_ae_pos L.T] with t ht
  have hα : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  exact hα.mono fun r hr => ae_of_all _ fun _ => ⟨ht,hr⟩

/-- Heat in the observed spatial coordinate, with the row, physical
time and observation fraction kept fixed. -/
def observeHeat (F : Sample n ι → Amb n ⊗[ℝ] Amb n) (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  fixedSpaceHeat n (p.2.2.1*p.2.1) (fun x => F (p.1,p.2.1,p.2.2.1,x)) p.2.2.2

/-- The exact propagated and remainder fields in the proof of (M:35). -/
def shortLocalField (hn : 0 < n) (g : ι → ℝ → Amb n → ℝ) (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  L.scaledGradient p-L.potentialBivector hn g (fun t r => r*t) p

def initialLocalField (hn : 0 < n) (g : ι → ℝ → Amb n → ℝ) (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  L.scaledGradient p-L.potentialBivector hn g (fun t _ => t) p

def localAnnulusField (hn : 0 < n) (g : ι → ℝ → Amb n → ℝ) (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  L.potentialBivector hn g (fun t r => t+r*t) p-L.potentialBivector hn g (fun t _ => t) p

theorem shortLocalField_decomposition (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h : ℝ} (hh : 0 < h) :
    let z := L.potentialBivector hn g (fun t _ => t)
    let y := L.initialLocalField hn g
    let Y := L.clippedField hn g β h
    ∀ᵐ p ∂L.observationLaw h 1, L.shortLocalField hn g p =
      y p-Y p+(Y p-observeHeat Y p)+observeHeat (fun w => Y w+z w) p-L.localAnnulusField hn g p := by
  dsimp only
  filter_upwards [L.observationLaw_ae_time h 1,L.observationLaw_ae_sphere h 1] with p htp hx
  rcases p with ⟨i,t,r,x⟩
  let P := (i,t,r,x)
  let q := r*t
  let F := fun y => L.ρ y*g i t y
  let J := recoveryHeatPrimitive hn F
  let z := L.potentialBivector hn g (fun t _ => t)
  let y := L.initialLocalField hn g
  let Y := L.clippedField hn g β h
  have hF : ContDiff ℝ ∞ F := hρ.mul (hg i t)
  have hJ (w : ℝ) : ContDiff ℝ ∞ (J w) := recoveryHeatPrimitive_smooth hn hF w
  have hJRep (w : ℝ) (hw : 0 < w) (x : Amb n) (hxs : ‖x‖ = Real.sqrt n) :
      J w x = Endpoint.roundHeatPrimitive n w F x := recoveryHeatPrimitive_value hn hF.continuous hw hxs
  have hJDiff (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (x : Amb n) (hxs : ‖x‖ = Real.sqrt n) :
      gradS (J b) x-gradS (J a) x =
        gradS (fun y => ∫ w in a..b, heatApply (kernel n) w F y) x :=
    recoveryHeatPrimitive_gradient_difference hn hF ha hab hxs
  change 0 < t ∧ r ∈ Ioc h (2*h) at htp
  have hq : 0 < q := mul_pos (hh.trans htp.2.1) htp.1
  have hx' : ‖x‖ = Real.sqrt n := hx
  have hId := actual_short_time_bivector_identity hn (f := L.f i) hF J hJ hJRep hJDiff
    (s := L.s) htp.1 hq hx'
  dsimp only at hId
  rw [← hJDiff t (t+q) htp.1 (le_add_of_nonneg_right hq.le) x hx'] at hId
  have hAnn (x : Amb n) : (Real.sqrt t/L.s) • sphereBivector n x (gradS (J (t+q)) x-gradS (J t) x) =
      L.localAnnulusField hn g (i,t,r,x) := by
    change _ = (Real.sqrt t/L.s) • sphereBivector n x (gradS (J (t+q)) x) -
      (Real.sqrt t/L.s) • sphereBivector n x (gradS (J t) x)
    change (Real.sqrt t/L.s) • sphereBivectorCLM n x (gradS (J (t+q)) x-gradS (J t) x) = _
    rw [map_sub,smul_sub]
    rfl
  rw [hAnn x] at hId
  change L.shortLocalField hn g P = y P + observeHeat z P - L.localAnnulusField hn g P at hId
  let zR := fun x => z (i,t,r,x)
  let yR := fun x => y (i,t,r,x)
  let YR := fun x => Y (i,t,r,x)
  have hz : Continuous zR :=
    (sphereBivector_continuous continuous_id (contDiff_gradS (hJ t)).continuous).const_smul (Real.sqrt t/L.s)
  have hy : Continuous yR := ((sphereBivector_continuous continuous_id (contDiff_gradS (L.f_smooth i)).continuous).const_smul
    (Real.sqrt t)).sub hz
  have hYR : Continuous YR := (hβ i t).continuous.smul
    ((radialDetector_contDiff (Real.rpow_pos_of_pos hh _)).continuous.comp hy)
  have hAdd : observeHeat (fun w => Y w+z w) P = observeHeat Y P+observeHeat z P := by
    have hK := (kernel_slice hn hq x).continuous
    change (∫ w,kernel n q x w • (YR w+zR w) ∂round n) =
      (∫ w,kernel n q x w • YR w ∂round n)+(∫ w,kernel n q x w • zR w ∂round n)
    simp_rw [smul_add]
    exact integral_add ((Smoothing.round_param n).integrable (hK.smul hYR))
      ((Smoothing.round_param n).integrable (hK.smul hz))
  change L.shortLocalField hn g P =
    y P-Y P+(Y P-observeHeat Y P)+observeHeat (fun w => Y w+z w) P-L.localAnnulusField hn g P
  rw [hId,hAdd]
  abel

/-- The short-time probability bound on the actual weighted list and
both physical time variables. The three integrability conditions are
the same volume-square, annulus-square and cancellation budgets. -/
theorem shortLocalField_probability [Countable ι] [MeasurableSingletonClass ι] (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (hMass : L.mass ≠ (⊤ : ℝ≥0∞)) :
    let ν := L.observationLaw h 1
    let z := L.potentialBivector hn g (fun t _ => t)
    let y := L.initialLocalField hn g
    let Y := L.clippedField hn g β h
    let A := L.localAnnulusField hn g
    let D := fun p => Y p-observeHeat Y p
    let E := observeHeat (fun w => Y w+z w)
    Integrable (fun p => ‖D p‖^2) ν →
    Integrable (fun p => ‖A p‖^2) ν →
    Integrable (fun p => ‖E p‖) ν →
    ν.real {p | η < ‖L.shortLocalField hn g p‖} ≤ ν.real {p | y p ≠ Y p}+
      (9/η^2)*((∫ p,‖D p‖^2 ∂ν)+(∫ p,‖A p‖^2 ∂ν))+(3/η)*(∫ p,‖E p‖ ∂ν) := by
  dsimp only
  intro hD hA hE
  let _ : IsFiniteMeasure (L.observationLaw h 1) :=
    ⟨(L.observationLaw_univ hn hh (by norm_num)).trans_lt (lt_top_iff_ne_top.2 hMass)⟩
  exact short_time_probability_bound _ (L.shortLocalField_decomposition hn hρ g β hg hβ hh)
    (ae_of_all _ fun _ hx => not_not.mp hx) hη hD hA hE

end RecoveryGradientList

end YauGap.Recovery
