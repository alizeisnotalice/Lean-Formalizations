module

public import Gap.Recovery.RecoveryChargeData
public import Gap.Endpoint.ChargeDomination

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- The actual local real charge is the larger cutoff times the physical
scaled response. The error measure retains exactly the same cutoff. -/
def localRecoveryCharge (η : ι → ℝ → Amb n → ℝ) (i : ι) (t : ℝ) (x : Amb n) : ℝ :=
  η i t x * L.b i x

def localRecoveryError (η : ι → ℝ → Amb n → ℝ) (i : ι) (t : ℝ) : Measure (Amb n) :=
  (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (η i t x * |L.b i x-L.f i x|))

theorem localRecoveryCharge_measurable {η : ι → ℝ → Amb n → ℝ}
    (hη : ∀ i, Measurable (Function.uncurry (η i))) (i : ι) :
    Measurable (Function.uncurry (L.localRecoveryCharge η i)) :=
  (hη i).mul ((L.b_continuous i).measurable.comp measurable_snd)

theorem localRecoveryError_mass_measurable {η : ι → ℝ → Amb n → ℝ}
    (hη : ∀ i, Measurable (Function.uncurry (η i))) (i : ι) :
    Measurable (fun t => (L.localRecoveryError η i t) univ) := by
  let _ : SFinite (weighted L.ρ) := by unfold weighted; infer_instance
  unfold localRecoveryError
  simp_rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hE : Measurable (fun x : ℝ × Amb n => |L.b i x.2-L.f i x.2|) :=
    continuous_abs.measurable.comp (((L.b_continuous i).measurable.comp measurable_snd).sub
      ((L.f_smooth i).continuous.measurable.comp measurable_snd))
  exact ((hη i).mul hE).ennreal_ofReal.lintegral_prod_right'

/-- The signed domination in M:26 with the literal activated law L.patch.
All bounds need only hold on the physical sphere. The square of the
activation is already the exact density used by L.patch. -/
theorem localRecoveryCharge_domination {η : ι → ℝ → Amb n → ℝ}
    (hη : ∀ i, Measurable (Function.uncurry (η i)))
    (i : ι) (t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hBounds : ∀ x, ‖x‖ = Real.sqrt n → η i t x ∈ Icc (0:ℝ) 1 ∧ L.a i (t,x) ∈ Icc (0:ℝ) 1)
    (hPositive : ∀ x, ‖x‖ = Real.sqrt n → 0 < η i t x → 0 ≤ L.f i x)
    (hActivation : ∀ x, ‖x‖ = Real.sqrt n → 0 < L.a i (t,x) → η i t x = 1 ∧ c ≤ L.f i x) :
    ENNReal.ofReal c • L.patch i t ≤
      (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (L.localRecoveryCharge η i t x) 0)) +
        L.localRecoveryError η i t ∧
    (∫⁻ x, ENNReal.ofReal (max (-L.localRecoveryCharge η i t x) 0) ∂weighted L.ρ) ≤
      L.localRecoveryError η i t univ := by
  let τ := weighted L.ρ
  let _ : SFinite τ := by unfold τ weighted; infer_instance
  have hs : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  have hM : Measurable (fun x => ENNReal.ofReal (L.a i (t,x))) :=
    ((L.a_measurable i).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hG : Measurable (fun x => ENNReal.ofReal (max (L.localRecoveryCharge η i t x) 0)) :=
    (((L.localRecoveryCharge_measurable hη i).comp (measurable_const.prodMk measurable_id)).max measurable_const).ennreal_ofReal
  refine ⟨?_,?_⟩
  · unfold patch recoveryPatchLaw localRecoveryError
    rw [← withDensity_smul _ hM, ← withDensity_add_left hG]
    apply withDensity_mono
    filter_upwards [hs] with x hx
    change ENNReal.ofReal c * ENNReal.ofReal (L.a i (t,x)) ≤ ENNReal.ofReal (max (L.localRecoveryCharge η i t x) 0) + ENNReal.ofReal (η i t x * |L.b i x-L.f i x|)
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg (hBounds x hx).1.1 (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    change c*L.a i (t,x) ≤ max (η i t x*L.b i x) 0+η i t x*|L.b i x-L.f i x|
    by_cases hPos : 0 < L.a i (t,x)
    · obtain ⟨he,hcF⟩ := hActivation x hx hPos
      rw [he,one_mul,one_mul]
      have hcb : c ≤ L.b i x+|L.b i x-L.f i x| := by linarith [neg_le_abs (L.b i x-L.f i x)]
      exact (mul_le_of_le_one_right hc (hBounds x hx).2.2).trans (hcb.trans
        (add_le_add (le_max_left _ _) le_rfl))
    · have hz : L.a i (t,x)=0 := le_antisymm (le_of_not_gt hPos) (hBounds x hx).2.1
      rw [hz,mul_zero]
      exact add_nonneg (le_max_right _ _) (mul_nonneg (hBounds x hx).1.1 (abs_nonneg _))
  · unfold localRecoveryError
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    apply ENNReal.ofReal_le_ofReal
    change max (-(η i t x*L.b i x)) 0 ≤ η i t x*|L.b i x-L.f i x|
    apply max_le
    · by_cases hPos : 0 < η i t x
      · have hb : -L.b i x ≤ |L.b i x-L.f i x| := by linarith [hPositive x hx hPos,neg_le_abs (L.b i x-L.f i x)]
        rw [neg_mul_eq_mul_neg]
        exact mul_le_mul_of_nonneg_left hb hPos.le
      · have hz : η i t x=0 := le_antisymm (le_of_not_gt hPos) (hBounds x hx).1.1
        simp [hz]
    · exact mul_nonneg (hBounds x hx).1.1 (abs_nonneg _)

end RecoveryGradientList
end YauGap.Recovery
