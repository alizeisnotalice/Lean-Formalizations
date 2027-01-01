module

public import Gap.Moving.LogTimeFubini

@[expose] public noncomputable section

open MeasureTheory Filter

namespace YauGap.Moving

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {σ : Measure Y} [SFinite μ] [SFinite σ]

/-- Integrate the two time-energy identities. The positivity of the
kept angle, the primitive energy, and the error reserve gives their
integrability on the same product measure. -/
theorem time_energy_integral_split {a b j r u d : X × Y → ℝ}
    (ha : Integrable a (μ.prod σ)) (hb : Integrable b (μ.prod σ))
    (hj : AEStronglyMeasurable j (μ.prod σ)) (hr : AEStronglyMeasurable r (μ.prod σ))
    (hu : AEStronglyMeasurable u (μ.prod σ))
    (h : ∀ᵐ x ∂μ.prod σ, 0 ≤ j x ∧ 0 ≤ r x ∧ 0 ≤ u x ∧
      a x = j x+r x+u x ∧ b x = j x+r x+d x) :
    Integrable j (μ.prod σ) ∧ Integrable r (μ.prod σ) ∧
    Integrable u (μ.prod σ) ∧ Integrable d (μ.prod σ) ∧
    (∫ x,a x ∂μ.prod σ) = (∫ x,j x ∂μ.prod σ)+(∫ x,r x ∂μ.prod σ)+(∫ x,u x ∂μ.prod σ) ∧
    (∫ x,b x ∂μ.prod σ) = (∫ x,j x ∂μ.prod σ)+(∫ x,r x ∂μ.prod σ)+(∫ x,d x ∂μ.prod σ) := by
  have hj₁ : Integrable j (μ.prod σ) := ha.mono' hj (h.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1,hx.2.2.2.1]
    linarith only [hx.2.1,hx.2.2.1])
  have hr₁ : Integrable r (μ.prod σ) := ha.mono' hr (h.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.2.1,hx.2.2.2.1]
    linarith only [hx.1,hx.2.2.1])
  have hu₁ : Integrable u (μ.prod σ) := ha.mono' hu (h.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.2.2.1,hx.2.2.2.1]
    linarith only [hx.1,hx.2.1])
  have hd₁ : Integrable d (μ.prod σ) := ((hb.sub hj₁).sub hr₁).congr (h.mono fun x hx => by
    change b x-j x-r x = d x
    rw [hx.2.2.2.2]
    ring)
  refine ⟨hj₁,hr₁,hu₁,hd₁,?_⟩
  constructor
  · calc
      _ = ∫ x,j x+r x+u x ∂μ.prod σ := integral_congr_ae (h.mono fun _ hx => hx.2.2.2.1)
      _ = _ := by
        have hh : Integrable (fun x => j x+r x) (μ.prod σ) := hj₁.add hr₁
        rw [integral_add hh hu₁,integral_add hj₁ hr₁]
  · calc
      _ = ∫ x,j x+r x+d x ∂μ.prod σ := integral_congr_ae (h.mono fun _ hx => hx.2.2.2.2)
      _ = _ := by
        have hh : Integrable (fun x => j x+r x) (μ.prod σ) := hj₁.add hr₁
        rw [integral_add hh hd₁,integral_add hj₁ hr₁]

end YauGap.Moving
