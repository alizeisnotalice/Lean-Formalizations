module

public import Gap.Moving.DensityTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

variable {n : ℕ}

/-- Multiplication by an everywhere positive continuous function has the
pointwise reciprocal as inverse. -/
theorem bijective_roundMul_pos {p : Amb n → ℝ} (hp : Continuous p)
    (hpos : ∀ x, 0 < p x) :
    Function.Bijective (roundMul (round_support n) p hp) := by
  let M := roundMul (round_support n) p hp
  have hrecip : Continuous (fun x => (p x)⁻¹) := hp.inv₀ (fun x => (hpos x).ne')
  let N := roundMul (round_support n) (fun x => (p x)⁻¹) hrecip
  have hleft : Function.LeftInverse N M := by
    intro u
    apply Lp.ext
    filter_upwards [roundMul_ae (round_support n) hrecip (M u), roundMul_ae (round_support n) hp u]
      with x hx hy
    change N (M u) x = u x
    rw [show N (M u) x = (p x)⁻¹ * M u x from hx, show M u x = p x * u x from hy,
      ← mul_assoc, inv_mul_cancel₀ (hpos x).ne', one_mul]
  have hright : Function.RightInverse N M := by
    intro u
    apply Lp.ext
    filter_upwards [roundMul_ae (round_support n) hp (N u), roundMul_ae (round_support n) hrecip u]
      with x hx hy
    change M (N u) x = u x
    rw [show M (N u) x = p x * N u x from hx, show N u x = (p x)⁻¹ * u x from hy,
      ← mul_assoc, mul_inv_cancel₀ (hpos x).ne', one_mul]
  exact ⟨hleft.injective, hright.surjective⟩

def weightedH2Value {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  p.volumeToWeighted.toContinuousLinearMap.comp roundH2Value

/-- The same stress operator on the volume H² graph with output in the true
density-weighted (L^2) space. -/
def weightedH2L {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (A : Amb n → End n) (hA : Continuous A) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  p.volumeToWeighted.toContinuousLinearMap.comp (roundH2L A hA)

/-- The operator (X=sho^{-1}D) from the physical volume H² domain to the
density-weighted (L^2) space. -/
def weightedH2X {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (s : ℝ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  p.volumeToWeighted.toContinuousLinearMap.comp
    ((roundMul (round_support n) (fun x => (p.positiveExtension x)⁻¹)
      ((p.continuous_positiveExtension hρ).inv₀ (fun x => (p.positiveExtension_pos x).ne'))).comp
        (s • roundH2D n))

theorem weightedH2Value_smooth_ae {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    weightedH2Value p (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[weighted ρ] f := by
  apply (p.volumeToWeighted_ae _).trans
  exact (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
    (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp

theorem weightedH2L_smooth_ae {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    {A : Amb n → End n} (hA : Continuous A) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    weightedH2L p A hA (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[weighted ρ] Lop A f := by
  apply (p.volumeToWeighted_ae _).trans
  exact (Measure.absolutelyContinuous_of_le_smul p.weighted_le) (roundH2L_smooth_ae hf hA)

theorem weightedH2X_smooth_ae {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (s : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    weightedH2X p hρ s (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[weighted ρ] Xop s ρ f := by
  apply (p.volumeToWeighted_ae _).trans
  apply (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let w := roundH2D n u
  let k := fun x => (p.positiveExtension x)⁻¹
  have hk : Continuous k :=
    (p.continuous_positiveExtension hρ).inv₀ (fun x => (p.positiveExtension_pos x).ne')
  change roundMul (round_support n) k hk (s • w) =ᵐ[round n] Xop s ρ f
  filter_upwards [roundMul_ae (round_support n) hk (s • w), Lp.coeFn_smul s w,
    roundH2D_smooth_ae hf, p.positiveExtension_ae] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  change (p.positiveExtension x)⁻¹ * (s * w x) = -(s * lapS f x) / ρ x
  rw [h₄, show w x = -lapS f x from h₃]
  ring

/-- The weighted volume shift (a+sho^{-1}D) is bijective from the round
H² graph to the actual density-weighted (L^2) space. -/
theorem bijective_weighted_shift (hn : 0 < n)
    {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Function.Bijective (a • weightedH2Value p + weightedH2X p hρ s) := by
  let P := p.positiveExtension
  have hP : Continuous P := p.continuous_positiveExtension hρ
  let K := fun x => (P x)⁻¹
  have hK : Continuous K := hP.inv₀ (fun x => (p.positiveExtension_pos x).ne')
  let invM := roundMul (round_support n) K hK
  let load := roundPotentialLoad (n := n) s (fun x => a * P x) (continuous_const.mul hP)
  have hload : Function.Bijective load :=
    bijective_roundPotentialLoad hn hs (continuous_const.mul hP)
      (fun x _ => mul_pos ha (p.positiveExtension_pos x))
  have hinvM : Function.Bijective invM :=
    bijective_roundMul_pos hK (fun x => inv_pos.mpr (p.positiveExtension_pos x))
  have he (u : RoundDomain n) : (a • weightedH2Value p + weightedH2X p hρ s) u =
      p.volumeToWeighted (invM (load u)) := by
    change a • p.volumeToWeighted (roundH2Value u) + p.volumeToWeighted (invM (s • roundH2D n u)) = _
    rw [← map_smul, ← map_add]
    apply congrArg p.volumeToWeighted
    apply Lp.ext
    let v := roundH2Value u
    let w := roundH2D n u
    let m := roundMul (round_support n) (fun x => a * P x) (continuous_const.mul hP)
    change (a • v + invM (s • w) : Lp ℝ 2 (round n)) =ᵐ[round n] invM (m v + s • w)
    filter_upwards [Lp.coeFn_add (a • v) (invM (s • w)), Lp.coeFn_smul a v,
      roundMul_ae (round_support n) hK (s • w), roundMul_ae (round_support n) hK (m v + s • w),
      Lp.coeFn_add (m v) (s • w), Lp.coeFn_smul s w,
      roundMul_ae (round_support n) (continuous_const.mul hP) v] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₅ h₆
    rw [h₁, h₂, show invM (s • w) x = K x * (s • w) x from h₃,
      show invM (m v + s • w) x = K x * (m v + s • w) x from h₄, h₅, h₆,
      show m v x = (a * P x) * v x from h₇]
    have hx : K x * P x = 1 := inv_mul_cancel₀ (p.positiveExtension_pos x).ne'
    calc
      _ = a * (K x * P x) * v x + K x * (s * w x) := by rw [hx, mul_one]
      _ = _ := by ring
  rw [show (⇑(a • weightedH2Value p + weightedH2X p hρ s)) =
    p.volumeToWeighted ∘ invM ∘ load from funext he]
  exact p.volumeToWeighted.bijective.comp (hinvM.comp hload)

end YauGap.Moving
