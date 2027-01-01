module

public import Gap.Core.Comparison.Replacement
public import Gap.Moving.ActualAngularMaskedBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving
open YauGap.Comparison YauGap.Transfer

/-- Nonnegative true angular pairings have Borel representatives jointly
in the physical heat time and in the moving charge. -/
theorem actual_angle_pair_borel {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair₀ : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair₀ s ε b M c C T) (hW : Charge W)
    {F : ℝ → Amb n → ℝ} {D : ℝ} (m : MovingMask B D F) :
    ∃ I J : ℝ × ℝ → ℝ≥0∞, Measurable I ∧ Measurable J ∧
      ∀ t ∈ Ioc 0 T, ∀ l,
        I (t,l) = ENNReal.ofReal (RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)) ∧
        J (t,l) = ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)) := by
  let G t := ρ*(W*F t)
  let V := ρ*W
  let X := (ℝ × ℝ) × Amb n
  have hV : Charge V := (rho_charge B.p pair₀).mul hW
  have hG : Measurable (uncurry G) :=
    (((rho_charge B.p pair₀).meas.comp measurable_snd).mul
      ((hW.meas.comp measurable_snd).mul m.hm))
  let P (D₀ : Test n) (p : ℝ × ℝ) := pair hn p.2 (G p.1) V D₀
  have hP (D₀ : Test n) (hD : Observable D₀) : Measurable (P D₀) := by
    have hR : Measurable (fun z : X => row hn z.1.2 V D₀ z.2) :=
      row_measurable hn hD measurable_fst.snd measurable_snd (hV.meas.comp measurable_snd)
    have hz : Measurable (fun z : X => G z.1.1 z.2) :=
      hG.comp (measurable_fst.fst.prodMk measurable_snd)
    have hj : Measurable (fun z : X => ENNReal.ofReal (G z.1.1 z.2)*ENNReal.ofReal (row hn z.1.2 V D₀ z.2)) :=
      hz.ennreal_ofReal.mul hR.ennreal_ofReal
    exact hj.lintegral_prod_right'
  refine ⟨P (tangentLoss A),P (exteriorLoss A),hP _ (tangent_obs hn pair₀),hP _ (exterior_obs hn pair₀),?_⟩
  intro t ht l
  exact actual_pair hn B.p pair₀ l (hW.mul (m.bd _ ht).charge) hW

end YauGap.Moving
