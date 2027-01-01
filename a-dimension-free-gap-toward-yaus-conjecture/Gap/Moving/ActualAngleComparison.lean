module
public import Gap.Moving.ReverseMovingAngleRow
public import Gap.Moving.ReverseMovingAngle
public import Gap.Angular.AngularParetoLog

@[expose] public noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal

namespace YauGap.Moving
open YauGap.Comparison YauGap.Transfer YauGap.Geometry

/-- Both directions of (W11), using an already chosen exact Borel
representative of the quartic obstacle. -/
theorem actual_angle_comparisons {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair₀ : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair₀ s ε b M c C T) (hW : Charge W)
    (hLaw : raw (ρ*W) = B.law) {F : ℝ → Amb n → ℝ} {D K : ℝ} (m : MovingMask B D F)
    (hK : ‖weightedH2Value B.p B.q‖^2 ≤ K) {η : ℝ} (hη : 0 < η) :
    let I := Comparison.average T (fun p => ENNReal.ofReal (RoundNormal.angularI n hn ρ A
      (p.2*Real.exp p.1) ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n)))
    let J := Comparison.average T (fun p => ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A
      (p.2*Real.exp p.1) ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n)))
    let P := ENNReal.ofReal (constant η D c C M*s*K)
    J ≤ ENNReal.ofReal (1+η)*I+P ∧ I ≤ ENNReal.ofReal (1+η)*J+P := by
  intro I J P
  have h₀ := B.replace_mass hη ((rho_charge B.p pair₀).mul hW) hLaw m hK
  have h₁ := B.replace_mass_reverse hη ((rho_charge B.p pair₀).mul hW) hLaw m hK
  have ht : movingPair hn T (ρ*W) F (tangentLoss A) = I := by
    unfold movingPair I
    apply average_eq B.hT
    intro w hw z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p pair₀ _ (hW.mul (m.bd _ hw).charge) hW).1
  have he : movingPair hn T (ρ*W) F (exteriorLoss A) = J := by
    unfold movingPair J
    apply average_eq B.hT
    intro w hw z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p pair₀ _ (hW.mul (m.bd _ hw).charge) hW).2
  rw [ht,he] at h₀ h₁
  exact ⟨h₀,h₁⟩

/-- The real full rotational average has exactly the positive measure
representation used in (W11). -/
theorem actual_rotational_angle_real {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair₀ : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair₀ s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hW : Charge W) (hLaw : raw (ρ*W) = B.law)
    {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hProfile : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s)) :
    let I (t l : ℝ) := RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)
    let J w := ∫ z in Ioi (1:ℝ), (96/z^97)*I (Real.exp w) (z*Real.exp w)
    0 ≤ (∫ w in Iic (Real.log T),J w) ∧
      ENNReal.ofReal (∫ w in Iic (Real.log T),J w) =
        Comparison.average T (fun p => ENNReal.ofReal (I (Real.exp p.1) (p.2*Real.exp p.1))) := by
  intro I J
  let P := ((raw (ρ*W)) univ).toReal
  have hQ : Measurable (uncurry (fun t (z : ℝ) => z*t)) := measurable_snd.mul measurable_fst
  obtain ⟨hP,hI⟩ := actual_angular_pareto_log_integrable B hc hcc m hProfile hW hLaw
    (H := fun _ => W) (fun _ _ => hW) (hW.meas.comp measurable_snd) (ENNReal.toReal_nonneg : 0 ≤ P)
    (fun _ _ => le_rfl) hQ (fun t ht z hz => by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hz.le ht.1.le : 1*t ≤ z*t))
  have hJ₀ : 0 ≤ᵐ[volume.restrict (Iic (Real.log T))] J :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw => (hP w hw).1
  have hJi : IntegrableOn J (Iic (Real.log T)) := hI
  refine ⟨integral_nonneg_of_ae hJ₀,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hJi hJ₀]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw => (hP w hw).2)

end YauGap.Moving
