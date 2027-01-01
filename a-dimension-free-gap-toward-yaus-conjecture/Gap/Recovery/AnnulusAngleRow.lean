module

public import Gap.Recovery.AnnulusMovementRow
public import Gap.Recovery.PositiveAngularKernel
public import Gap.Angular.PointwiseProjectedScore

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection Transfer Metric InnerProductSpace
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

noncomputable abbrev UnitRound (n : ℕ) := sphere (0 : Amb n) 1

theorem roundRotation_continuous_joint (hn : 0 < n) :
    Continuous (fun p : UnitRound n × TensorRotationGroup n =>
      (roundRotationHeatLaw n hn).roundRotation p.2 p.1) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : UnitRound n × TensorRotationGroup n => (p.2 : End n) p.1.1)
  exact (continuous_subtypeVal.comp continuous_snd).clm_apply
    (continuous_subtypeVal.comp continuous_fst)

theorem rotationBivectorAngle_continuous (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) : Continuous (RoundNormal.rotationBivectorAngle n hn A) := by
  let R := fun p : UnitRound n × TensorRotationGroup n => (roundRotationHeatLaw n hn).roundRotation p.2 p.1
  let F := fun x : UnitRound n => bivectorTensor (Heat.basis n) x.1 (complement A (radial n x))
  have hF : Continuous F := continuous_bivectorTensor _ continuous_subtypeVal
    ((continuous_complement h.2.1.continuous).comp (continuous_radial n))
  change Continuous (fun p => 1-⟪F p.1,F (R p)⟫_ℝ)
  exact continuous_const.sub ((hF.comp continuous_fst).inner (𝕜 := ℝ) (hF.comp (roundRotation_continuous_joint hn)))

set_option maxHeartbeats 500000 in
theorem rotationTangentAngle_continuous (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) : Continuous (RoundNormal.rotationTangentAngle n hn A) := by
  have he : RoundNormal.rotationTangentAngle n hn A =
      fun p : UnitRound n × TensorRotationGroup n => tangentLoss A (radial n p.1) p.2 :=
    funext fun p => (actual_stress_center_pair_angle hn h p.1 p.2).symm
  rw [he]
  let J : UnitRound n × TensorRotationGroup n → Amb n × TensorRotationGroup n :=
    fun p => (radial n p.1,p.2)
  have hJ : Continuous J := ((continuous_radial n).comp continuous_fst).prodMk continuous_snd
  change Continuous (Function.uncurry (tangentLoss A) ∘ J)
  exact (continuous_loss h).comp hJ

noncomputable def annulusRotationRow (hn : 0 < n) (f : Amb n → ℝ)
    (angle : UnitRound n × TensorRotationGroup n → ℝ) (t : ℝ) (x : UnitRound n) : ℝ :=
  ∫ g : TensorRotationGroup n, f ((g : End n) (radial n x)) * angle (x,g)
    ∂tensorHeatLaw n hn t.toNNReal

theorem annulusRotationRow_joint_continuous (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f)
    {angle : UnitRound n × TensorRotationGroup n → ℝ} (ha : Continuous angle) :
    Continuous (Function.uncurry (annulusRotationRow hn f angle)) :=
  rotation_integral_joint_continuous hn
    ((hf.comp ((continuous_subtypeVal.comp continuous_snd).clm_apply
      ((continuous_radial n).comp continuous_fst))).mul ha)

set_option maxHeartbeats 450000 in
/-- The integrated fixed-bivector loss row differs from the transported
tangent loss row by a universal constant times the positive primitive. -/
theorem actual_annulus_angle_row (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B)
    (x : UnitRound n) :
    (∫ t in l/2..l, annulusRotationRow hn f (RoundNormal.rotationBivectorAngle n hn A) t x) ≤
      2*(∫ t in l/2..l, annulusRotationRow hn f (RoundNormal.rotationTangentAngle n hn A) t x) +
        4096*l*B := by
  obtain ⟨p,ν,hpm,hν,hp,hMass,hMom⟩ := smoothPair_normal_sampling_unitSphere hn h
  let L := roundRotationHeatLaw n hn
  let H := fun t => annulusRotationRow hn f (RoundNormal.rotationBivectorAngle n hn A) t x
  let G := fun t => annulusRotationRow hn f (RoundNormal.rotationTangentAngle n hn A) t x
  let Q := fun g : TensorRotationGroup n =>
    f ((g : End n) (radial n x)) *
      (∑ i, p x i * (‖x.1 - (g : End n) x.1‖^2 + ‖ν x i - (g : End n) (ν x i)‖^2))
  let R := fun t : ℝ => ∫ g,Q g ∂tensorHeatLaw n hn t.toNNReal
  have hFix : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have hH : Continuous H :=
    (annulusRotationRow_joint_continuous hn hf.continuous (rotationBivectorAngle_continuous hn h)).comp hFix
  have hG : Continuous G :=
    (annulusRotationRow_joint_continuous hn hf.continuous (rotationTangentAngle_continuous hn h)).comp hFix
  have hAct (w : Amb n) : Continuous (fun g : TensorRotationGroup n => (g : End n) w) :=
    continuous_subtypeVal.clm_apply continuous_const
  have hQ : Continuous Q :=
    (hf.continuous.comp (hAct (radial n x))).mul (continuous_finsetSum _ fun i _ =>
      ((((continuous_const.sub (hAct x.1)).norm.pow 2).add
        ((continuous_const.sub (hAct (ν x i))).norm.pow 2)).const_mul (p x i)))
  have hR : Continuous R := tensorHeatLaw_integral_continuous hn hQ
  have hPoint : ∀ t, H t ≤ 2*G t+8*R t := by
    intro t
    let μ := tensorHeatLaw n hn t.toNNReal
    let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
    let _ : IsFiniteMeasureOnCompacts μ :=
      ⟨fun s _ => (measure_mono (μ := μ) (subset_univ s)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
    let f0 := fun g : TensorRotationGroup n => f ((g : End n) (radial n x))
    let a := fun g => f0 g * RoundNormal.rotationBivectorAngle n hn A (x,g)
    let b := fun g => f0 g * RoundNormal.rotationTangentAngle n hn A (x,g)
    have hf0 : Continuous f0 := hf.continuous.comp (hAct (radial n x))
    have hi (J : TensorRotationGroup n → ℝ) (hJ : Continuous J) : Integrable J μ :=
      hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ha : Integrable a μ := hi a (hf0.mul ((rotationBivectorAngle_continuous hn h).comp
      (continuous_const.prodMk continuous_id)))
    have hb : Integrable b μ := hi b (hf0.mul ((rotationTangentAngle_continuous hn h).comp
      (continuous_const.prodMk continuous_id)))
    have hI := integral_mono_ae ha ((hb.const_mul 2).add ((hi Q hQ).const_mul 8)) (ae_of_all μ fun g => by
      have h₁ : RoundNormal.rotationBivectorAngle n hn A (x,g) =
          RoundNormal.exteriorAngle L p ν hν (x,g) := by
        unfold RoundNormal.rotationBivectorAngle
        dsimp only
        rw [bivectorTensor_of_normalLaw _ _ _ (p x) (ν x) (hMom x),
          bivectorTensor_of_normalLaw _ _ _ (p (L.roundRotation g x))
            (ν (L.roundRotation g x)) (hMom (L.roundRotation g x))]
        exact (RoundNormal.exteriorAngle_pairing L p ν hν hMass x g).symm
      have h₂ : RoundNormal.rotationTangentAngle n hn A (x,g) =
          RoundNormal.rotationAngle L p ν hν (x,g) :=
        (RoundNormal.rotationAngle_complement_pairing (Heat.basis n) L p ν hν hMass
          (fun y ↦ complement A (radial n y)) hMom x g).symm
      have he := independentAverage_angle_le (p x) (p (L.roundRotation g x))
        (RoundNormal.angleSample L ν hν x g) (hp x) (hp (L.roundRotation g x))
      change RoundNormal.exteriorAngle L p ν hν (x,g) ≤
        2*RoundNormal.rotationAngle L p ν hν (x,g)+8*RoundNormal.move L p ν hν (x,g) at he
      rw [← h₁, ← h₂] at he
      have hE := RoundNormal.move_le_left L p ν hν hp hMass x g
      have hPos := hf₀ _ ((Unitary.norm_map g (radial n x)).trans (norm_radial x))
      change f0 g * RoundNormal.rotationBivectorAngle n hn A (x,g) ≤
         2*(f0 g * RoundNormal.rotationTangentAngle n hn A (x,g)) + 8*Q g
      have hh := mul_le_mul_of_nonneg_left he hPos
      have hv := mul_le_mul_of_nonneg_left hE hPos
      change f0 g * _ ≤ Q g at hv
      linarith only [hh,hv])
    change (∫ g, a g ∂μ) ≤ ∫ g, 2*b g+8*Q g ∂μ at hI
    rw [integral_add (hb.const_mul 2) ((hi Q hQ).const_mul 8),
      integral_const_mul, integral_const_mul] at hI
    exact hI
  have hSum : Continuous (fun t => 2*G t+8*R t) := (hG.const_mul 2).add (hR.const_mul 8)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show l/2 ≤ l by linarith)
    (hH.intervalIntegrable _ _) (hSum.intervalIntegrable _ _) (fun t _ => hPoint t)
  rw [intervalIntegral.integral_add ((hG.const_mul 2).intervalIntegrable _ _)
    ((hR.const_mul 8).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  have hb := actual_annulus_sampled_movement hn hl hf hf₀ hB hJ (p x) (hp x) (hMass x) (ν x)
    (fun i => (hν x i).1) x
  change (∫ t in l/2..l, R t) ≤ _ at hb
  exact hi.trans (by linarith only [hb])

end YauGap.Recovery
