module
public import Gap.Recovery.ActualRecoveryM26
public import Gap.Recovery.ActualRecoveryM27OtherCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat RecoveryGradientList
open scoped ENNReal ContDiff NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

def recoveryBandWeight (Q : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) : ℝ :=
  (centralBand (1/8) 16 s Q.scale t).indicator Q.weight x

theorem recoveryBandWeight_measurable (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s) :
    Measurable (Function.uncurry (recoveryBandWeight Q)) := by
  let B := {z : ℝ×Amb n|z.2∈centralBand (1/8) 16 s Q.scale z.1}
  have hB : MeasurableSet B := measurableSet_Icc.preimage (Q.scale_joint_measurable hs.le)
  have hW : Measurable Q.weight := by
    unfold CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun j _=>((((Lp.stronglyMeasurable
      (weightedH2Value p (Q.component j).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  have h := (hW.comp measurable_snd).indicator hB
  exact h

theorem recoveryBandWeight_law (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s) (t : ℝ) :
    (weighted ρ).withDensity (fun x=>ENNReal.ofReal (recoveryBandWeight Q t x))=
      Q.law.restrict (centralBand (1/8) 16 s Q.scale t) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let B := centralBand (1/8) 16 s Q.scale t
  have hB : MeasurableSet B := Transport.band_measurable Q hs.le (1/8) 16 t
  change _=( (weighted ρ).withDensity (fun x=>ENNReal.ofReal (Q.weight x))).restrict B
  rw [restrict_withDensity hB,← withDensity_indicator hB]
  congr 1
  funext x
  by_cases hx : x∈B
  · rw [indicator_of_mem hx]
    unfold recoveryBandWeight
    exact congrArg ENNReal.ofReal (indicator_of_mem hx _)
  · rw [indicator_of_notMem hx]
    unfold recoveryBandWeight
    rw [indicator_of_notMem hx,ENNReal.ofReal_zero]

theorem recovery_patch_le_band_law
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s) (L : RecoveryGradientList n ℕ)
    (hρ : L.ρ=ρ) (i : ℕ) (t : ℝ) {w : ℝ} (hw : 0<w)
    (hBox : ∀ᵐ x ∂weighted ρ,L.a i (t,x)∈Icc (0:ℝ) 1)
    (hSupport : ∀ᵐ x ∂weighted ρ,0<L.a i (t,x)→
      x∈centralBand (1/8) 16 s Q.scale t ∧ w≤Q.weight x) :
    L.patch i t≤ENNReal.ofReal w⁻¹ • Q.law.restrict (centralBand (1/8) 16 s Q.scale t) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hM : Measurable (fun x=>ENNReal.ofReal (recoveryBandWeight Q t x)) :=
    ((recoveryBandWeight_measurable Q hs).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← recoveryBandWeight_law Q hs t,← withDensity_smul _ hM]
  unfold RecoveryGradientList.patch recoveryPatchLaw
  rw [hρ]
  apply withDensity_mono
  filter_upwards [hBox,hSupport] with x hx hS
  change ENNReal.ofReal (L.a i (t,x))≤ENNReal.ofReal w⁻¹*ENNReal.ofReal (recoveryBandWeight Q t x)
  by_cases hPos : 0<L.a i (t,x)
  · obtain ⟨hBand,hW⟩ := hS hPos
    unfold recoveryBandWeight
    rw [indicator_of_mem hBand,← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le)]
    exact ENNReal.ofReal_le_ofReal (hx.2.trans ((one_le_div hw).mpr hW |>.trans_eq (by ring)))
  · rw [show L.a i (t,x)=0 from le_antisymm (le_of_not_gt hPos) hx.1,ENNReal.ofReal_zero]
    exact bot_le

set_option maxHeartbeats 2000000 in
/-- True restricted source and actual activated target meet the same
forward law and Gaussian row-tail heat bounds. -/
theorem actual_recovery_forward_receiver {w : ℝ} (hw : 0<w) :
    ∃ D≥0, ∀ {n : ℕ} (hn : 0<n) {ρ : Amb n→ℝ} {A : Amb n→End n}
      (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s : ℝ} (hs : 0<s) {ι : Type*}
      (Q : ℕ→CommonPhysicalSources hn p pair s ι) (L : RecoveryGradientList n ℕ)
      (hρ : L.ρ=ρ) (hsL : L.s=s)
      (B : ∀ i∈L.indices,Transport.Range (Q i) (1/8) 16 L.T)
      (hBox : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,L.a i (t,x)∈Icc (0:ℝ) 1)
      (hSupport : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,0<L.a i (t,x)→
        x∈centralBand (1/8) 16 s (Q i).scale t ∧ w≤(Q i).weight x),
      (∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ l∈Ioc 0 t,∀ x,‖x‖=Real.sqrt n→
        (∫ y,kernel n l x y ∂((weighted ρ).withDensity (fun y=>ENNReal.ofReal (recoveryBandWeight (Q i) t y))))≤
          (D*s/t)*(t/l)^(51/100:ℝ)) ∧
      (∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ l∈Ioc 0 t,∀ x,‖x‖=Real.sqrt n→
        (∫ y,kernel n l x y ∂L.patch i t)≤(D*s/t)*(t/l)^(51/100:ℝ) ∧
        ∀ j : ℤ,x∈logarithmicDyadicBands (fun y=>Real.log ((Q i).scale t y/s)) j →
          (∫ y,kernel n l y x ∂L.patch i t)≤
            (D*s/t)*(t/l)^(51/100:ℝ)*Real.exp (-((Real.log 2)^2/491520000)*(j:ℝ)^2)) := by
  let K := max 1 w⁻¹
  have hK : 0≤K := zero_le_one.trans (le_max_left _ _)
  obtain ⟨D,hD,hH⟩ := actual_recovery_forward_heat (c:=1/8) (C:=16) (K:=K)
    (by norm_num) (by norm_num) hK
  refine ⟨D,hD,?_⟩
  intro n hn ρ A p pair s hs ι Q L hρ hsL B hBox hSupport
  refine ⟨?_,?_⟩
  · intro i hi t ht l hl x hx
    rw [recoveryBandWeight_law (Q i) hs t]
    have hDom : (Q i).law.restrict (centralBand (1/8) 16 s (Q i).scale t)≤
      ENNReal.ofReal K • (Q i).law.restrict (centralBand (1/8) 16 s (Q i).scale t) := by
      intro U
      rw [Measure.smul_apply,smul_eq_mul]
      have hOne : (1:ℝ≥0∞)≤ENNReal.ofReal K := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      exact (one_mul _).symm.le.trans (mul_le_mul' hOne le_rfl)
    have h := (hH hn (Q i) hs ht.1 ((B i hi).time ht).1 ((B i hi).time ht).2 hDom hl hx).1
    exact h.trans_eq (by ring)
  · intro i hi t ht l hl x hx
    have hDom := recovery_patch_le_band_law (Q i) hs L hρ i t hw (hBox i hi t ht) (hSupport i hi t ht)
    have hDom' : L.patch i t≤ENNReal.ofReal K • (Q i).law.restrict (centralBand (1/8) 16 s (Q i).scale t) := by
      refine hDom.trans ?_
      intro U
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
    obtain ⟨h1,h2⟩ := hH hn (Q i) hs ht.1 ((B i hi).time ht).1 ((B i hi).time ht).2 hDom' hl hx
    refine ⟨h1.trans_eq (by ring),?_⟩
    intro j hj
    exact (h2 j hj).trans_eq (by ring)

end YauGap.Recovery
