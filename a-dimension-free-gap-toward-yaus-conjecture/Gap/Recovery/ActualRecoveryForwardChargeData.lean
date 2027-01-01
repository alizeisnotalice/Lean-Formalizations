module
public import Gap.Recovery.ActualRecoveryForwardReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat RecoveryGradientList
open scoped ENNReal ContDiff NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem recovery_band_quotient_eq
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ)
    (i : ℕ) (t : ℝ)
    (hBox : ∀ x,η i t x∈Icc (0:ℝ) 1)
    (hSupp : ∀ x,‖x‖=Real.sqrt n→0<η i t x→x∈centralBand (1/8) 16 s Q.scale t) :
    (fun x=>L.localRecoveryCharge η i t x^2/recoveryBandWeight Q t x)=ᵐ[weighted ρ]
      (fun x=>L.localRecoveryCharge η i t x^2/Q.weight x) := by
  filter_upwards [pair.2.2.1.2.1] with x hx
  by_cases hp : 0<η i t x
  · have hB := hSupp x hx hp
    unfold recoveryBandWeight
    rw [indicator_of_mem hB]
  · have hz : η i t x=0 := le_antisymm (le_of_not_gt hp) (hBox x).1
    simp [RecoveryGradientList.localRecoveryCharge,hz]

set_option maxHeartbeats 2200000 in
theorem actual_recovery_forward_charge_data {w M : ℝ} (hw : 0<w) (hM : 0≤M) :
    ∃ D≥0, ∀ {n : ℕ} (hn : 0<n) {ρ : Amb n→ℝ} {A : Amb n→End n}
      (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s : ℝ} (hs : 0<s) {ι : Type*}
      (Q : ℕ→CommonPhysicalSources hn p pair s ι) (L : RecoveryGradientList n ℕ)
      (hρ : L.ρ=ρ) (hsL : L.s=s)
      (B : ∀ i∈L.indices,Transport.Range (Q i) (1/8) 16 L.T)
      (η : ℕ→ℝ→Amb n→ℝ) (hη : ∀ i,Measurable (Function.uncurry (η i)))
      (hBoxη : ∀ i t x,η i t x∈Icc (0:ℝ) 1)
      (hSuppη : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n→0<η i t x→x∈centralBand (1/8) 16 s (Q i).scale t)
      (hWeight : ∀ i∈L.indices,∀ t,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |L.b i x|≤M)
      (hBoxA : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,L.a i (t,x)∈Icc (0:ℝ) 1)
      (hAct : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,0<L.a i (t,x)→0<η i t x)
      {E : ℝ} (hCost : recoveryBracket L.indices L.weight L.T
        (fun i t=>∫⁻ x,ENNReal.ofReal (|L.localRecoveryCharge η i t x|+
          (L.localRecoveryCharge η i t x)^2/(Q i).weight x) ∂weighted ρ)≤ENNReal.ofReal E),
      let V i := recoveryBandWeight (Q i)
      L.ForwardChargeData (L.localRecoveryCharge η) V D E ∧
      (∀ j i, i∈L.indices→∀ᵐ t ∂logTime L.T,
        ∀ r∈Ioc 0 (1/2:ℝ),∀ᵐ x ∂round n,
        x∈logarithmicDyadicBands (fun y=>Real.log ((Q i).scale t y/s)) j →
        (∫ y,kernel n (r*t) y x ∂L.patch i t)≤D*(L.s/t)*(t/(r*t))^(51/100:ℝ)*
          Real.exp (-((Real.log 2)^2/491520000)*(j:ℝ)^2)) := by
  obtain ⟨D,hD,hForward⟩ := actual_recovery_forward_receiver hw
  refine ⟨D,hD,?_⟩
  intro n hn ρ A p pair s hs ι Q L hρ hsL B η hη hBoxη hSuppη hWeight hBoxA hAct E hCost V
  let _ : IsProbabilityMeasure (weighted L.ρ) := hρ.symm ▸ pair.2.2.1.1
  have hVm (i : ℕ) : Measurable (Function.uncurry (V i)) := recoveryBandWeight_measurable (Q i) hs
  have hSupport (i : ℕ) (hi : i∈L.indices) (t : ℝ) (ht : t∈Ioc 0 L.T) :
      ∀ᵐ x ∂weighted ρ,0<L.a i (t,x)→x∈centralBand (1/8) 16 s (Q i).scale t ∧ w≤(Q i).weight x := by
    filter_upwards [pair.2.2.1.2.1,hAct i hi t ht,hWeight i hi t] with x hx hAx hW hPos
    have he := hAx hPos
    exact ⟨hSuppη i hi t x hx he,(hW he).1⟩
  obtain ⟨hSrc,hTgt⟩ := hForward hn p pair hs Q L hρ hsL B hBoxA hSupport
  have hTime : ∀ᵐ t ∂logTime L.T,t∈Ioc 0 L.T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hRow (i : ℕ) (hi : i∈L.indices) (t : ℝ) :
      Integrable (V i t) (weighted L.ρ) ∧ (0≤ᵐ[weighted L.ρ] V i t) ∧
      (∀ᵐ x ∂weighted L.ρ,V i t x=0→L.localRecoveryCharge η i t x=0) ∧
      Integrable (fun x=>L.localRecoveryCharge η i t x^2/V i t x) (weighted L.ρ) := by
    let W := ∑ j∈(Q i).indices,(Q i).c j*((Q i).component j).M^4
    have hW₀ : 0≤W := Finset.sum_nonneg fun j hj=>mul_nonneg ((Q i).positive j hj).le (by positivity)
    have hVb : ∀ᵐ x ∂weighted L.ρ,V i t x∈Icc (0:ℝ) W := by
      rw [hρ]
      filter_upwards [((Q i).weight_bounded hs.le).2.2] with x hx
      by_cases hB : x∈centralBand (1/8) 16 s (Q i).scale t
      · unfold V recoveryBandWeight
        rw [indicator_of_mem hB]
        exact ⟨((Q i).weight_bounded hs.le).1 x,hx⟩
      · unfold V recoveryBandWeight
        rw [indicator_of_notMem hB]
        exact ⟨le_rfl,hW₀⟩
    have hCut : ∀ᵐ x ∂weighted L.ρ,η i t x∈Icc (0:ℝ) 1 ∧
        (0<η i t x→w≤V i t x ∧ |L.b i x|≤M) := by
      rw [hρ]
      filter_upwards [pair.2.2.1.2.1,hWeight i hi t] with x hx hW
      refine ⟨hBoxη i t x,?_⟩
      intro hPos
      have hB := hSuppη i hi t x hx hPos
      unfold V recoveryBandWeight
      rw [indicator_of_mem hB]
      exact hW hPos
    have hh := L.localRecovery_charge_quotient hη hVm i t hw hM hVb hCut
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  have hB : recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (∫ y,L.localRecoveryCharge η i t y^2/V i t y ∂weighted L.ρ))≤ENNReal.ofReal E := by
    refine (recoveryBracket_mono_ae _ _ _ ?_).trans hCost
    intro i hi
    filter_upwards [] with t
    have hEq := recovery_band_quotient_eq (Q i) hs L η i t (hBoxη i t) (hSuppη i hi t)
    have hRow' := (hRow i hi t).2.2.2
    rw [hρ] at hRow' ⊢
    have hNonneg : 0≤ᵐ[weighted ρ] (fun x=>L.localRecoveryCharge η i t x^2/V i t x) := by
      have hh := (hRow i hi t).2.1
      rw [hρ] at hh
      exact hh.mono fun x hx=>div_nonneg (sq_nonneg _) hx
    rw [ofReal_integral_eq_lintegral_ofReal hRow' hNonneg]
    apply lintegral_mono_ae
    filter_upwards [hEq] with x hx
    change _≤ENNReal.ofReal (|L.localRecoveryCharge η i t x|+L.localRecoveryCharge η i t x^2/(Q i).weight x)
    rw [hx]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨⟨fun i hi=>ae_of_all _ (hRow i hi),hB,?_,?_⟩,?_⟩
  · intro i hi
    filter_upwards [hTime] with t ht
    intro l hl x hx
    rw [hρ,hsL]
    exact hSrc i hi t ht l hl x hx
  · intro i hi
    filter_upwards [hTime] with t ht
    intro l hl x hx
    rw [hsL]
    exact (hTgt i hi t ht l hl x hx).1
  · intro j i hi
    filter_upwards [hTime] with t ht
    intro r hr
    have hr' : r*t∈Ioc 0 t := ⟨mul_pos hr.1 ht.1,mul_le_of_le_one_left ht.1.le (hr.2.trans (by norm_num))⟩
    filter_upwards [round_support n] with x hx hxB
    rw [hsL]
    exact ((hTgt i hi t ht (r*t) hr' x hx).2 j hxB).trans_eq (by ring)

end YauGap.Recovery
