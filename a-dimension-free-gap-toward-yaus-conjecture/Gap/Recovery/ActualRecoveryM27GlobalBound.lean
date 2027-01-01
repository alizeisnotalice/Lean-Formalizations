module
public import Gap.Recovery.ActualRecoveryM27Bracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

set_option maxHeartbeats 2200000 in
theorem actual_recovery_M27_global_bracket {C w D : ℝ}
    (hC : 0≤C) (hw : 0<w) (hD : 0≤D) :
    ∃ K>0, ∀ {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
      (hn₂ : 2≤n) (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} {ι : Type*} (Q : ℕ→CommonPhysicalSources hn p pair s ι)
      (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
      (η : ℕ→ℝ→Amb n→ℝ) (dη : ℕ→ℝ→Amb n→Amb n)
      {g : ℕ→ℝ→Amb n→ℝ} (hg : ∀ i t,g i t=η i t*L.b i)
      (J : L.WeakRecoveryJets hn g)
      (B : ∀ i∈L.indices,Transport.Range (Q i) (1/8) 16 L.T)
      (hT₁ : L.T≤1) (hT₀ : 0≤L.T) {r : ℝ} (hr : r∈Ioc 0 1)
      (hηm : ∀ i∈L.indices,Measurable (Function.uncurry (η i)))
      (hdηm : ∀ i∈L.indices,Measurable (Function.uncurry (dη i)))
      (hbSmooth : ∀ i∈L.indices,ContDiff ℝ ∞ (L.b i))
      (hη : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,VolumeHOne (η i t) (dη i t))
      (hBox : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ x,η i t x∈Icc (0:ℝ) 1)
      (hS : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ x,‖x‖=Real.sqrt n→0<η i t x→x∈centralBand (1/8) 16 s (Q i).scale t)
      (hWeight : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |L.b i x|≤D)
      (hMul : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
        (∫ x,Y x^2*‖dη i t x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)),
      let E1 := fun i t=>ENNReal.ofReal (recoveryEtaCurrent Q L η dη i t)
      let E2 := fun i t=>ENNReal.ofReal (recoveryEtaChargeCost Q L η i t)
      let E3 := fun i t=>ENNReal.ofReal (recoveryEtaWindowCost A ρ dη i t)
      let E4 := fun i t=>ENNReal.ofReal (recoveryEtaCorrectedCost A ρ s L η i t)
      let E5 := fun i t=>ENNReal.ofReal (recoveryEtaStationaryCost s L η i t)
      recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (weakRemainderCost J A i t (r*t)))≤
      ENNReal.ofReal K*(ENNReal.ofReal (r^(49/100:ℝ))*
        (recoveryBracket L.indices L.weight L.T E1+recoveryBracket L.indices L.weight L.T E2+
          recoveryBracket L.indices L.weight L.T E3)+
        recoveryBracket L.indices L.weight L.T E4+
        ENNReal.ofReal L.T*recoveryBracket L.indices L.weight L.T E5) := by
  obtain ⟨K,hK,hRow⟩ := actual_recovery_M27_normalized_row hC hw hD
  refine ⟨K,hK,?_⟩
  intro n ρ A hn₂ hn p pair s ι Q L hρ hs η dη g hg J B hT₁ hT₀ r hr hηm hdηm hbSmooth hη hBox hS hWeight hMul E1 E2 E3 E4 E5
  have hm (i : ℕ) (hi : i∈L.indices) :=
    recovery_eta_cost_measurable Q L η dη i (hηm i hi) (hdηm i hi) (hbSmooth i hi)
  have hm1 (i : ℕ) (hi : i∈L.indices) : Measurable (E1 i) := (hm i hi).1.ennreal_ofReal
  have hm2 (i : ℕ) (hi : i∈L.indices) : Measurable (E2 i) := (hm i hi).2.1.ennreal_ofReal
  have hm3 (i : ℕ) (hi : i∈L.indices) : Measurable (E3 i) := (hm i hi).2.2.1.ennreal_ofReal
  have hm4 (i : ℕ) (hi : i∈L.indices) : Measurable (E4 i) := (hm i hi).2.2.2.1.ennreal_ofReal
  have hm5 (i : ℕ) (hi : i∈L.indices) : Measurable (E5 i) := (hm i hi).2.2.2.2.ennreal_ofReal
  let q := ENNReal.ofReal (r^(49/100:ℝ))
  let T := ENNReal.ofReal L.T
  have hq : 0≤r^(49/100:ℝ) := Real.rpow_nonneg hr.1.le _
  have h1 : recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (weakRemainderCost J A i t (r*t))) ≤
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal K*(q*(E1 i t+E2 i t+E3 i t)+E4 i t+T*E5 i t)) := by
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)] with t (ht : t∈Ioc 0 L.T)
    have hη' : Measurable (η i t) := (hηm i hi).comp (measurable_const.prodMk measurable_id)
    have hdη' : Measurable (dη i t) := (hdηm i hi).comp (measurable_const.prodMk measurable_id)
    have h := hRow hn₂ hn p pair (Q i) L hρ hs η hg J (B i hi) ht hT₁ hr (dη i t)
      (hη i hi t ht) hη' hdη' (hbSmooth i hi) (hBox i hi t ht) (hS i hi t ht) (hWeight i hi t ht)
      (hMul i hi t ht)
    let a := recoveryEtaCurrent Q L η dη i t
    let b := recoveryEtaChargeCost Q L η i t
    let c := recoveryEtaWindowCost A ρ dη i t
    let d := recoveryEtaCorrectedCost A ρ s L η i t
    let e := recoveryEtaStationaryCost s L η i t
    have ha : 0≤a := by
      apply integral_nonneg_of_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      exact div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) (((Q i).weight_bounded (B i hi).hs.le).1 x)
    have hb : 0≤b := Components.cost_nonneg (Q i) (B i hi).hs.le _
    have hc : 0≤c := by
      apply integral_nonneg_of_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      exact (pair.2.2.2 x hx).2.1.2.2.1 _
    have hd : 0≤d := integral_nonneg fun _=>mul_nonneg (inv_nonneg.mpr (B i hi).hs.le) (sq_nonneg _)
    have he : 0≤e := integral_nonneg fun _=>mul_nonneg (B i hi).hs.le (sq_nonneg _)
    have h' : weakRemainderCost J A i t (r*t)≤K*(r^(49/100:ℝ)*(a+b+c)+d+L.T*e) := by
      dsimp only [a,b,c,d,e,recoveryEtaCurrent,recoveryEtaChargeCost,recoveryEtaWindowCost,
        recoveryEtaCorrectedCost,recoveryEtaStationaryCost,recoveryEtaGradient]
      rw [show recoveryEtaGradient L η dη i t=(fun x=>L.b i x • dη i t x+η i t x • gradS (L.b i) x) from rfl]
      simpa only [hg] using h
    refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
    change ENNReal.ofReal (K*(r^(49/100:ℝ)*(a+b+c)+d+L.T*e))=
      ENNReal.ofReal K*(ENNReal.ofReal (r^(49/100:ℝ))*(ENNReal.ofReal a+ENNReal.ofReal b+ENNReal.ofReal c)+ENNReal.ofReal d+ENNReal.ofReal L.T*ENNReal.ofReal e)
    rw [ENNReal.ofReal_mul hK.le,ENNReal.ofReal_add (add_nonneg (mul_nonneg hq (add_nonneg (add_nonneg ha hb) hc)) hd) (mul_nonneg hT₀ he),
      ENNReal.ofReal_add (mul_nonneg hq (add_nonneg (add_nonneg ha hb) hc)) hd,ENNReal.ofReal_mul hq,
      ENNReal.ofReal_add (add_nonneg ha hb) hc,ENNReal.ofReal_add ha hb,ENNReal.ofReal_mul hT₀]
  refine h1.trans_eq ?_
  rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>q*(E1 i t+E2 i t+E3 i t)+E4 i t+T*E5 i t)
      (fun i hi=>(((((hm1 i hi).add (hm2 i hi)).add (hm3 i hi)).const_mul q).add (hm4 i hi)).add ((hm5 i hi).const_mul T)) _,
    recoveryBracket_add _ _ _ (F:=fun i t=>q*(E1 i t+E2 i t+E3 i t)+E4 i t) (G:=fun i t=>T*E5 i t)
      (fun i hi=>((((hm1 i hi).add (hm2 i hi)).add (hm3 i hi)).const_mul q).add (hm4 i hi)),
    recoveryBracket_add _ _ _ (F:=fun i t=>q*(E1 i t+E2 i t+E3 i t)) (G:=E4)
      (fun i hi=>(((hm1 i hi).add (hm2 i hi)).add (hm3 i hi)).const_mul q),
    recoveryBracket_const_mul _ _ _ (F:=fun i t=>E1 i t+E2 i t+E3 i t)
      (fun i hi=>((hm1 i hi).add (hm2 i hi)).add (hm3 i hi)) _,
    recoveryBracket_add _ _ _ (F:=fun i t=>E1 i t+E2 i t) (G:=E3) (fun i hi=>(hm1 i hi).add (hm2 i hi)),
    recoveryBracket_add _ _ _ (F:=E1) (G:=E2) hm1,recoveryBracket_const_mul _ _ _ hm5]


end YauGap.Recovery
