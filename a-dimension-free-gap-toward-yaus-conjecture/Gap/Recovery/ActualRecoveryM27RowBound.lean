module

public import Gap.Recovery.ActualRecoveryM27EtaBound
public import Gap.Recovery.WeakRecoveryTensorCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

set_option maxHeartbeats 2000000 in
/-- Exact original M:27 cost of any actual weak detector jet of the
localized eta charge, already in normalized s^{-1} units. The common
constant is independent of all dimensions, rows and shorter fractions. -/
theorem actual_recovery_M27_normalized_row {C w D : ℝ}
    (hC : 0≤C) (hw : 0<w) (hD : 0≤D) :
    ∃ K>0, ∀ {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
      (hn₂ : 2≤n) (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p pair s ι)
      (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
      (η : ℕ→ℝ→Amb n→ℝ) {g : ℕ→ℝ→Amb n→ℝ}
      (hg : ∀ i t,g i t=η i t*L.b i) (J : L.WeakRecoveryJets hn g)
      {i : ℕ} {t r : ℝ} (B : Transport.Range Q (1/8) 16 L.T)
      (ht : t∈Ioc 0 L.T) (hT₁ : L.T≤1) (hr : r∈Ioc 0 1)
      (dη : Amb n→Amb n)
      (hη : VolumeHOne (η i t) dη) (hηm : Measurable (η i t)) (hdηm : Measurable dη)
      (hbSmooth : ContDiff ℝ ∞ (L.b i))
      (hBox : ∀ x,η i t x∈Icc (0:ℝ) 1)
      (hS : ∀ x,‖x‖=Real.sqrt n→0<η i t x→x∈centralBand (1/8) 16 s Q.scale t)
      (hWeight : ∀ᵐ x ∂weighted ρ,0<η i t x→w≤Q.weight x ∧ |L.b i x|≤D)
      (hMul : ∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
        (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)),
      let dg x := L.b i x • dη x+η i t x • gradS (L.b i) x
      let Zb := correctedTensor ρ A s (L.f i) (L.b i)
      let S := {x|0<η i t x}
      weakRemainderCost J A i t (r*t)≤K*(r^(49/100:ℝ)*(
        (∫ x,currentFisher A dg Q.weight x ∂weighted ρ)+Components.cost Q (g i t)+
        (∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ))+
        (∫ x in S,s⁻¹*hsSq (Zb x) ∂round n)+
        L.T*(∫ x in S,s*‖gradS (L.f i) x‖^2 ∂round n)) := by
  let a := 2*Components.traceConstant 16
  let b := 9*Components.traceConstant 16
  let c := 3*(3*Real.sqrt 10+2*Real.sqrt (2*C))^2
  let d : ℝ := 12
  let e := 12*((D^2/w)*(24*16*Real.exp 1935000)/(49/100))/(1-Real.exp (-1))
  let U := a+b+c+d+e
  have hTrace := Components.traceConstant_nonneg (by norm_num : (0:ℝ)≤16)
  have hβ : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  have hc : 0≤c := by unfold c; positivity
  have hd : 0≤d := by unfold d; norm_num
  have he : 0≤e := by unfold e; positivity
  have hU : 0<U := by unfold U d; linarith only [ha,hb,hc,he]
  refine ⟨126*U,by positivity,?_⟩
  intro n ρ A hn₂ hn p pair s ι Q L hρ hs η g hg J i t r B ht hT₁ hr dη hη hηm hdηm hbSmooth hBox hS hWeight hMul dg Zb S
  have ht₁ := ht.2.trans hT₁
  obtain ⟨hF,hCost⟩ := actual_recovery_M27_eta_bound hn₂ Q B ht ht₁ hr hC (η i t) (L.f i) (L.b i)
    dη hη hηm hdηm (L.f_smooth i) hbSmooth hBox hS hw hD hWeight hMul
  let l := r*t
  have hl : 0<l := mul_pos hr.1 ht.1
  let P := normalChargeTensor ρ A (g i t)
  let hF' : MemLp (fun x=>ρ x*g i t x) 2 (round n) := by
    rw [hg]; exact hF
  let V := closedRecoveryPrimitive hn hl.le hF'
  let Z x := roundH2Hess V x+P x-tensorRotationHeat hn l.toNNReal P x
  have hRepr : weakRemainderTensor J A i t l=ᵐ[round n] Z := by
    have h := weakRemainderTensor_ae_repr J A i t hl.le
    have hUeq : closedRecoveryPrimitive hn hl.le (J.source i t)=V := by
      unfold V
      subst ρ
      rfl
    filter_upwards [h] with x hx
    rw [hx,hUeq,hρ]
  have hMass : weakRemainderCost J A i t l=s⁻¹*(∫ x,hsSq (Z x) ∂round n) := by
    unfold weakRemainderCost
    rw [hs,integral_congr_ae (hRepr.mono fun x hx=>congrArg hsSq hx)]
  have hVeq : V=closedRecoveryPrimitive hn hl.le hF := by
    unfold V
    simp only [hg]
  have hSet : {x|η i t x≠0}=S := by
    ext x
    exact ⟨fun h=>lt_of_le_of_ne (hBox x).1 (Ne.symm h),fun h=>h.ne'⟩
  let E1 := ∫ x,currentFisher A dg Q.weight x ∂weighted ρ
  let E2 := Components.cost Q (g i t)
  let E3 := ∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ
  let E4 := ∫ x in S,s⁻¹*hsSq (Zb x) ∂round n
  let E5 := ∫ x in S,s*‖gradS (L.f i) x‖^2 ∂round n
  let q := r^(49/100:ℝ)
  have hq : 0≤q := Real.rpow_nonneg hr.1.le _
  have h1 : 0≤E1 := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) ((Q.weight_bounded B.hs.le).1 x)
  have h2 : 0≤E2 := Components.cost_nonneg Q B.hs.le _
  have h3 : 0≤E3 := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact (pair.2.2.2 x hx).2.1.2.2.1 _
  have h4 : 0≤E4 := integral_nonneg fun _=>mul_nonneg (inv_nonneg.mpr B.hs.le) (sq_nonneg _)
  have h5 : 0≤E5 := integral_nonneg fun _=>mul_nonneg B.hs.le (sq_nonneg _)
  have hMain : (∫ x,hsSq (Z x) ∂round n)≤126*(a*s*q*E1+b*s*q*E2+
      c*(∫ x in S,hsSq (Zb x) ∂round n)+d*s^2*t*(∫ x in S,‖gradS (L.f i) x‖^2 ∂round n)+e*s*q*E3) := by
    unfold Z
    rw [hVeq]
    simp only [P,hg]
    change (∫ x,hsSq (roundH2Hess (closedRecoveryPrimitive hn hl.le hF) x+
      normalChargeTensor ρ A (η i t*L.b i) x-tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A (η i t*L.b i)) x) ∂round n)≤_
    dsimp only at hCost
    rw [hSet] at hCost
    refine hCost.trans_eq ?_
    unfold E1 E2 E3 a b c d e q Zb
    simp only [hg]
    ring
  have hScale : s⁻¹*(126*(a*s*q*E1+b*s*q*E2+c*(∫ x in S,hsSq (Zb x) ∂round n)+
      d*s^2*t*(∫ x in S,‖gradS (L.f i) x‖^2 ∂round n)+e*s*q*E3))=
      126*(a*(q*E1)+b*(q*E2)+c*E4+d*t*E5+e*(q*E3)) := by
    unfold E4 E5
    rw [integral_const_mul,integral_const_mul]
    have hsn := B.hs.ne'
    field_simp
  rw [hMass]
  refine (mul_le_mul_of_nonneg_left hMain (inv_nonneg.mpr B.hs.le)).trans ?_
  rw [hScale]
  have haU : a≤U := by unfold U; linarith only [hb,hc,hd,he]
  have hbU : b≤U := by unfold U; linarith only [ha,hc,hd,he]
  have hcU : c≤U := by unfold U; linarith only [ha,hb,hd,he]
  have hdU : d≤U := by unfold U; linarith only [ha,hb,hc,he]
  have heU : e≤U := by unfold U; linarith only [ha,hb,hc,hd]
  have htU : d*t*E5≤U*L.T*E5 := mul_le_mul_of_nonneg_right
    (mul_le_mul hdU ht.2 ht.1.le hU.le) h5
  have hh := add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right haU (mul_nonneg hq h1)) (mul_le_mul_of_nonneg_right hbU (mul_nonneg hq h2)))
    (mul_le_mul_of_nonneg_right hcU h4)) htU) (mul_le_mul_of_nonneg_right heU (mul_nonneg hq h3))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq ?_
  change _=126*U*(q*(E1+E2+E3)+E4+L.T*E5)
  ring

end YauGap.Recovery
