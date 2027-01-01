module

public import Gap.Recovery.ActualRecoveryM27EtaSource

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

set_option maxHeartbeats 2000000 in
/-- The exact one-cell physical M:27 estimate for the actual eta-local
charge, retaining uniform short time r. The only cutoff estimate is
the P:17 multiplier for its genuine weak gradient; its intrinsic
energy and the original local Hessian/gradient remain on the right. -/
theorem actual_recovery_M27_eta_bound
    (hn₂ : 2≤n) (Q : CommonPhysicalSources hn p pair s ι)
    {t T r C : ℝ} (B : Transport.Range Q (1/8) 16 T)
    (ht : t∈Ioc 0 T) (ht₁ : t≤1) (hr : r∈Ioc 0 1) (hC : 0≤C)
    (η f b : Amb n→ℝ) (dη : Amb n→Amb n)
    (hη : VolumeHOne η dη) (hηm : Measurable η) (hdηm : Measurable dη)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hBox : ∀ x,η x∈Icc (0:ℝ) 1)
    (hS : ∀ x,‖x‖=Real.sqrt n→0<η x→x∈centralBand (1/8) 16 s Q.scale t)
    {w D : ℝ} (hw : 0<w) (hD : 0≤D)
    (hWeight : ∀ᵐ x ∂weighted ρ,0<η x→w≤Q.weight x ∧ |b x|≤D)
    (hMul : ∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)) :
    ∃ hF : MemLp (fun x=>ρ x*(η x*b x)) 2 (round n),
      let g := η*b
      let dg x := b x • dη x+η x • gradS b x
      let Zb := correctedTensor ρ A s f b
      let S := {x|η x≠0}
      let U := closedRecoveryPrimitive hn (mul_pos hr.1 ht.1).le hF
      let Z x := roundH2Hess U x+normalChargeTensor ρ A g x-
        tensorRotationHeat hn (r*t).toNNReal (normalChargeTensor ρ A g) x
      let M := Components.traceConstant 16*s*r^(49/100:ℝ)
      let H := ((D^2/w)*(24*16*Real.exp 1935000)/(49/100))*s*r^(49/100:ℝ)
      (∫ x,hsSq (Z x) ∂round n)≤126*(
        2*M*(∫ x,currentFisher A dg Q.weight x ∂weighted ρ)+9*M*Components.cost Q g+
        3*(3*Real.sqrt 10+2*Real.sqrt (2*C))^2*(∫ x in S,hsSq (Zb x) ∂round n)+
        12*s^2*t*(∫ x in S,‖gradS f x‖^2 ∂round n)+
        (12*H/(1-Real.exp (-1)))*(∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ)) := by
  obtain ⟨hG,hg,hd,hF,⟨M0,hM0⟩,hSupp,hZero,hI,hdS,hdZ,hdI⟩ :=
    actual_recovery_eta_source Q B.hs η b dη hη hηm hdηm hb hBox hS hw hD hWeight
  refine ⟨hF,?_⟩
  intro g dg Zb S U Z M H
  let l := r*t
  have hl : 0<l := mul_pos hr.1 ht.1
  have hlt : l≤t := mul_le_of_le_one_left ht.1.le hr.2
  have hl₁ : l≤1 := hlt.trans ht₁
  have hMul' : ∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C*(∫ x,l⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) :=
    by intro Y hY; exact recovery_shorter_multiplier hl hlt hC hMul hY
  have hs := B.hs
  have hrp : 0<r := hr.1
  have hU₀ : 0≤H := by unfold H; positivity
  have hHeat := actual_recovery_M27_charge_heat Q B.hs ht.1 (B.time ht).1 hr.1 hr.2
    (B.time ht).2 hD hw b η hb hηm hS hWeight
  have hHeat' : ∀ᵐ x ∂round n, positiveHeatPrimitive n l
      (fun y=>ρ y*({y|0<η y}.indicator b y)^2) x≤ENNReal.ofReal H := by
    filter_upwards [hHeat] with x hx
    exact hx.trans_eq (by unfold H; congr 1; ring)
  have hE : Integrable (fun x=>⟪A x (dη x),dη x⟫_ℝ) (weighted ρ) :=
    weak_stress_energy_integrable pair ((hη.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le)
  let E := ∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ
  let Dz := ∫ x in S,hsSq (Zb x) ∂round n
  let Df := ∫ x in S,‖gradS f x‖^2 ∂round n
  let p1 := (3*Real.sqrt 10+2*Real.sqrt (2*C))*Real.sqrt Dz
  let p2 := 2*s*Real.sqrt l*Real.sqrt Df
  let p3 := Real.sqrt (2*E)*Real.sqrt (2*H/(1-Real.exp (-1)))
  let F := roundWeakCurl hn (weakNormalChargeTensor hn pair hG) hl hl₁
  have hFdual : ‖F‖≤p1+p2+p3 := recovery_actual_curl_dual_norm hn pair hG hl hl₁
    (by unfold p1 p2 p3; positivity : 0≤p1+p2+p3)
    (fun Y hY hTan=>actual_recovery_M27_local_curl_bound hn₂ p pair B.hs f b η dη hf hb hη hηm
      (ae_of_all _ hBox) hl hl₁ hC hU₀ hMul' hE hHeat' hY hTan)
  have hd0 : 0≤Dz := integral_nonneg fun _=>sq_nonneg _
  have hf0 : 0≤Df := integral_nonneg fun _=>sq_nonneg _
  have he0 : 0≤E := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact (pair.2.2.2 x hx).2.1.2.2.1 _
  have hβ : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hP1 : p1^2=(3*Real.sqrt 10+2*Real.sqrt (2*C))^2*Dz := by
    unfold p1; rw [mul_pow,Real.sq_sqrt hd0]
  have hP2 : p2^2≤4*s^2*t*Df := by
    unfold p2
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hf0]
    have hh := mul_le_mul_of_nonneg_right hlt (show 0≤4*s^2*Df by positivity)
    nlinarith only [hh]
  have hP3 : p3^2=4*H/(1-Real.exp (-1))*E := by
    unfold p3
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) he0),
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hU₀) hβ.le)]
    ring
  have hF2 := pow_le_pow_left₀ (norm_nonneg _) hFdual 2
  have hF3 : ‖F‖^2≤3*(p1^2+p2^2+p3^2) := by
    nlinarith only [hF2,sq_nonneg (p1-p2),sq_nonneg (p1-p3),sq_nonneg (p2-p3)]
  rw [hP1,hP3] at hF3
  have hF4 : ‖F‖^2≤3*(3*Real.sqrt 10+2*Real.sqrt (2*C))^2*Dz+12*s^2*t*Df+
      12*H/(1-Real.exp (-1))*E := by
    refine hF3.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hP2) le_rfl)
      (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
    ring
  have hR := actual_recovery_M27_supported_remainder hn₂ Q B ht hr hl₁ hg hd hG hF hM0
    hSupp hZero hI hdS hdZ hdI
  change (∫ x,hsSq (Z x) ∂round n)≤126*(2*M*(∫ x,currentFisher A dg Q.weight x ∂weighted ρ)+
      9*M*Components.cost Q g+‖F‖^2) at hR
  refine hR.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change 2*M*(∫ x,currentFisher A dg Q.weight x ∂weighted ρ)+9*M*Components.cost Q g+‖F‖^2≤_
  linarith only [hF4]

end YauGap.Recovery
