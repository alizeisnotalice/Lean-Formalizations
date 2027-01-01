module

public import Gap.Angular.CommonW16ProfilePairing
public import Gap.Geometry.CommonW16ProfileCost

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

def commonW16RootCost (Q : CommonPhysicalSources hn p h s ι)
    (c C : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in centralBand c C s Q.scale t,commonCutoffRootCost Q (commonProfileDerivative Q f t) x ∂weighted ρ

def commonW16ProfileBound (Q : CommonPhysicalSources hn p h s ι) (c C T : ℝ)
    (D₃ D : ι → ℝ) (D₁ : ℝ) (y : ι → RoundDomain n) (E : ℝ) : ℝ :=
  let K₃ := 2*commonBandLength c C*(1+C)*
    (∑ i ∈ Q.indices,Real.sqrt (Q.c i)*Real.sqrt (D₃ i)*Real.sqrt (commonComponentGlobalCurlBudget Q T y i))^2+
    8*Components.traceConstant C*s*E
  let J := 2*commonBandLength c C*
    (∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ))+2*E
  let K₁ := 2*Components.traceConstant C*s*J
  let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
    s*(∫ x,(Q.component i).weight x ∂weighted ρ)
  let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
    s*(∫ x,Q.weight x ∂weighted ρ)
  Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
    D₁*Real.sqrt K₁*Real.sqrt L₁

private theorem exists_common_W16_scalar_plateau {c ci Ci C : ℝ}
    (hci : c < ci) (hCC : Ci < C) (hii : ci ≤ Ci) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, |φ r| ≤ 1) ∧
      (∀ r ∉ Icc c C, φ r = 0) ∧ (∀ r ∈ Icc ci Ci, φ r = 1) ∧
      ∃ L ≥ 0, ∀ r, |deriv φ r| ≤ L := by
  let φ r := risingCutoff c ci r*risingCutoff (-C) (-Ci) (-r)
  have hφ : ContDiff ℝ ∞ φ := (risingCutoff_smooth _ _).mul ((risingCutoff_smooth _ _).comp contDiff_id.neg)
  have hB (r : ℝ) : |φ r| ≤ 1 := by
    unfold φ
    rw [abs_of_nonneg (mul_nonneg (risingCutoff_nonneg _ _ _) (risingCutoff_nonneg _ _ _))]
    exact (mul_le_of_le_one_left (risingCutoff_nonneg _ _ _) (risingCutoff_le_one _ _ _)).trans
      (risingCutoff_le_one _ _ _)
  have hS (r : ℝ) (hr : r ∉ Icc c C) : φ r = 0 := by
    unfold φ
    by_cases hl : r ≤ c
    · rw [risingCutoff_zero hci hl,zero_mul]
    · have hR : C ≤ r := le_of_not_ge fun hx ↦ hr ⟨(lt_of_not_ge hl).le,hx⟩
      rw [risingCutoff_zero (neg_lt_neg hCC) (neg_le_neg hR),mul_zero]
  have hO (r : ℝ) (hr : r ∈ Icc ci Ci) : φ r = 1 := by
    unfold φ
    rw [risingCutoff_one hci hr.1,risingCutoff_one (neg_lt_neg hCC) (neg_le_neg hr.2),one_mul]
  have hφC := HasCompactSupport.intro (isCompact_Icc (a := c) (b := C)) hS
  have hφD : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (show 1+1 ≤ ∞ by simp)).deriv'
  exact ⟨φ,hφ,hB,hS,hO,exists_abs_bound_of_compact_support hφD.continuous hφC.deriv⟩

set_option maxHeartbeats 2800000 in
/-- W16 for the actual common cumulative profile, with the entire central
trajectory and both retained high sources derived from the physical data. -/
theorem actual_common_profile_W16_uniform_shapes.{u}
    {c C a b : ℝ} (hc : 0 < c) (hca : c < a/4) (hab : a ≤ b) (hbC : 96*b < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hfD : ∀ r, |deriv f r| ≤ Lf) :
    ∃ (D₃ D : ℝ → ℝ → ℝ → ℝ) (D₁ : ℝ), 0 < D₁ ∧
      ∀ {ι : Type u} (I : Finset ι) (ε B₀ M₀ : ι → ℝ)
        (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
        (hb : ∀ i ∈ I, 0 < B₀ i) (hM : ∀ i ∈ I, 0 ≤ M₀ i),
      let D₃' i := D₃ (ε i) (B₀ i) (M₀ i)
      let D' i := D (ε i) (B₀ i) (M₀ i)
      (∀ i ∈ I, 0 ≤ D₃' i) ∧ (∀ i ∈ I, 0 < D' i) ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s T : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (B : Transport.Range Q c C T) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = B₀ i ∧ (Q.component i).M = M₀ i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      T ≤ 1 → 4*T^(11/12:ℝ) ≤ Q.U → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let ν := volume.restrict (Iic (Real.log T))
      let μ := volume.restrict (Ioi (1:ℝ))
      let E := ∫ t,commonW16RootCost Q c C f t ∂logTime T
      ∃ F₃ F₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry F₃) ∧ Measurable (Function.uncurry F₁) ∧
        (∀ (r : ℝ) (_hr : Real.exp r ≤ T),
          ∃ hG : VolumeHOne (Q.weight*commonProfileMask Q f (Real.exp r)) (commonProfileJet Q f (Real.exp r)),
          ∃ hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x))
            (commonRetainedJet Q (Real.exp r)),
          ∀ z,
            let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
            F₃ z r = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
              (angularCurlSource h (volumeHOneAngularJet hV)) ∧
            F₁ z r = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
              (angularCurrentSource h (volumeHOneAngularJet hV))) ∧
        let Z (z : ℝ×ℝ) := (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)
        let G r := |∫ z,(96/z^97)*F₃ z r ∂μ|+|∫ z,(96/z^97)*F₁ z r ∂μ|
        let K := commonW16ProfileBound Q c C T D₃' D' D₁ y E
        Integrable (commonW16RootCost Q c C f) (logTime T) ∧
        Integrable Z (μ.prod ν) ∧ (∫ z,Z z ∂μ.prod ν) ≤ K ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K := by
  have ha : 0 < a := by linarith only [hc,hca]
  have hb₀ := ha.trans_le hab
  let ci := (c+a/4)/2
  let Ci := (96*b+C)/2
  have hci : c < ci := by dsimp only [ci]; linarith only [hca]
  have hia : ci ≤ a/4 := by dsimp only [ci]; linarith only [hca]
  have hCi : Ci < C := by dsimp only [Ci]; linarith only [hbC]
  have hib : 96*b ≤ Ci := by dsimp only [Ci]; linarith only [hbC]
  have hia' : ci < a/4 := by dsimp only [ci]; linarith only [hca]
  have hib' : 96*b < Ci := by dsimp only [Ci]; linarith only [hbC]
  obtain ⟨φ,hφ,hφB,hφS,hφI,L,hL,hφD⟩ := exists_common_W16_scalar_plateau hia' hib'
    (show a/4 ≤ 96*b by linarith only [hab,hb₀])
  let D₃ (ε b₀ M₀ : ℝ) := if hs : (0 < ε ∧ ε ≤ 1 ∧ 0 < b₀ ∧ 0 ≤ M₀) then
    (actual_common_primitive_component_curl_uniform.{u} hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      hc hci hCi ha hab hia hib hφ hφB hφS hφI hL hφD hf hfC hF hSupp hfD).choose
    else 0
  let D (ε b₀ M₀ : ℝ) := commonW16CurlShape.{u} ε b₀ M₀ (Components.radius c C)
  let D₁ := commonW16VectorShape.{u} (Components.radius c C)
  have hR₀ : 0 ≤ Components.radius c C := le_max_of_le_left (abs_nonneg _)
  have hD₁ : 0 < D₁ := by
    change 0 < commonW16VectorShape.{u} (Components.radius c C)
    rw [commonW16VectorShape,dite_eq_left hR₀]
    exact (actual_common_vector_W16.{u} hR₀).choose_spec.1
  refine ⟨D₃,D,D₁,hD₁,?_⟩
  intro ι I ε B₀ M₀ hε hε₁ hb hM D₃' D'
  have hD₃ (i : ι) (hi : i ∈ I) : 0 ≤ D₃' i := by
    change 0 ≤ D₃ (ε i) (B₀ i) (M₀ i)
    dsimp only [D₃]
    rw [dite_eq_left ⟨hε i hi,hε₁ i hi,hb i hi,hM i hi⟩]
    exact (actual_common_primitive_component_curl_uniform.{u} (hε i hi) (hε₁ i hi) (hb i hi) (hM i hi)
      hc hci hCi ha hab hia hib hφ hφB hφS hφI hL hφD hf hfC hF hSupp hfD).choose_spec.1
  obtain ⟨hD,_,hW16⟩ := actual_common_W16_with_shape_constants I ε B₀ M₀ c C hε hε₁ hb hM
  refine ⟨hD₃,hD,?_⟩
  intro n hn hn₂ ρ A p h s T Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort ν μ E
  have hComp (t : ℝ) (ht : t ∈ Ioc 0 T) (i : ι) (hi : i ∈ Q.indices) (U : SmoothRankThreeFields n) :
      |∫ x,f (scalePrimitive Q.scale t x/s)*normalTensorSobolevPair ρ (Q.component i).weight A
        (obstacleWeightedGrad (Q.component i).b p (Q.component i).u) U.val x ∂round n| ≤
          Real.sqrt (D₃' i*(1+C)/Q.c i*commonComponentBandCurlBudget Q c C y i t)*‖rankThreeSobolevJet n t U‖ := by
    have hi' : i ∈ I := hI ▸ hi
    obtain ⟨he,hb₁,hM₁⟩ := hShape i hi
    have hLocal := (actual_common_primitive_component_curl_uniform.{u}
      (hε i hi') (hε₁ i hi') (hb i hi') (hM i hi') hc hci hCi ha hab hia hib hφ hφB hφS hφI hL hφD
      hf hfC hF hSupp hfD).choose_spec.2 hn hn₂ Q B hi (hCoeff i hi) he hb₁ hM₁
      (hq₀ i hi) (hXq i hi) (y i) ht (ht.2.trans hT₁) U
    have hshape : 0 < ε i ∧ ε i ≤ 1 ∧ 0 < B₀ i ∧ 0 ≤ M₀ i :=
      ⟨hε i hi',hε₁ i hi',hb i hi',hM i hi'⟩
    simpa only [D₃',D₃,dite_eq_left hshape,commonComponentBandCurlBudget] using hLocal
  obtain ⟨g,d,hG,hgm,hdm,hSuppG,hRep,hMcost,hJcost,hZcost⟩ :=
    actual_common_primitive_curl_with_coefficients B hT₁ ha hab hca.le hbC.le hf hfC hF hSupp hLf hfD
      y D₃' (fun i hi ↦ hD₃ i (hI ▸ hi)) hY hComp
  let J t := ∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ
  let E' := ∫ t,∫ x in centralBand c C s Q.scale t,
    commonCutoffRootCost Q (fun x ↦ deriv f (scalePrimitive Q.scale t x/s) •
      (s⁻¹ • scalePrimitiveGradient Q.scale t x)) x ∂weighted ρ ∂logTime T
  have hdH (t : ℝ) : (fun x ↦ deriv f (scalePrimitive Q.scale t x/s) •
      (s⁻¹ • scalePrimitiveGradient Q.scale t x)) = commonProfileDerivative Q f t := by
    funext x
    simp only [commonProfileDerivative,smul_smul,div_eq_mul_inv]
  have hEE : E' = E := by simp only [E',E,hdH,commonW16RootCost]
  have hME : Integrable (commonW16RootCost Q c C f) (logTime T) :=
    hMcost.congr (ae_of_all _ fun t ↦ by dsimp only [commonW16RootCost]; rw [hdH t])
  have hCut (t : ℝ) {x : Amb n} (hx : x ∉ centralBand c C s Q.scale t) :
      x ∉ centralBand (a/4) (96*b) s Q.scale t := by
    intro hm
    apply hx
    exact ⟨(mul_le_mul_of_nonneg_right hca.le B.hs.le).trans hm.1,
      hm.2.trans (mul_le_mul_of_nonneg_right hbC.le B.hs.le)⟩
  have hgS (t : ℝ) (_ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → g t x = 0 :=
    ae_of_all _ fun x hx ↦ (hSuppG t x (hCut t hx)).1
  have hdS (t : ℝ) (_ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0 :=
    ae_of_all _ fun x hx ↦ (hSuppG t x (hCut t hx)).2
  have hJD (t : ℝ) (ht : t ∈ Ioc 0 T) :
      RankOne.DualBound t (fun x ↦ ρ x • A x (d t x)) (Real.sqrt (Components.traceConstant C*s*J t)) := by
    simpa only [one_mul,Real.one_rpow,mul_one,J] using hJcost.2.2 t ht 1 (by norm_num)
  let K₃ := 2*commonBandLength c C*(1+C)*
    (∑ i ∈ Q.indices,Real.sqrt (Q.c i)*Real.sqrt (D₃' i)*Real.sqrt (commonComponentGlobalCurlBudget Q T y i))^2+
    8*Components.traceConstant C*s*E'
  obtain ⟨F₃,F₁,hF₃,hF₁,hFPair,hFI,hFB,hGI,hGB⟩ :=
    hW16 hn hn₂ Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort
      g d hG hgm hdm hgS hdS K₃
      (by simpa only [K₃,E',Real.one_rpow,mul_one] using hZcost 1 (by norm_num)) hJcost.1 hJD
  have hSet : {r : ℝ | Real.exp r ≤ T} = Iic (Real.log T) := by
    ext r
    exact (Real.le_log_iff_exp_le B.hT).symm
  refine ⟨F₃,F₁,hF₃,hF₁,?_,hME,?_,?_,?_,?_⟩
  · intro r hr
    have ht : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
    obtain ⟨hV,hP⟩ := hFPair r hr
    have hdRep : d (Real.exp r) =ᵐ[weighted ρ] commonProfileJet Q f (Real.exp r) := by
      change d (Real.exp r) =ᵐ[weighted ρ] _
      filter_upwards [(hRep _ ht).2] with x hx
      exact hx.trans (congrArg (fun a ↦ commonProfileMask Q f (Real.exp r) x •
        Transport.commonGradient Q x+Q.weight x • a x) (hdH _))
    exact common_W16_profile_pairing Q (hG _ ht) (hRep _ ht).1 hdRep hV hP
  · simpa only [hSet] using hFI
  · have hCoef : 0 ≤ 2*Components.traceConstant C*s := by
      have := Components.traceConstant_nonneg (hc.le.trans B.hcc)
      have := B.hs
      positivity
    have hK₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJcost.2.1 hCoef)
    have hL₁ (L : ℝ) : D₁*Real.sqrt (2*Components.traceConstant C*s*(∫ t,J t ∂logTime T))*Real.sqrt L ≤
        D₁*Real.sqrt (2*Components.traceConstant C*s*(2*commonBandLength c C*
          (∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ))+2*E'))*Real.sqrt L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₁ hD₁.le) (Real.sqrt_nonneg L)
    have he := hFB.trans (add_le_add_right (hL₁ _) _)
    simpa only [K₃,hSet,ν,hEE,commonW16ProfileBound] using he
  · simpa only [hSet] using hGI
  · have hCoef : 0 ≤ 2*Components.traceConstant C*s := by
      have := Components.traceConstant_nonneg (hc.le.trans B.hcc)
      have := B.hs
      positivity
    have hK₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJcost.2.1 hCoef)
    have hL₁ (L : ℝ) : D₁*Real.sqrt (2*Components.traceConstant C*s*(∫ t,J t ∂logTime T))*Real.sqrt L ≤
        D₁*Real.sqrt (2*Components.traceConstant C*s*(2*commonBandLength c C*
          (∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ))+2*E'))*Real.sqrt L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₁ hD₁.le) (Real.sqrt_nonneg L)
    have he := hGB.trans (add_le_add_right (hL₁ _) _)
    simpa only [K₃,hSet,ν,hEE,commonW16ProfileBound] using he


set_option maxHeartbeats 2800000 in
/-- W16 for the actual common cumulative profile, with the entire central
trajectory and both retained high sources derived from the physical data. -/
theorem actual_common_profile_W16 (I : Finset ι) (ε B₀ M₀ : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < B₀ i) (hM : ∀ i ∈ I, 0 ≤ M₀ i)
    {c C a b : ℝ} (hc : 0 < c) (hca : c < a/4) (hab : a ≤ b) (hbC : 96*b < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hfD : ∀ r, |deriv f r| ≤ Lf) :
    ∃ (D₃ D : ι → ℝ) (D₁ : ℝ), (∀ i ∈ I, 0 ≤ D₃ i) ∧ (∀ i ∈ I, 0 < D i) ∧ 0 < D₁ ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s T : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (B : Transport.Range Q c C T) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = B₀ i ∧ (Q.component i).M = M₀ i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      T ≤ 1 → 4*T^(11/12:ℝ) ≤ Q.U → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let ν := volume.restrict (Iic (Real.log T))
      let μ := volume.restrict (Ioi (1:ℝ))
      let E := ∫ t,commonW16RootCost Q c C f t ∂logTime T
      ∃ F₃ F₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry F₃) ∧ Measurable (Function.uncurry F₁) ∧
        (∀ (r : ℝ) (_hr : Real.exp r ≤ T),
          ∃ hG : VolumeHOne (Q.weight*commonProfileMask Q f (Real.exp r)) (commonProfileJet Q f (Real.exp r)),
          ∃ hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x))
            (commonRetainedJet Q (Real.exp r)),
          ∀ z,
            let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
            F₃ z r = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
              (angularCurlSource h (volumeHOneAngularJet hV)) ∧
            F₁ z r = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
              (angularCurrentSource h (volumeHOneAngularJet hV))) ∧
        let Z (z : ℝ×ℝ) := (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)
        let G r := |∫ z,(96/z^97)*F₃ z r ∂μ|+|∫ z,(96/z^97)*F₁ z r ∂μ|
        let K := commonW16ProfileBound Q c C T D₃ D D₁ y E
        Integrable (commonW16RootCost Q c C f) (logTime T) ∧
        Integrable Z (μ.prod ν) ∧ (∫ z,Z z ∂μ.prod ν) ≤ K ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K := by
  obtain ⟨D₃,D,D₁,hD₁,hData⟩ := actual_common_profile_W16_uniform_shapes
    hc hca hab hbC hf hfC hF hSupp hLf hfD
  obtain ⟨hD₃,hD,hProof⟩ := hData I ε B₀ M₀ hε hε₁ hb hM
  exact ⟨_,_,D₁,hD₃,hD,hD₁,hProof⟩

end YauGap.Geometry
