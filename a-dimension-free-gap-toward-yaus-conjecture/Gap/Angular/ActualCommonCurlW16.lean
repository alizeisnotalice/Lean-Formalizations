module

public import Gap.Angular.ActualCommonVectorW16
public import Gap.Angular.CommonHighCurlSum
public import Gap.Angular.CommonMellinPositiveSum

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

/-- The bound for a single retained component is chosen using only
its fixed shape and the receiving log radius. -/
def commonW16CurlShape.{u} (ε b M B₀ : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε ≤ 1 ∧ 0 < b ∧ 0 ≤ M ∧ 0 ≤ B₀ then
    (actual_common_component_W16.{u} h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 1

/-- The common current uses only the receiving log radius. -/
def commonW16VectorShape.{u} (B₀ : ℝ) : ℝ :=
  if h : 0 ≤ B₀ then (actual_common_vector_W16.{u} h).choose else 1

set_option maxHeartbeats 2200000 in
/-- Absolute time/Pareto control for the actual full common curl endpoint.
The component constants precede the positive coefficients and the sphere. -/
theorem actual_common_curl_W16_with_shape_constants.{u} {ι : Type u} (I : Finset ι) (ε b M : ι → ℝ) {B₀ : ℝ}
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i) (hB₀ : 0 ≤ B₀) :
    let D i := commonW16CurlShape.{u} (ε i) (b i) (M i) B₀
    (∀ i ∈ I, 0 < D i) ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = b i ∧ (Q.component i).M = M i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U → 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let v := Q.scale
      let W := Q.weight
      let dW := Transport.commonGradient Q
      let S := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict S
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r ∈ S, RankThreeDistributionSupported (Z r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ max B₀ (Real.log 2)}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
        (∀ r ∈ S, ∃ hV : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∀ {G : Amb n → ℝ} {dG : Amb n → Amb n} (hG : VolumeHOne G dG),
          (∀ U : SmoothRankThreeFields n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
            ∫ x,normalTensorSobolevPair ρ G A dG U.val x ∂round n) →
          ∀ z, F z r = angularRankThreePair (rotationTimeMixture hn 0 (singleMellinCap r z))
            (angularCurlSource h (volumeHOneAngularJet hG))
            (angularCurlSource h (volumeHOneAngularJet hV))) ∧
        let μ := volume.restrict (Ioi (1:ℝ))
        let K i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i +
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let B := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*
          (∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (K i))
        Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) ∧
        (∫ z : ℝ×ℝ,(96/z.1^97)*|F z.1 z.2| ∂μ.prod ν) ≤ B := by
  classical
  intro D
  have hData (i : ι) (hi : i ∈ I) :=
    (actual_common_component_W16.{u} (hε i hi) (hε₁ i hi) (hb i hi) (hM i hi) hB₀).choose_spec
  have hDE (i : ι) (hi : i ∈ I) : D i =
      (actual_common_component_W16.{u} (hε i hi) (hε₁ i hi) (hb i hi) (hM i hi) hB₀).choose := by
    change commonW16CurlShape.{u} (ε i) (b i) (M i) B₀ = _
    rw [commonW16CurlShape,dite_eq_left ⟨hε i hi,hε₁ i hi,hb i hi,hM i hi,hB₀⟩]
  have hD (i : ι) (hi : i ∈ I) : 0 < D i := hDE i hi ▸ (hData i hi).1
  refine ⟨hD,?_⟩
  intro n hn hn₂ ρ A p h s Q hs hI hCoeff hShape hq₀ hXq y hY T hT hT₁ hTU hTime hShort
    v W dW S ν H dH Z hZm hZS hZn
  let μ := volume.restrict (Ioi (1:ℝ))
  let K i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i +
    s*(∫ x,(Q.component i).weight x ∂weighted ρ)
  let R := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)
  let B (i : ↥Q.indices) := D i*(Real.sqrt (Q.c i))⁻¹*R*Real.sqrt (K i)
  have hComp (i : ↥Q.indices) :=
    (hData i (show (i : ι) ∈ I from hI ▸ i.2)).2 hn hn₂ Q hs i.2 (hCoeff i i.2)
      (hShape i i.2).1 (hShape i i.2).2.1 (hShape i i.2).2.2 (hq₀ i i.2) (hXq i i.2)
      (y i) (hY i i.2) hT hT₁ hTU hTime hShort Z hZm hZS hZn
  dsimp only at hComp
  choose f hf hVcomp hfI hfB hfAverage using hComp
  let F z r := ∑ i ∈ Q.indices.attach,Q.c i*f i z r
  have hFi (i : ↥Q.indices) : (∫ z : ℝ×ℝ,(96/z.1^97)*|f i z.1 z.2| ∂μ.prod ν) ≤ B i := by
    have hi : (i : ι) ∈ I := hI ▸ i.2
    simpa only [B,hDE i hi,R,K,commonComponentGlobalCurlBudget] using hfB i
  obtain ⟨hFm,hFI,hFB⟩ := common_mellin_positive_sum Q.indices.attach (fun i ↦ Q.c i) ν
    (fun i _ ↦ (Q.positive i i.2).le) (fun i _ ↦ hf i) B (fun i _ ↦ hfI i) (fun i _ ↦ hFi i)
  refine ⟨F,hFm,?_,hFI,?_⟩
  · intro r hr
    let V i := (hVcomp i r hr).choose
    let M₁ := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
    have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun i hi ↦ mul_nonneg (Q.positive i hi).le
      (pow_nonneg (Q.component i).M_nonneg _)
    have hW := actual_common_weight_HOne Q hs.le
    have hWB : ∀ᵐ x ∂round n, |W x| ≤ M₁ := (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
      ((Q.weight_bounded hs.le).2.2.mono fun x hx ↦ by
        rwa [abs_of_nonneg ((Q.weight_bounded hs.le).1 x)])
    have htr : 2*Real.exp r ≤ Q.U := by linarith only [show Real.exp r ≤ T from hr,hTU]
    obtain ⟨L,hL⟩ := smoothTransition_lipschitz
    have hHr : VolumeHOne (H r) (dH r) :=
      (actual_common_high_cutoff_bounded_jet Q hs (Real.exp_pos r) htr hL).1
    have hHB : ∀ᵐ x ∂round n, |H r x| ≤ 1 := ae_of_all _ fun x ↦ by
      have hh := sharpHighScalarCutoff_mem_Icc (s/(Real.exp r)^18) (v (Real.exp r) x)
      change |1-sharpHighScalarCutoff (s/(Real.exp r)^18) (v (Real.exp r) x)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]
      exact sub_le_self _ hh.1
    have hVH : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x) :=
      volumeHOne_mul_bounded hW hHr hM₁ zero_le_one hWB hHB
    refine ⟨hVH,?_⟩
    intro G dG hG hZP z
    let P := (angularRankThreePair (rotationTimeMixture hn 0 (singleMellinCap r z)))
      (angularCurlSource h (volumeHOneAngularJet hG))
    change F z r = P (angularCurlSource h (volumeHOneAngularJet hVH))
    rw [angular_common_high_curl_eq_sum Q hVH (fun i hi ↦ V ⟨i,hi⟩),map_sum]
    unfold F
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,smul_eq_mul]
    exact congrArg (Q.c i * ·) ((hVcomp i r hr).choose_spec hG hZP z)
  · refine hFB.trans_eq ?_
    change (∑ i ∈ Q.indices.attach,Q.c i*B i) = R*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (K i))
    rw [Finset.mul_sum]
    have hE (i : ↥Q.indices) : Q.c i*B i = R*(D i*Real.sqrt (Q.c i)*Real.sqrt (K i)) := by
      obtain hpos := Real.sqrt_pos.mpr (Q.positive i i.2)
      let a := Real.sqrt (Q.c i)
      have ha : a^2 = Q.c i := Real.sq_sqrt (Q.positive i i.2).le
      change Q.c i*(D i*a⁻¹*R*Real.sqrt (K i)) = R*(D i*a*Real.sqrt (K i))
      rw [← ha]
      field_simp [show a ≠ 0 from hpos.ne']
    simp_rw [hE]
    exact Finset.sum_attach Q.indices (fun i : ι ↦ R*(D i*Real.sqrt (Q.c i)*Real.sqrt (K i)))


set_option maxHeartbeats 2200000 in
/-- Absolute time/Pareto control for the actual full common curl endpoint.
The component constants precede the positive coefficients and the sphere. -/
theorem actual_common_curl_W16 {ι : Type*} (I : Finset ι) (ε b M : ι → ℝ) {B₀ : ℝ}
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i) (hB₀ : 0 ≤ B₀) :
    ∃ D : ι → ℝ, (∀ i ∈ I, 0 < D i) ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = b i ∧ (Q.component i).M = M i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U → 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let v := Q.scale
      let W := Q.weight
      let dW := Transport.commonGradient Q
      let S := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict S
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r ∈ S, RankThreeDistributionSupported (Z r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ max B₀ (Real.log 2)}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
        (∀ r ∈ S, ∃ hV : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∀ {G : Amb n → ℝ} {dG : Amb n → Amb n} (hG : VolumeHOne G dG),
          (∀ U : SmoothRankThreeFields n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
            ∫ x,normalTensorSobolevPair ρ G A dG U.val x ∂round n) →
          ∀ z, F z r = angularRankThreePair (rotationTimeMixture hn 0 (singleMellinCap r z))
            (angularCurlSource h (volumeHOneAngularJet hG))
            (angularCurlSource h (volumeHOneAngularJet hV))) ∧
        let μ := volume.restrict (Ioi (1:ℝ))
        let K i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i +
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let B := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*
          (∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (K i))
        Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) ∧
        (∫ z : ℝ×ℝ,(96/z.1^97)*|F z.1 z.2| ∂μ.prod ν) ≤ B := by
  obtain ⟨hD,hData⟩ := actual_common_curl_W16_with_shape_constants I ε b M hε hε₁ hb hM hB₀
  exact ⟨_,hD,hData⟩

end YauGap.Geometry
