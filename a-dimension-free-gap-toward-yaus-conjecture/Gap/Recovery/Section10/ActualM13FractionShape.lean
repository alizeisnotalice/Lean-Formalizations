module

public import Gap.Angular.CommonAngleComponentFraction
public import Gap.Angular.CommonHighCurlSum


open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

set_option maxHeartbeats 2200000 in
/-- Absolute logarithmic-time control for the common curl endpoint at a fixed short heat fraction.
The component constants precede the positive coefficients and the sphere. -/
theorem actual_common_curl_fraction_shape.{u} {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ d : ℝ→ℝ→ℝ→ℝ, (∀ ε b M,0<d ε b M) ∧
      ∀ {ι : Type u} (I : Finset ι) (ε b M : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i),
      let D i:=d (ε i) (b i) (M i)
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
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U → 4*T ≤ Q.U →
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
      ∀ (η : ℝ), η ∈ Ioc 0 1 →
      ∃ F : ℝ → ℝ, Measurable F ∧
        (∀ r ∈ S, ∃ hV : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∀ {G : Amb n → ℝ} {dG : Amb n → Amb n} (hG : VolumeHOne G dG),
          (∀ U : SmoothRankThreeFields n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
            ∫ x,normalTensorSobolevPair ρ G A dG U.val x ∂round n) →
          F r = angularRankThreePair (rotationTimeMixture hn 0 (η*Real.exp r))
            (angularCurlSource h (volumeHOneAngularJet hG))
            (angularCurlSource h (volumeHOneAngularJet hV))) ∧
        let K i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i +
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let B := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*
          (∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (K i))
        Integrable (fun r ↦ |F r|) ν ∧ (∫ r,|F r| ∂ν) ≤ B := by
  classical
  let dc (ε b M : ℝ) := if h : (0<ε ∧ ε≤1 ∧ 0<b ∧ 0≤M) then
    (actual_common_component_fraction.{u} h.1 h.2.1 h.2.2.1 h.2.2.2 hB₀).choose else 1
  have hdc (ε b M : ℝ):0<dc ε b M:=by
    unfold dc
    split
    next h=>exact (actual_common_component_fraction.{u} h.1 h.2.1 h.2.2.1 h.2.2.2 hB₀).choose_spec.1
    next =>norm_num
  refine ⟨dc,hdc,?_⟩
  intro ι I ε b M hε hε₁ hb hM D n hn hn₂ ρ A p h s Q hs hI hCoeff hShape hq₀ hXq y hY T hT hT₁ hTU hTime hShort
    v W dW S ν H dH Z hZm hZS hZn η hη
  let K i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i +
    s*(∫ x,(Q.component i).weight x ∂weighted ρ)
  let R := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)
  let B (i : ↥Q.indices) := D i*(Real.sqrt (Q.c i))⁻¹*R*Real.sqrt (K i)
  have hComp (i : ↥Q.indices) :=
    let hi : (i : ι)∈I := hI ▸ i.2
    let hV : 0<ε i ∧ ε i≤1 ∧ 0<b i ∧ 0≤M i:=⟨hε i hi,hε₁ i hi,hb i hi,hM i hi⟩
    (actual_common_component_fraction.{u} hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 hB₀).choose_spec.2
      hn hn₂ Q hs i.2 (hCoeff i i.2)
      (hShape i i.2).1 (hShape i i.2).2.1 (hShape i i.2).2.2 (hq₀ i i.2) (hXq i i.2)
      (y i) (hY i i.2) hT hT₁ hTU hTime hShort Z hZm hZS hZn η hη
  dsimp only at hComp
  choose f hf hVcomp hfI hfB using hComp
  let F r := ∑ i ∈ Q.indices.attach,Q.c i*f i r
  have hFi (i : ↥Q.indices) : (∫ r,|f i r| ∂ν) ≤ B i := by
    have hi : (i : ι) ∈ I := hI ▸ i.2
    have hV:0<ε i ∧ ε i≤1 ∧ 0<b i ∧ 0≤M i:=⟨hε i hi,hε₁ i hi,hb i hi,hM i hi⟩
    simpa only [B,D,dc,dite_eq_left hV,R,K,commonComponentGlobalCurlBudget] using hfB i
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ ↦ (hf i).const_mul _
  let U r := ∑ i ∈ Q.indices.attach,Q.c i*|f i r|
  have hUI : Integrable U ν := integrable_finsetSum _ fun i _ ↦ (hfI i).const_mul _
  have hFU (r : ℝ) : |F r| ≤ U r := by
    unfold F U
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul,abs_of_nonneg (Q.positive i i.2).le])
  have hFI : Integrable (fun r ↦ |F r|) ν := hUI.mono'
    (continuous_abs.measurable.comp hFm).aestronglyMeasurable
    (ae_of_all _ fun r ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hFU r)
  have hFB : (∫ r,|F r| ∂ν) ≤ ∑ i ∈ Q.indices.attach,Q.c i*B i := by
    refine (integral_mono hFI hUI hFU).trans ?_
    unfold U
    rw [integral_finsetSum _ fun i _ ↦ (hfI i).const_mul (Q.c i)]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hFi i) (Q.positive i i.2).le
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
    intro G dG hG hZP
    let P := (angularRankThreePair (rotationTimeMixture hn 0 (η*Real.exp r)))
      (angularCurlSource h (volumeHOneAngularJet hG))
    change F r = P (angularCurlSource h (volumeHOneAngularJet hVH))
    rw [angular_common_high_curl_eq_sum Q hVH (fun i hi ↦ V ⟨i,hi⟩),map_sum]
    unfold F
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,smul_eq_mul]
    exact congrArg (Q.c i * ·) ((hVcomp i r hr).choose_spec hG hZP)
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

end YauGap.Geometry
