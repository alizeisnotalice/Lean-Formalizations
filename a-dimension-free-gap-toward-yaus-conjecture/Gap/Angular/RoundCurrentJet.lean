module

public import Gap.Angular.BorelVariableVector

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Multiplication by the physical smooth stress and density maps square
integrable weak gradients to square integrable current loads. -/
theorem round_current_memLp (h : SmoothPair ρ A) {d : Amb n → Amb n} (hd : MemLp d 2 (round n)) :
    MemLp (fun x ↦ ρ x • A x (d x)) 2 (round n) := by
  let B x := ρ x • A x
  have hB : Continuous B := h.1.continuous.smul h.2.1.continuous
  obtain ⟨L,hL⟩ := norm_ae_bounded_round (round_support n) hB.continuousOn
  have hM : AEStronglyMeasurable (fun x ↦ B x (d x)) (round n) :=
    (show Continuous (fun z : End n × Amb n ↦ z.1 z.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk hd.aestronglyMeasurable)
  refine (hd.norm.const_smul L).mono' hM ?_
  filter_upwards [hL] with x hx
  change ‖B x (d x)‖ ≤ L*‖d x‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hx) (norm_nonneg _))

/-- A measurable representative of the original weak gradient gives the
same current functional on the physical rank-one Sobolev graph. -/
theorem current_trajectory_of_gradient {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) (h : SmoothPair ρ A) {d D : X → Amb n → Amb n} (hD : Measurable (Function.uncurry D))
    {χ : X → Amb n → ℝ} (hχm : Measurable (Function.uncurry χ)) (hχB : ∀ t x, ‖χ t x‖ ≤ 1)
    {l : X → ℝ} (hlm : Measurable l) (hl : ∀ t, 0 < l t)
    {U : Set X} (hU : MeasurableSet U) {S : X → Set (Amb n)}
    (hEq : ∀ t ∈ U, d t =ᵐ[round n] D t) (hd : ∀ t ∈ U, MemLp (d t) 2 (round n))
    (hSupport : ∀ t ∈ U, ∀ᵐ x ∂round n, x ∉ S t → χ t x = 0 ∨ d t x = 0)
    (N : X → ℝ) (hN : ∀ t ∈ U, 0 ≤ N t)
    (hBound : ∀ t ∈ U, RankOne.DualBound (l t) (fun x ↦ (χ t x*ρ x) • A x (d t x)) (N t)) :
    ∃ Y : (t : X) → rankThreeSobolevSpace n (l t),
      Measurable (fun t ↦ ‖Y t‖^2) ∧
      (∀ F : SmoothRankThreeFields n, Measurable (fun t ↦ ⟪Y t,rankThreeSobolevJet n (l t) F⟫_ℝ)) ∧
      (∀ t ∈ U, ‖Y t‖ ≤ N t*Real.sqrt 2 ∧ RankOne.IsWeakVector hn (Y t) ∧ RankThreeDistributionSupported (Y t) (S t)) ∧
      (∀ t ∈ U, ∀ F : RankOne.SmoothTangent n,
        ⟪Y t,rankThreeSobolevJet n (l t) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪(χ t x*ρ x) • A x (d t x),F.val x⟫_ℝ ∂round n) ∧ ∀ t ∉ U, Y t = 0 := by
  classical
  let R₀ t x := ρ x • A x (D t x)
  let R t x := if t ∈ U then R₀ t x else 0
  have hA : Measurable (fun z : X × Amb n ↦ A z.2) := h.2.1.continuous.measurable.comp measurable_snd
  have hρ : Measurable (fun z : X × Amb n ↦ ρ z.2) := h.1.continuous.measurable.comp measurable_snd
  have hR₀ : Measurable (Function.uncurry R₀) := hρ.smul
    ((show Continuous (fun z : End n × Amb n ↦ z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hD))
  have hRm : Measurable (Function.uncurry R) := hR₀.ite (hU.preimage measurable_fst) measurable_const
  have hRId (t : X) (ht : t ∈ U) : R t =ᵐ[round n] fun x ↦ ρ x • A x (d t x) := by
    filter_upwards [hEq t ht] with x hx
    change (if t ∈ U then ρ x • A x (D t x) else 0) = ρ x • A x (d t x)
    rw [ite_eq_left ht,← hx]
  have hRL (t : X) : MemLp (R t) 2 (round n) := by
    by_cases ht : t ∈ U
    · exact (memLp_congr_ae (hRId t ht)).mpr (round_current_memLp h (hd t ht))
    · have he : R t = 0 := funext fun _ ↦ ite_eq_right ht
      rw [he]
      exact MemLp.zero
  have hRS (t : X) (ht : t ∈ U) : ∀ᵐ x ∂round n, x ∉ S t → χ t x = 0 ∨ R t x = 0 := by
    filter_upwards [hSupport t ht,hRId t ht] with x hs hx hXS
    rcases hs hXS with hχ | hd₀
    · exact Or.inl hχ
    · exact Or.inr (by rw [hx,hd₀,map_zero,smul_zero])
  have hPair (t : X) (ht : t ∈ U) (Y : Amb n → Amb n) :
      (∫ x, χ t x*⟪R t x,Y x⟫_ℝ ∂round n) = ∫ x,⟪(χ t x*ρ x) • A x (d t x),Y x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    filter_upwards [hRId t ht] with x hx
    rw [hx,real_inner_smul_left,real_inner_smul_left,mul_assoc]
  have hBnd (t : X) (ht : t ∈ U) : RankOne.DualBound (l t) (fun x ↦ χ t x • R t x) (N t) := by
    intro Y hY hTY
    have hJ := hBound t ht Y hY hTY
    change |∫ x,⟪χ t x • R t x,Y x⟫_ℝ ∂round n| ≤ _
    simp_rw [real_inner_smul_left]
    rw [hPair t ht Y]
    exact hJ
  obtain ⟨Y,hYm,hYW,hYN,hYP,hO⟩ := variable_weighted_vector_trajectory hn hRm hχm hχB hlm hl hU hRL hRS N hN hBnd
  exact ⟨Y,hYm,hYW,fun t ht ↦ ⟨(hYN t ht).1,(hYN t ht).2.1,(hYN t ht).2.1.support_to_rankThree hn (hYN t ht).2.2⟩,
    fun t ht F ↦ (hYP t ht F).trans (hPair t ht F.val),hO⟩

end YauGap.Geometry
