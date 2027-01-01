module

public import Gap.Angular.ActualCommonMellinAverage
public import Gap.Angular.W16TrajectorySum
public import Gap.Angular.W16MellinJensen

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

/-- The common moving Mellin pairing of one central trajectory with
pointwise finite moving band trajectories, retaining the original
transition cost. Either tensor rank can use the same result. -/
theorem actual_common_mellin_full_distribution {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {s : ℝ} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {T : ℝ}, 0 < T → T ≤ 1 → 4*T^(11/12:ℝ) ≤ Q.U →
      let v := Q.scale
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
        (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ j, ∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r, ∃ I : Finset ℤ, ∀ j ∉ I, Y j r = 0) →
      (∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ B}) →
      (∀ j, ∀ r ∈ O, RankThreeDistributionSupported (Y j r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∀ (J : ℤ → ℝ → ℝ) (W : Amb n → ℝ) (KJ KW : ℝ),
      0 ≤ KJ → 0 ≤ KW → (∀ j, Integrable (J j) ν) → (∀ j, ∫ r,J j r ∂ν ≤ KJ) →
      (∀ j, ∀ r ∈ O, 0 ≤ J j r) →
      (∀ j, ∀ r ∈ O,
        let t := Real.exp r
        let S := v t ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
        let E := v t ⁻¹' Icc (s/t^18) (2*(s/t^18))
        let m := ∫ x in S∩E,W x ∂weighted ρ
        0 ≤ m ∧ m ≤ KW ∧ ‖Y j r‖^2 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m)) →
      let f z r := ⟪∑' j,Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
        (singleMellinCap_nonneg r z) (Z r)⟫_ℝ
      let g r := |∫ z in Ioi (1:ℝ),(96/z^97)*f z r|
      Measurable (Function.uncurry f) ∧
      Integrable (fun z : ℝ × ℝ ↦ (96/z.1^97)*|f z.1 z.2|)
        ((volume.restrict (Ioi (1:ℝ))).prod ν) ∧
      (∫ z in Ioi (1:ℝ),(96/z^97)*(∫ r,|f z r| ∂ν)) ≤
        C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW) ∧
      Integrable g ν ∧ (∫ r,g r ∂ν) ≤ C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW) := by
  obtain ⟨C,hC,hData⟩ := actual_common_mellin_averaged_distributions hB hD
  refine ⟨C,hC,?_⟩
  intro n hn ρ A s p h ι Q hs T hT hT₁ hTime v O ν Z Y hZ hY hFin hZS hYS hZn
    J W KJ KW hKJ hKW hJI hJB hJ₀ hBd f g
  let L z r := singleMellinCap r z
  have hL : ∀ z r, 0 ≤ L z r := fun z r ↦ singleMellinCap_nonneg r z
  have hLm : Measurable (Function.uncurry L) := singleMellinCap_measurable.comp measurable_swap
  have hF : Measurable (Function.uncurry f) :=
    rankThreePrimitive_pair_borel hn hLm (fun a ↦ hL a.1 a.2) (fun a ↦ Real.exp_pos a.2)
      (fun a ↦ ∑' j,Y j a.2) (fun a ↦ Z a.2)
      (fun F ↦ (rankThreeTrajectory_tsum_borel Y hY hFin F).comp measurable_snd)
      (fun F ↦ (hZ F).comp measurable_snd)
  let K := C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW)
  have hK : 0 ≤ K := by unfold K; positivity
  have hZero (F : SmoothRankThreeFields n) : Measurable
      (fun r ↦ ⟪(0 : rankThreeSobolevSpace n (Real.exp r)),rankThreeSobolevJet n (Real.exp r) F⟫_ℝ) := by
    simp only [inner_zero_left]
    exact measurable_const
  have hFinit (S : Finset ℤ) :=
    hData hn Q hs hT hT₁ hTime S Z Y hZ (fun j _ ↦ hY j) hZS (fun j _ ↦ hYS j) hZn
      J W KJ KW hKJ hKW (fun j _ ↦ hJI j) (fun j _ ↦ hJB j) (fun j _ ↦ hJ₀ j) (fun j _ ↦ hBd j)
  have hFull := weak_rankThree_full_mellin_bound hn ν hLm hL Y (fun _ _ ↦ 0) Z
    (fun _ ↦ 0) hY (fun _ ↦ hZero) hZ hZero
    (fun r ↦ (hFin r).imp (fun _ he j hj ↦ ⟨he j hj,rfl⟩)) hK
  dsimp only at hFull
  simp only [inner_zero_left,abs_zero,add_zero,tsum_zero] at hFull
  obtain ⟨hFI,_,hFB⟩ := hFull (fun S ↦ ⟨(hFinit S).1,(hFinit S).2.1,(hFinit S).2.2⟩)
  have hG := w16_mellin_jensen ν (f₁ := fun _ _ ↦ 0) hF measurable_const (by
    simpa only [abs_zero,add_zero] using hFI)
  simp only [mul_zero,integral_zero,abs_zero,add_zero] at hG
  exact ⟨hF,hFI,hFB,hG.1,hG.2.trans hFB⟩

end YauGap.Geometry
