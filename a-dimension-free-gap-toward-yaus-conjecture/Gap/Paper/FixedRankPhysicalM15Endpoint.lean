module
public import Gap.Paper.FixedRankPhysicalM15
public import Gap.Paper.FixedRankIntrinsicTangentExact

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Moving
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
variable {n rank : ℕ}

/-- Original M15 with its literal intrinsic norm, arbitrary fixed
covariant rank and measurable supported tangent distributions: either the
true heat primitive or the scaled endpoint l*Q_l, for any 0<l≤h*t.
The same actual source representation serves both cases. -/
theorem fixedRankPhysical_operators_M15 {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ l : ℝ → ℝ, Measurable l → ∀ hl : ∀ r, 0 < l r, (∀ r, l r ≤ L r) →
    ∀ (F : ℝ → SmoothTangentFixedRank n rank →ₗ[ℝ] ℝ) (N : ℝ → ℝ),
    (∀ r, Real.exp r ≤ T → 0 ≤ N r) →
    (∀ r, Real.exp r ≤ T → ∀ W, |F r W| ≤ N r * fixedRankCovariantHOne (L r) W.val) →
    (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
      (∀ x ∈ {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B},
        W.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F r W = 0) →
    (∀ W : SmoothTangentFixedRank n rank, Measurable (fun r => F r W)) →
    Integrable (fun r => (N r)^2) τ →
    ∃ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
      (∀ r (W : SmoothFixedRankFields n rank),
        ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ =
          if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0) ∧
      let P r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hl r).le (Y r)
      let E r := fixedRankDistributionEnd (rank:=rank) hn (hL r) (hl r) (Y r)
      ∀ U : (r : ℝ) → fixedRankSobolevSpace n rank (L r), U = P ∨ U = E →
      let U₀ r := fixedRankIntrinsicReadout n rank hn (L r) (U r)
      ∃ J₀ : fixedRankIntrinsicSpace n rank hn 1,
        Integrable (fun r => ‖U₀ r‖^2) τ ∧
        (∫ r, ‖U₀ r‖^2 ∂τ)+‖J₀‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
        ∀ W : Lp (FixedRankCovJet n rank) 2 (round n),
          Integrable (fun r => ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ) τ ∧
          ⟪J₀.val,W⟫_ℝ = ∫ r, ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hM15⟩ := fixedRankDistribution_operators_Borel_M15 (rank:=rank) hB
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL l hlM hl hlL F N hN hBnd hSupp hMeas hIN
  obtain ⟨Y,hYS,hYN,hYM,hYT,hYA⟩ := exists_fixedRankPhysicalSource (B:=B) hn V hT₁ hh hh₁
    F N hN hBnd hSupp hMeas
  refine ⟨Y,hYA,?_⟩
  intro P E U hU U₀
  obtain ⟨J,hIU,hE,hPair⟩ := hM15 n hn V T hT hT₁ h hh hh₁ hLim l hlM hl hlL
    Y hYS hYM N hIN hYN U hU
  let A := fixedRankSobolevSpace n rank 1
  letI : SecondCountableTopology (Lp (FixedRankValueJet n rank) 2 (round n)) :=
    roundLp_two_secondCountable n (FixedRankValueJet n rank)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  have hX : Measurable (fun r => fixedRankRescale n rank (hL r) (U r)) := by
    rcases hU with hP | hE'
    · rw [hP]
      exact fixedRankPrimitive_rescaled_borel hn hlM (fun r => (hl r).le) hL Y hYM
    · rw [hE']
      exact fixedRankEnd_rescaled_borel hn hlM hl hL Y hYM
  have hR := fixedRankPhysicalM15_readout hn hh hh₁ hT₁ U hX J _ hIU hE hPair
  exact ⟨fixedRankIntrinsicReadout n rank hn 1 J,hR⟩

end YauGap.Selection
