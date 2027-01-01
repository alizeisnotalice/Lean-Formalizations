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

/-- Original M15 with its literal intrinsic norm, genuinely arbitrary fixed
covariant tensor rank, arbitrary supported measurable distribution family
and every measurable subinterval of the original [0, h*t] heat primitive.
The full primitive takes a=0 and b=h*t. The original physical weak time
integral is certified in the true covariant closure. -/
theorem fixedRankPhysical_subinterval_M15 {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ a b : ℝ → ℝ, Measurable a → Measurable b →
    ∀ ha : ∀ r, 0 ≤ a r, ∀ hb : ∀ r, 0 ≤ b r, (∀ r, a r ≤ b r) → (∀ r, b r ≤ L r) →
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
      let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r)
        - fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)
      let U₀ r := fixedRankIntrinsicReadout n rank hn (L r) (U r)
      ∃ J₀ : fixedRankIntrinsicSpace n rank hn 1,
        Integrable (fun r => ‖U₀ r‖^2) τ ∧
        (∫ r, ‖U₀ r‖^2 ∂τ)+‖J₀‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
        ∀ W : Lp (FixedRankCovJet n rank) 2 (round n),
          Integrable (fun r => ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ) τ ∧
          ⟪J₀.val,W⟫_ℝ = ∫ r, ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hM15⟩ := fixedRankDistribution_subinterval_Borel_M15 (rank:=rank) hB
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL a b haM hbM ha hb hab hbL F N hN hBnd hSupp hMeas hIN
  obtain ⟨Y,hYS,hYN,hYM,hYT,hYA⟩ := exists_fixedRankPhysicalSource (B:=B) hn V hT₁ hh hh₁
    F N hN hBnd hSupp hMeas
  refine ⟨Y,hYA,?_⟩
  let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r)
    - fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)
  obtain ⟨J,hIU,hE,hPair⟩ := hM15 n hn V T hT hT₁ h hh hh₁ hLim a b haM hbM ha hb hab hbL
    Y hYS hYM N hIN hYN
  let A := fixedRankSobolevSpace n rank 1
  letI : SecondCountableTopology (Lp (FixedRankValueJet n rank) 2 (round n)) :=
    roundLp_two_secondCountable n (FixedRankValueJet n rank)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  have hXₐ := fixedRankPrimitive_rescaled_borel hn haM ha hL Y hYM
  have hXᵦ := fixedRankPrimitive_rescaled_borel hn hbM hb hL Y hYM
  have hX : Measurable (fun r => fixedRankRescale n rank (hL r) (U r)) := by
    change Measurable (fun r => fixedRankRescale n rank (hL r)
      (fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r) -
        fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)))
    simp only [map_sub]
    exact hXᵦ.sub hXₐ
  have hR := fixedRankPhysicalM15_readout hn hh hh₁ hT₁ U hX J _ hIU hE hPair
  exact ⟨fixedRankIntrinsicReadout n rank hn 1 J,hR⟩

end YauGap.Selection
