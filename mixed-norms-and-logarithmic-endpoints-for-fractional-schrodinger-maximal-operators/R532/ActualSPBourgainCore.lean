module
public import R532.ActualSPAmpLedger
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spPorous_good_lower {T N K P₀ H D L:ℕ}{e:ℕ→ℕ}(hK:K < T)(hP:0 < P₀)
    (hPores:(T-K)*(N-(spGoodLevels N K e).card) ≤ H + D * 2^T + L * N)
    (hSize:P₀*(H + D * 2^T + L * N) ≤ (P₀-1)*(T-K) * N):
    N ≤  P₀*(spGoodLevels N K e).card:=by
  let t:=(spGoodLevels N K e).card
  have ht:t ≤  N:=(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
  have H: P₀*((T-K)*(N-t)) ≤ (P₀-1)*(T-K) * N:=(Nat.mul_le_mul_left P₀ hPores).trans hSize
  have H1:T-K>0:=by omega
  have H2:P₀*(N-t) ≤ (P₀-1) * N:=by
    apply Nat.le_of_mul_le_mul_left _ H1
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  have hA:P₀*(N-t) + P₀ * t=P₀ * N:=by rw [←Nat.mul_add,Nat.sub_add_cancel ht]
  have hB:(P₀-1) * N + N=P₀ * N:=by calc
    _ = ((P₀-1) + 1) * N := by rw [Nat.add_mul,one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega:1 ≤  P₀)]
  change N ≤  P₀ * t
  omega

/-- Actual rank-one Bourgain multiplicative amplification, at
explicit admissible dyadic integer parameters.  All geometry,
porosity, grouped branching, same-slope collisions and exponent
budgets above are real checked constructions. -/
theorem spBourgain_integer_core {T N K B J C₀ E L P₀ Q₀ H D:ℕ}
    {A:Finset ℕ}{C:Finset ℝ}{δ v τ:ℝ}
    (hT:0 < T)(hN:3 ≤  N)(hK:K < T)(hP:0 < P₀)(hB:100 ≤  B)(hJ:0 < J)(hL:0 < L)
    (hBigK:1000 * J * B + 6 * J + 3 ≤  K)(hBigT:200 * J * B ≤ T)
    (hBigB:1000 * P₀*(L + 10) ≤  B)(hQ:100 * P₀ ≤ Q₀)(hC₀:Q₀ * L + B ≤  C₀)(hE:Q₀ * E ≤  N)
    (hA:A.Nonempty)(hBox:A⊆Finset.range ((2^T)^N))(hD:(A + A).card ≤  2^D * A.card)
    (hSize:A.card ≤  2^H)(hLoss:spBranchLoss T ≤  2^L)
    (hDensity:P₀*(H + D * 2^T + L * N) ≤ (P₀-1)*(T-K) * N)
    (hNC:spAncestorNC T N C₀ E A)
    (hC:(spPosPairs C v).Nonempty)(hv:0 < v)(hτ:(J:ℝ)⁻¹ ≤  τ)
    (hScale:δ ≤  v/(2:ℝ)^(T * N/2))
    (hSlope:∀a r:ℝ,δ ≤ r * v→ r < 1→ spSlopeFrac C v a r ≤  14 * r^τ):
    ∃u∈spPosPairs C v,(2:ℝ)^(10 * N)*(A.card:ℝ) ≤ 
      (spProjectedCells (spNormSlope v u) A A).card:=by
  obtain ⟨S,hSA,b,e,hProfile,hS,hMass,hCard,hPores⟩:=spPorousLevels_actual hT hA hBox hD hSize hLoss (K:=K)
  let t:=(spGoodLevels N K e).card
  let w:=spGoodWeight N K b e
  let a:=spGreedyPos w B t t
  let bot:=spGoodEnum N K e 0
  let top:=spGoodEnum N K e a
  let Qs:=spGreedyPhysicalList N K B b e t
  let sh:=Qs.map (SPPhysicalBlock.layer T b e)
  let leafCount:=2^(spWeightSum b 0 bot)
  have hgood:N ≤  P₀ * t:=spPorous_good_lower hK hP hPores hDensity
  have ha:a ≤ t:=spGreedyPos_le w B t t
  have ht:t ≤  N:=(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
  obtain ⟨hChain,hDepth,hMSum,hLossSum,hQmem⟩:=spGreedyPhysicalList_spec N K B b e hB t
  change spPhysicalBlocksValid N bot b Qs top at hChain
  have hLayers:∀L'∈sh,spAmpLayerGoodEffective δ v τ L':=
    spGreedyLayers_actual hN hK.le hB hJ hBigK hBigT hv hτ hScale
  obtain ⟨hLeft,hUnused⟩:=spGreedy_unused_actual hA hS hSA hBox hProfile hMass hNC hL hC₀ hE
  change Q₀*(t-a) ≤  N at hLeft
  change spWeightSum b top N ≤  B*(t-a) at hUnused
  have hBot:bot ≤ top:=spGoodEnum_mono (Nat.zero_le a) ha
  have hTop:top ≤  N:=spGoodEnum_le _ _ _ _
  have hBotN:bot ≤  N:=hBot.trans hTop
  obtain ⟨p,hp⟩:=hS.image (fun i=>i/(2^T)^top)
  obtain ⟨Tree,hTree,hTreeS⟩:=spPhysicalAmpTree_actual hProfile hBotN Qs hChain hp
  have hSubset:spAmpCarrier Tree⊆A:=fun x hx=>hSA (spDescAt_zero (hTreeS hx)).1
  obtain ⟨u,hu,hGain⟩:=spAmplification_actual_effective hC hv hSlope Tree Tree hTree hTree hLayers
  obtain ⟨hExp,hBase,hBudget⟩:=spAmpLedger T b e Qs (spPhysicalBlocks_exp_valid hChain)
  change spAmpLeafExp sh=spPhysicalExpSum b Qs at hExp
  change spAmpBase sh+ spPhysicalMSum Qs=spPhysicalExpSum b Qs + 2 * Qs.length at hBase
  change spAmpBudget sh=spPhysicalMSum Qs + 2 * Qs.length at hBudget
  let Z:=spAmpBase sh+ spAmpBudget sh/2 + 1
  have hLed:2 * Z+ spPhysicalMSum Qs ≤ 2 * spPhysicalExpSum b Qs + 6 * Qs.length + 2:=by dsimp[Z];omega
  have hTotal:(spWeightSum b bot top)+(spWeightSum b top N)=spWeightSum b bot N:=
    spWeightSum_split b hBot hTop
  have hArith:spWeightSum b bot N + L * N + 10 * N + Z ≤ 2 * spPhysicalExpSum b Qs:=
    spAmp_gain_budget (N:=N) (P₀:=P₀) (Q₀:=Q₀) (L:=L) (B:=B) (t:=t) (a:=a)
      (E:=spPhysicalExpSum b Qs) (M:=spPhysicalMSum Qs) (d:=Qs.length)
      (U:=spWeightSum b top N) (V:=spWeightSum b bot top) (G:=spWeightSum b bot N) (Z:=Z)
      (by omega) ht ha hgood hQ hLeft hBigB hDepth hMSum hLossSum hUnused hLed hTotal.symm
  have hCount:=spProfile_exact_count hS (hSA.trans hBox) hProfile
  rw [←spWeightSum_zero_range,←spWeightSum_split b (a:=0) (b:=bot) (c:=N) (by omega) hBotN] at hCount
  have hMassPow:A.card ≤  2^(L * N+ spWeightSum b 0 bot+ spWeightSum b bot N):=by
    rw [hCount,←pow_add,←Nat.add_assoc] at hMass
    exact hMass
  have hAmpPow:10 * N + L * N+ spWeightSum b 0 bot+ spWeightSum b bot N + Z ≤  spWeightSum b 0 bot + 2 * spAmpLeafExp sh:=by
    rw [hExp]
    omega
  have hG:(2:ℝ)^(10 * N)*(A.card:ℝ) ≤  spAmpGain sh leafCount:=by
    unfold spAmpGain leafCount
    change (2:ℝ)^(10 * N)*(A.card:ℝ) ≤ ((2^spWeightSum b 0 bot:ℕ):ℝ)*(2^spAmpLeafExp sh:ℝ)^2*((2:ℝ)^Z)⁻¹
    push_cast
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have H1:(A.card:ℝ) ≤  (2:ℝ)^(L * N+ spWeightSum b 0 bot+ spWeightSum b bot N):=by exact_mod_cast hMassPow
    have H2:(2:ℝ)^(10 * N)*(A.card:ℝ)*(2:ℝ)^Z ≤ 
      (2:ℝ)^(10 * N)*(2:ℝ)^(L * N+ spWeightSum b 0 bot+ spWeightSum b bot N)*(2:ℝ)^Z:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (by positivity)) (by positivity)
    apply H2.trans
    rw [←pow_add,←pow_add,←pow_mul,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    simpa only [Nat.add_assoc,Nat.mul_comm] using hAmpPow
  refine ⟨u,hu,hG.trans (hGain.trans ?_)⟩
  exact_mod_cast Finset.card_le_card (spProjectedCells_mono hSubset hSubset)

end
end R532
