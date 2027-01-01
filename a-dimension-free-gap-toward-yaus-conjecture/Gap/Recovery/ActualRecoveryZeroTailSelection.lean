module
public import Gap.Recovery.ActualRecoverySelectedTail

@[expose] public noncomputable section

namespace YauGap.Endpoint
open MeasureTheory Filter Set Moving Selection Geometry InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
private theorem zeroTail_sum_amplitudeErrorGraphs (N₀ : RoundDomain n → ℝ) (V : ℕ → ℝ)
    (z q up un H : ℕ → RoundDomain n) (k : ℕ) :
    (∑ i : Fin k × Fin 4, (N₀ (amplitudeErrorGraphs (V i.1) (z i.1) (q i.1) (up i.1) (un i.1)
      (H i.1) i.2))^2) =
    ∑ i ∈ Finset.range k, ((N₀ (V i • q i-z i))^2+(N₀ (V i • (q i-up i)))^2+
      (N₀ (V i • (-q i-un i)))^2+(N₀ (V i • H i))^2) := by
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_four]
  rfl

/-- The physical coefficient graph family and its uniform quadratic error
budget. The large-amplitude tail and both weak obstacles are made from
the same finite mask family, including the masks above the retained list. -/
theorem actual_coefficient_graphs_zero_tail (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε θ η₀ U : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ)
    {j : ℕ} (hj : 0 < j) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    (hU : (1344 * (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))) *
        (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2 ≤ U)
    (hC8 :
      let z := baseMaskGraph ha hj
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
      ∀ R : Finset ℕ,
        (∑ i ∈ R, (graphClipNorm p h s (amplitudeLevel i • q i-z i))^2)+
        (∑ i ∈ R, (amplitudeLevel i)^2*graphDefectPair p h.2.1.continuous (q i) (q i)) ≤ η₀) :
    ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧
      (∀ᵐ x ∂weighted ρ, |a x| < amplitudeLevel k) ∧
      ∃ up un : ℕ → RoundDomain n,
        let r := mul_pos (half_pos hε) hs
        let z := baseMaskGraph ha hj
        let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
        let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico ((j+1)/2) k) up un i
        (∀ i ≥ k, up i = 0 ∧ un i = 0) ∧
        (∀ i < k, PairedObstacleEquations hn p h s ε (q i) (up i) (un i)) ∧
        (∀ i < k, (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (q i-up i) x) ∧
          (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (-q i-un i) x) ∧
          (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤ baseMaskPointwiseBound j)) ∧
        (∑ i : Fin k × Fin 4, (graphClipNorm p h s (amplitudeErrorGraphs (amplitudeLevel i.1)
          (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2) ≤
          2*η₀+34*Real.sqrt ε*U+(4*(1/2:ℝ)^j)*
            ((373760*(5+5*(L : ℝ)^2/(Real.log 2)^2))*(j : ℝ)*
              (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2) := by
  intro kmin
  obtain ⟨k₀,_,hTop₀⟩ := eventually_baseMaskGraph_eq_zero hn ha hj
  let k := max kmin k₀
  have hTop := hTop₀.mono fun _ hx => hx.trans_le (amplitudeLevel_strictMono.monotone (le_max_right kmin k₀))
  let R := Finset.range k
  let m := (j+1)/2
  let r := mul_pos (half_pos hε) hs
  let z := baseMaskGraph ha hj
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let y i := actualAmplitudePredecessor hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let K i := amplitudePredecessorBudget p h s (y i) (q i) (qX i)
  let V := weightedH2Value p
  let B i := (amplitudeLevel i)^2*graphDefectPair p h.2.1.continuous (q i) (q i)
  let N₀ := graphClipNorm p h s
  let Cj := (373760*(5+5*(L : ℝ)^2/(Real.log 2)^2))*(j : ℝ)*
    (N₀ (smoothGraphMap n ⟨a,ha⟩))^2
  obtain ⟨up,un,hOutside,hPair,hTail⟩ := actual_mask_tail_budget hn p h hs hε hε₁ hθ hj ha hL R
  let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico m k) up un i
  have hX := baseMask_actual_pointwise hn p h hs hj ha R
  refine ⟨k,le_max_left _ _,(withDensity_absolutelyContinuous _ _) hTop,up,un,
    (fun i hi => hOutside i (fun hx => (Nat.not_lt_of_ge hi) (Finset.mem_range.mp hx))),
    (fun i hi => ⟨(hPair i (Finset.mem_range.mpr hi)).1,(hPair i (Finset.mem_range.mpr hi)).2.1⟩),
    (fun i hi => ⟨(hPair i (Finset.mem_range.mpr hi)).2.2.1,
      (hPair i (Finset.mem_range.mpr hi)).2.2.2.1,hX i (Finset.mem_range.mpr hi)⟩),?_⟩
  have hD (d : ℕ) (hd : d ∈ Finset.Ico m k) : m ≤ d := (Finset.mem_Ico.mp hd).1
  have hCt : (∑ i ∈ R, (amplitudeLevel i)^2*(N₀ (H i))^2) ≤ (4*(1/2:ℝ)^j)*Cj :=
    (hTail R (Finset.Ico m k) m hD).trans (mul_le_mul_of_nonneg_right (dyadic_tail_order_decay j)
      (by positivity))
  have hB (i : ℕ) : 0 ≤ B i :=
    mul_nonneg (sq_nonneg _) (graphDefectPair_nonneg hn p h (q i))
  have hBudget : (∑ i ∈ R, (amplitudeLevel i)^2*K i) ≤ U :=
    (baseMask_actual_weighted_budget hn p h hs hj hL ha R).trans hU
  have hErrors : (∑ i ∈ R, (amplitudeLevel i)^2*((N₀ (q i-up i))^2+(N₀ (-q i-un i))^2)) ≤
      2*(∑ i ∈ R, B i)+34*Real.sqrt ε*U := by
    calc
      _ ≤ ∑ i ∈ R, (amplitudeLevel i)^2*(2*graphDefectPair p h.2.1.continuous (q i) (q i)+
          34*Real.sqrt ε*K i) := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (hPair i hi).2.2.2.2 (sq_nonneg _))
      _ = 2*(∑ i ∈ R, B i)+34*Real.sqrt ε*(∑ i ∈ R, (amplitudeLevel i)^2*K i) := by
        simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold B; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudget (by positivity))
  have hSmall := hC8 R
  change (∑ i ∈ R, (N₀ (amplitudeLevel i • q i-z i))^2)+(∑ i ∈ R, B i) ≤ η₀ at hSmall
  change (∑ i : Fin k × Fin 4, (N₀ (amplitudeErrorGraphs (amplitudeLevel i.1)
    (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2) ≤ _
  rw [zeroTail_sum_amplitudeErrorGraphs]
  change (∑ i ∈ R, _) ≤ 2*η₀+34*Real.sqrt ε*U+4*(1/2:ℝ)^j*Cj
  have hEq (i : ℕ) (w : RoundDomain n) :
      (N₀ (amplitudeLevel i • w))^2 = (amplitudeLevel i)^2*(N₀ w)^2 := by
    unfold N₀
    rw [graphClipNorm_smul,abs_of_pos (amplitudeLevel_pos i),mul_pow]
  simp_rw [hEq,Finset.sum_add_distrib]
  simp_rw [mul_add,Finset.sum_add_distrib] at hErrors
  linarith only [hSmall,hErrors,hCt,Finset.sum_nonneg (fun i (_ : i ∈ R) => sq_nonneg (N₀ (amplitudeLevel i • q i-z i)))]


/-- For the prescribed common sequence of obstacle parameters, the
true finite obstacle family has a four-column error bound going to
zero in the mask order. No scalar phase or frequency entered the choice. -/
theorem selected_coefficient_graphs_at_order_zero_tail (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ)
    (Nmin : ℕ → ℕ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 0 < j) :
    let P := coefficientOrderParameters L j
    ∀ᶠ k in atTop,
      let h := (I k).pair
      let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
      let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
      let z := baseMaskGraph (r.smooth k).2.1 hj
      let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
        (retainedMaskLabel i)
      let hr := mul_pos (half_pos P.ε_pos) (r.scale_pos k)
      ∃ N : ℕ, Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
        ∃ up un : ℕ → RoundDomain (I k).dim,
          (∀ i ≥ N, up i=0 ∧ un i=0) ∧
          (∀ i < N, PairedObstacleEquations hn (p k) h (r.s k) P.ε (q i) (up i) (un i)) ∧
          (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (q i-up i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (-q i-un i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) h.1.continuous (r.s k) (q i) x| ≤
              baseMaskPointwiseBound j)) ∧
          let H i := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) N) up un i
          (∑ i : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
            (amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2)
            ≤ coefficientGraphError L j := by
  let P := coefficientOrderParameters L j
  let η := (baseMaskErrorConstant L+1)/j
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  have hη : baseMaskErrorConstant L/j < η := by
    apply div_lt_div_of_pos_right _ hjR
    linarith only
  filter_upwards [selected_full_mask_error_at_order I r p hj hL hη,
    selected_mask_input_form_eventually I r p] with k hMask hForm
  dsimp only
  let h := (I k).pair
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let _ := h.2.2.1.1
  let Q := 1344*(2*(4*(j:ℝ)+1+5*(L:ℝ)^2/(j*(Real.log 2)^2)))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hU : Q*(graphClipNorm (p k) h (r.s k) (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2
      ≤ Q*4 := mul_le_mul_of_nonneg_left hForm hQ
  obtain ⟨N,hN,hTop,up,un,hZero,hEq,hSign,hGraph⟩ := actual_coefficient_graphs_zero_tail hn (p k) h (r.scale_pos k)
    P.ε_pos P.ε_le P.θ_pos.le hj (r.smooth k).2.1 hL hU hMask (Nmin k)
  refine ⟨N,hN,hTop,up,un,hZero,hEq,hSign,hGraph.trans ?_⟩
  apply add_le_add (add_le_add le_rfl P.form_error)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hForm (by positivity)


/-- A finite family of admissible actual obstacle responses for each
retained order. The parameters depend on the order only. -/
def HasCoefficientOrderZeroTail (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) (Nmin : ℕ → ℕ) (K : NNReal) (j k : ℕ) : Prop :=
  ∃ hj : 0 < j,
    let P := coefficientOrderParameters K j
    let h := (I k).pair
    let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
    let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
    let z := baseMaskGraph (r.smooth k).2.1 hj
    let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
      (retainedMaskLabel i)
    let hr := mul_pos (half_pos P.ε_pos) (r.scale_pos k)
    ∃ N : ℕ, Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
      ∃ up un : ℕ → RoundDomain (I k).dim,
        (∀ i ≥ N,up i=0 ∧ un i=0) ∧
        (∀ i < N, PairedObstacleEquations hn (p k) h (r.s k) P.ε (q i) (up i) (un i)) ∧
        (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (q i-up i) x) ∧
          (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (-q i-un i) x) ∧
          (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) h.1.continuous (r.s k) (q i) x| ≤
            baseMaskPointwiseBound j)) ∧
        let H i := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) N) up un i
        (∑ i : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
          (amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2)
          ≤ coefficientGraphError K j

/-- Every fixed finite truncation of the common schedule is valid
on all sufficiently late physical inputs. -/
theorem selected_coefficient_orders_eventually_zero_tail (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (Nmin : ℕ → ℕ)
    {K : NNReal} (hK : LipschitzWith K dyadicAmplitudeCutoff) (J : ℕ) :
    ∀ᶠ k in atTop, ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrderZeroTail I r p Nmin K j k := by
  apply (Finset.Icc 1 J).eventually_all.mpr
  intro j hj
  have hj₀ : 0 < j := (Finset.mem_Icc.mp hj).1
  exact (selected_coefficient_graphs_at_order_zero_tail I r p Nmin hK hj₀).mono fun k hk => ⟨hj₀,hk⟩



private theorem zeroTail_selected_base_marker_mono_cutoff {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s ε θ K K' : ℝ}
    {hs : 0 < s} {hε : 0 < ε} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a}
    {j : ℕ} {hj : 0 < j} {R : Finset ℕ} {M : Lp ℝ 2 (weighted ρ)} (hK : K ≤ K')
    (h : HasBaseMarker hn p pair hs hε θ K R ha M hj) :
    HasBaseMarker hn p pair hs hε θ K' R ha M hj := by
  let _ := pair.2.2.1.1
  obtain ⟨up,un,hY,hEq,hMass⟩ := h
  let F i := positiveObstacleMarker hn p pair hs hε θ (up i)
  let Y (k : ℝ) (i : ℕ) := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
    1/2 ≤ F i x ∧ 1/2 ≤ weightedH2Value p (up i) x ∧ M x ≤ k*amplitudeLevel i}
  refine ⟨up,un,?_,hEq,?_⟩
  · intro i _
    change MeasurableSet (Y K' i)
    exact (ha.continuous.measurable measurableSet_Ico).inter <|
      (measurableSet_le measurable_const (Lp.stronglyMeasurable (F i)).measurable).inter <|
      (measurableSet_le measurable_const (Lp.stronglyMeasurable (weightedH2Value p (up i))).measurable).inter
        (measurableSet_le (Lp.stronglyMeasurable M).measurable measurable_const)
  · refine hMass.trans (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (measure_mono ?_))
    have hsub : Y K i ⊆ Y K' i := fun x hx =>
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.trans (mul_le_mul_of_nonneg_right hK (amplitudeLevel_pos i).le)⟩
    exact hsub

/-- Entire finite-order readiness on each of the two possible globally
signed response triples. This allows selection of the sign from retained
band mass after choosing a late input. -/
def HasCommonSignedReadyZeroTail (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) (L : NNReal) {j₀ : ℕ} (hj₀ : 0 < j₀)
    (K₀ : ℝ) (Nmin : ℕ → ℕ) (J k : ℕ) : Prop :=
  ∀ sign : ℝ, ∀ hsign : sign^2=1,
    let r' := signedCommonResponses r (fun _ => sign) (fun _ => hsign)
    (graphClipNorm (p k) (I k).pair (r'.s k)
      (smoothGraphMap (I k).dim ⟨r'.a k,(r'.smooth k).2.1⟩))^2 ≤ 4 ∧
    HasCommonBaseRow I r' p L hj₀ K₀ k ∧
    ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrderZeroTail I r' p Nmin L j k

/-- One majorant cutoff and a fixed base order work for both signs and
all finite truncations. No cutoffs involve the phase or the later
frequencies. -/
theorem selected_common_orders_ready_zero_tail (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j₀ : ℕ} (hj : 12287 ≤ j₀) (hJ : baseMaskErrorConstant L / j₀ < 1/98304) :
    let hj₀ : 0 < j₀ := by omega
    ∃ K₀ > 0, ∀ (Nmin : ℕ → ℕ) (J : ℕ), ∀ᶠ k in atTop,
      HasCommonSignedReadyZeroTail I r p L hj₀ K₀ Nmin J k := by
  intro hj₀
  let rPos := signedCommonResponses r (fun _ => 1) (fun _ => by norm_num)
  let rNeg := signedCommonResponses r (fun _ => -1) (fun _ => by norm_num)
  obtain ⟨KPos,hKPos,hBasePos⟩ := selected_base_marker_for_common_order I rPos p hL hj hJ
  obtain ⟨KNeg,hKNeg,hBaseNeg⟩ := selected_base_marker_for_common_order I rNeg p hL hj hJ
  let K := max KPos KNeg
  refine ⟨K,hKPos.trans_le (le_max_left _ _),?_⟩
  intro Nmin J
  have hbPos : ∀ᶠ k in atTop, HasCommonBaseRow I rPos p L hj₀ K k :=
    hBasePos.mono fun k hk R hR => zeroTail_selected_base_marker_mono_cutoff (le_max_left _ _) (hk R hR)
  have hbNeg : ∀ᶠ k in atTop, HasCommonBaseRow I rNeg p L hj₀ K k :=
    hBaseNeg.mono fun k hk R hR => zeroTail_selected_base_marker_mono_cutoff (le_max_right _ _) (hk R hR)
  filter_upwards [hbPos,hbNeg,selected_mask_input_form_eventually I rPos p,selected_mask_input_form_eventually I rNeg p,
    selected_coefficient_orders_eventually_zero_tail I rPos p Nmin hL J,selected_coefficient_orders_eventually_zero_tail I rNeg p Nmin hL J]
    with k hp hm hFp hFm hOp hOm
  intro sign hsign
  rcases sq_eq_one_iff.mp hsign with h|h
  · subst sign
    exact ⟨hFp,hp,hOp⟩
  · subst sign
    exact ⟨hFm,hm,hOm⟩

/-- The positive band diagonal for the same common order witnesses on
the global sign eventually selected by retained amplitude mass. -/
theorem selected_common_retained_diagonal_zero_tail (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j₀ : ℕ} (hj : 12287 ≤ j₀) (hJ : baseMaskErrorConstant L / j₀ < 1/98304)
    (T : ℕ → ℝ) (hT : ∀ J, 0 < T J) (Nmin : ℕ → ℕ) :
    let hj₀ : 0 < j₀ := by omega
    ∃ K₀ > 0, ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ sign : ℕ → ℝ, ∃ hsign : ∀ J, (sign J)^2=1,
      ∃ α : ℕ → ℝ, ∃ R : ℕ → Finset ℕ,
      let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
      (∀ J, 0 < α J ∧ α J ≤ 1 ∧ α J/T J ≤ 1/(J+1:ℝ) ∧
        (graphClipNorm (p (σ J)) (I (σ J)).pair (r'.s J)
          (smoothGraphMap (I (σ J)).dim ⟨r'.a J,(r'.smooth J).2.1⟩))^2 ≤ 4 ∧
        HasCommonBaseRow (I ∘ σ) r' (fun k => p (σ k)) L hj₀ K₀ J ∧
        ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrderZeroTail (I ∘ σ) r' (fun k => p (σ k)) (Nmin ∘ σ) L j J) ∧
      (∀ J, 7 ≤ J →
        (∀ i ∈ R J, r'.s J*(amplitudeLevel i)^2 ≤ α J) ∧
        (1/16 : ℝ≥0∞) ≤ ∑ i ∈ R J, ENNReal.ofReal (amplitudeLevel i)^2*
          (weighted (I (σ J)).ρ) {x | r'.a J x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) := by
  intro hj₀
  obtain ⟨K₀,hK₀,hReady⟩ := selected_common_orders_ready_zero_tail I r p hL hj hJ
  obtain ⟨σ,hσ,sign,hsign,α,R,hSel,hBand⟩ := actual_retained_band_diagonal I r T hT
    (HasCommonSignedReadyZeroTail I r p L hj₀ K₀ Nmin) (hReady Nmin)
  refine ⟨K₀,hK₀,σ,hσ,sign,hsign,α,R,?_,hBand⟩
  intro J
  obtain ⟨hα,hα₁,hαT,hO⟩ := hSel J
  obtain ⟨hForm,hBase,hTrunc⟩ := hO (sign J) (hsign J)
  exact ⟨hα,hα₁,hαT,hForm,hBase,hTrunc⟩


/-- The signed family is extracted from the previously established
coefficient approximants while retaining their actual four-column
error on the same choices of weak obstacles. -/
theorem physical_orders_from_coefficient_orders_zero_tail (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ)
    (Nmin : ℕ → ℕ) (L : NNReal) (J k : ℕ)
    (hOrd : ∀ j ∈ Finset.Icc 2 J, HasCoefficientOrderZeroTail I r p Nmin L j k) :
    let h := (I k).pair
    let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
    let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
    let hs := r.scale_pos k
    let ha := (r.smooth k).2.1
    ∃ O : CommonOrderObstacleFamily hn (p k) h hs ha L,
      (∀ j l, O.N j ≤ l → O.up j l=0 ∧ O.un j l=0) ∧
      ∀ j, ∀ hj' : j ∈ Finset.Icc 2 J,
        let P := coefficientOrderParameters L j
        let hr := mul_pos (half_pos P.ε_pos) hs
        let hj : 0 < j := by have := (Finset.mem_Icc.mp hj').1; omega
        let z := baseMaskGraph ha hj
        let q l := commonOrderResponse (hn := hn) (p := p k) (pair := h) hs ha j l
        let H l := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) (O.N j))
          (O.up j) (O.un j) l
        Nmin k ≤ O.N j ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel (O.N j)) ∧
          (∑ l : Fin (O.N j) × Fin 4, (graphClipNorm (p k) h (r.s k)
            (amplitudeErrorGraphs (amplitudeLevel l.1) (z l.1) (q l.1) (O.up j l.1)
              (O.un j l.1) (H l.1) l.2))^2) ≤ coefficientGraphError L j := by
  classical
  intro h _ hn hs ha
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
  have hh (j : ℕ) (hj : j ∈ Finset.Icc 2 J) : 0 < j := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  let P j := coefficientOrderParameters L j
  let q j l := commonOrderResponse (hn := hn) (p := p k) (pair := h) hs ha j l
  let good (j N : ℕ) (up un : ℕ → RoundDomain (I k).dim) :=
    (∀ l ≥ N,up l=0 ∧ un l=0) ∧
    (∀ l < N, PairedObstacleEquations hn (p k) h (r.s k) (P j).ε (q j l) (up l) (un l)) ∧
    ∀ hj : j ∈ Finset.Icc 2 J,
      let hr := mul_pos (half_pos (P j).ε_pos) hs
      let z := baseMaskGraph ha (hh j hj)
      let H l := physicalTailMarker hn (p k) h hr (2*(P j).θ) (Finset.Ico ((j+1)/2) N) up un l
      Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
        (∑ l : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
          (amplitudeErrorGraphs (amplitudeLevel l.1) (z l.1) (q j l.1) (up l.1)
            (un l.1) (H l.1) l.2))^2) ≤ coefficientGraphError L j
  have hGood (j : ℕ) : ∃ N up un, good j N up un := by
    by_cases hj : j ∈ Finset.Icc 2 J
    · obtain ⟨hj₀,N,hN,hTop,up,un,hZero,hEq,_,hErr⟩ := hOrd j hj
      have he (l : ℕ) : q j l =
          actualAmplitudeResponse hn (p k) h.1.continuous hs (baseMaskGraph ha hj₀ l) (retainedMaskLabel l) := by
        simp only [q,commonOrderResponse,dite_eq_left hj₀]
      refine ⟨N,up,un,hZero,?_,fun _ => ⟨hN,hTop,?_⟩⟩
      · simp only [he]
        exact hEq
      · simp only [he]
        exact hErr
    · refine ⟨0,fun _ => 0,fun _ => 0,fun _ _ => ⟨rfl,rfl⟩,?_,fun he => (hj he).elim⟩
      exact fun _ hL => (Nat.not_lt_zero _ hL).elim
  choose N up un hGood using hGood
  refine ⟨⟨N,up,un,fun j => (hGood j).2.1⟩,fun j => (hGood j).1,?_⟩
  intro j hj
  dsimp only
  exact (hGood j).2.2 hj

end YauGap.Endpoint

namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology
set_option maxHeartbeats 2200000 in
/-- Select exactly the physical retained rows on one late signed input.
The same obstacle family carries every full coefficient budget and all
original positive-mass base markers. -/
theorem selected_recovery_physical_row_zero_tail
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ)
    (Nmin : ℕ→ℕ) (L : NNReal) {j J k : ℕ} (hj : 2≤j) (hjJ : j≤J)
    {K T α : ℝ} (hK : 0<K) (hT : 0<T) (hTs : T≤1/4) (hα : 0≤α)
    (hBase : HasCommonBaseRow I r p L (zero_lt_two.trans_le hj) K k)
    (hOrd : ∀ j∈Finset.Icc 2 J,HasCoefficientOrderZeroTail I r p Nmin L j k)
    (hTop : ∀ᵐ x ∂weighted (I k).ρ,|r.a k x|<amplitudeLevel (Nmin k))
    (R₀ : Finset ℕ) (hR₀ : ∀ i∈R₀,r.s k*(amplitudeLevel i)^2≤α)
    (hRmass : (1/16:ℝ≥0∞)≤∑ i∈R₀,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hTU : 2*T≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
    let h := (I k).pair
    let a := smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩
    let b := smoothGraphMap (I k).dim ⟨r.b k,(r.smooth k).2.2.1⟩
    let d := smoothGraphMap (I k).dim ⟨r.c₂ k,(r.smooth k).2.2.2⟩
    let M := actualAmplitudeMajorant hn (p k) h (r.scale_pos k) a b d
    ∃ O : CommonOrderObstacleFamily hn (p k) h (r.scale_pos k) (r.smooth k).2.1 L,
      (∀ j l, O.N j≤l → O.up j l=0 ∧ O.un j l=0) ∧
      (∀ j∈Finset.Icc 2 J,O.hasCoefficientBudget (Nmin k) j) ∧
      ∃ R : Finset ℕ,
        (R⊆R₀) ∧
        (∀ i∈R,i<Nmin k) ∧
        (∀ i∈R,i<O.N j) ∧
        (∀ i∈R,r.s k*(amplitudeLevel i)^2≤α) ∧
        ∃ hq : ∀ i∈R,∃ z∈commonOrderIndices J i O.N,weightedH2Value (p k) (O.source z).q≠0,
        ∃ Q : ℕ→CommonPhysicalSources hn (p k) h (r.s k) (ℕ×(ℕ×Bool)),
          (∀ i (hi : i∈R),Q i=(O.physicalSources J i c hc (hq i hi)).pruneZero) ∧
          (∀ i∈R,0<weighted (I k).ρ (O.retainedMarker j i (weightedH2Value (p k) M) K)) ∧
          let ctx i := O.retainedContext j i (weightedH2Value (p k) M) (Q i)
          let m := commonActivatedMass (I k).ρ R T K ctx
          let w := c j*(1/4:ℝ)^4
          let H := (3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
          ENNReal.ofReal (Real.log 2/96)*(1/32:ℝ≥0∞)≤
            m+ENNReal.ofReal (Real.log 2/96)*ENNReal.ofReal (6*α/(T*w)) ∧ m≤12*H := by
  intro hn h a b d M
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
  obtain ⟨O,hZero,hO⟩ := physical_orders_from_coefficient_orders_zero_tail I r p Nmin L J k hOrd
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hjJ⟩
  have hCo (j' : ℕ) (hi : j'∈Finset.Icc 2 J) : O.hasCoefficientBudget (Nmin k) j' := by
    refine ⟨zero_lt_two.trans_le (Finset.mem_Icc.mp hi).1,?_⟩
    exact hO j' hi
  let R := R₀.filter (fun i=>i<Nmin k)
  have hSub : R⊆R₀ := Finset.filter_subset _ _
  have hR (i : ℕ) (hi : i∈R) : i<Nmin k := (Finset.mem_filter.mp hi).2
  have hR' (i : ℕ) (hi : i∈R) : i<O.N j := (hR i hi).trans_le (hO j hj').1
  have hM0 : (1/16:ℝ≥0∞)≤∑ i∈R,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)} := by
    exact hRmass.trans_eq (retained_amplitude_trim (weighted (I k).ρ) (r.a k) (Nmin k) R₀ hTop).symm
  have hBase' := hBase R hM0
  have hNorm : (∫⁻ x,ENNReal.ofReal ((r.a k x)^2) ∂weighted (I k).ρ)=1 := by
    have hInt : Integrable (fun x=>r.a k x^2) (weighted (I k).ρ) :=
      h.2.2.1.integrable ((r.smooth k).2.1.continuous.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>sq_nonneg _)]
    change ENNReal.ofReal (massSq (weighted (I k).ρ) (r.a k))=1
    rw [r.unit_mass k,ENNReal.ofReal_one]
  obtain ⟨S,hS,hq,Q,hQ,hPos,hRet,hMass⟩ := O.retained_activation_mass hj' R hR'
    (weightedH2Value (p k) M) hK hT hTs hα (fun i hi=>hR₀ i (hSub hi)) hNorm
      hBase' c hc hTU
  exact ⟨O,hZero,hCo,S,hS.trans hSub,fun i hi=>hR i (hS hi),fun i hi=>hR' i (hS hi),
    fun i hi=>hR₀ i (hSub (hS hi)),hq,Q,hQ,hPos,hMass⟩


variable (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
  (p : ∀ k,RoundDensityBounds (I k).ρ)
set_option maxHeartbeats 2200000 in
theorem choose_recovery_retained_selection_zero_tail
    (Nmin : ℕ→ℕ) (L : NNReal) {j J k : ℕ} (hj : 2≤j) (hjJ : j≤J)
    {K T α : ℝ} (hK : 0<K) (hT : 0<T) (hTs : T≤1/4) (hα : 0≤α)
    (hBase : HasCommonBaseRow I r p L (zero_lt_two.trans_le hj) K k)
    (hOrd : ∀ j∈Finset.Icc 2 J,HasCoefficientOrderZeroTail I r p Nmin L j k)
    (hTop : ∀ᵐ x ∂weighted (I k).ρ,|r.a k x|<amplitudeLevel (Nmin k))
    (R₀ : Finset ℕ) (hR₀ : ∀ i∈R₀,r.s k*(amplitudeLevel i)^2≤α)
    (hRmass : (1/16:ℝ≥0∞)≤∑ i∈R₀,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hTU : 2*T≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    ∃ P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc,
      ∀ j l, P.O.N j≤l → P.O.up j l=0 ∧ P.O.un j l=0 := by
  obtain ⟨O,hZero,hO,R,hSub,hNmin,hN,hLow,hq,Q,hQ,hPos,hMass⟩ :=
    selected_recovery_physical_row_zero_tail I r p Nmin L hj hjJ hK hT hTs hα hBase hOrd hTop R₀ hR₀ hRmass c hc hTU
  exact ⟨⟨O,hO,R,hNmin,hN,hLow,hq,Q,hQ,hPos,hMass⟩,hZero⟩


set_option maxHeartbeats 3500000 in
/-- Positive activated mass on the same actual signed common diagonal.
The physical weights and times are fixed before the diagonal. Returned
obstacle fields belong to all finite coefficient orders and may be used
for the subsequent phase proof. -/
theorem selected_recovery_diagonal_zero_tail
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 12287≤j) (hJ : baseMaskErrorConstant L / j < 1/98304)
    (c T : ℕ→ℝ) (hc : ∀ j,0<c j) (hT : ∀ J,0<T J)
    (hTL : Tendsto T atTop (𝓝 0))
    (hTU : ∀ J,2*T J≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    ∃ Nmin : ℕ→ℕ,∃ K>0,∃ σ : ℕ→ℕ,∃ hσ : StrictMono σ,∃ sign : ℕ→ℝ,
      ∃ hsign : ∀ J,sign J^2=1,∃ α : ℕ→ℝ,
      let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
      let p' := fun k=>p (σ k)
      ∀ᶠ J in atTop,
        0<α J ∧ α J≤1 ∧ α J/T J≤1/(J+1:ℝ) ∧ j≤J ∧ T J≤1/4 ∧
        (graphClipNorm (p' J) (I (σ J)).pair (r'.s J)
          (smoothGraphMap (I (σ J)).dim ⟨r'.a J,(r'.smooth J).2.1⟩))^2≤4 ∧
        ∃ P : RecoveryRetainedSelection (I∘σ) r' p' L (Nmin∘σ) j J J K (T J) (α J) c hc,
          (∀ j l,P.O.N j≤l → P.O.up j l=0 ∧ P.O.un j l=0) ∧
          ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞)≤P.list.mass ∧
          P.list.mass≤12*((3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)) := by
  obtain ⟨Nmin,hTop⟩ := common_selected_upper_index I r
  obtain ⟨K,hK,σ,hσ,sign,hsign,α,R₀,hSel,hBand⟩ := selected_common_retained_diagonal_zero_tail I r p hL hj hJ T hT Nmin
  let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
  let p' := fun k=>p (σ k)
  let w := c j*(1/4:ℝ)^4
  have hw : 0<w := mul_pos (hc j) (by norm_num)
  have hsignAbs (J : ℕ) : |sign J|=1 := by
    rcases sq_eq_one_iff.mp (hsign J) with h|h <;> rw [h] <;> norm_num
  have hTop' (J : ℕ) : ∀ᵐ x ∂weighted (I (σ J)).ρ,|r'.a J x|<amplitudeLevel (Nmin (σ J)) := by
    filter_upwards [hTop (σ J)] with x hx
    change |sign J*r.a (σ J) x|<_
    rw [abs_mul,hsignAbs J,one_mul]
    exact hx
  have hSmallL : Tendsto (fun J : ℕ=>(6/w)*(1/(J+1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (6/w)
  refine ⟨Nmin,K,hK,σ,hσ,sign,hsign,α,?_⟩
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop 7,
      hTL.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
      hSmallL.eventually_lt_const (show (0:ℝ)<1/64 by norm_num)] with J hjJ h7 hTs hSmall
  obtain ⟨hα,hα₁,hαT,hForm,hBase,hOrd⟩ := hSel J
  obtain ⟨hLow,hMass⟩ := hBand J h7
  have hj₂ : 2≤j := by omega
  have hOrd' (k : ℕ) (hk : k∈Finset.Icc 2 J) :
      HasCoefficientOrderZeroTail (I∘σ) r' p' (Nmin∘σ) L k J :=
    hOrd k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,(Finset.mem_Icc.mp hk).2⟩)
  have hαSmall : 6*α J/(T J*w)≤1/64 := by
    have hEq : 6*α J/(T J*w)=(6/w)*(α J/T J) := by
      field_simp [(hT J).ne',hw.ne']
      <;> ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hαT (div_nonneg (by norm_num) hw.le)).trans hSmall.le
  obtain ⟨P,hZero⟩ := choose_recovery_retained_selection_zero_tail (I∘σ) r' p' (Nmin∘σ) L hj₂ hjJ
    hK (hT J) hTs.le hα.le hBase hOrd' (hTop' J) (R₀ J) hLow hMass c hc (hTU J)
  exact ⟨hα,hα₁,hαT,hjJ,hTs.le,hForm,P,hZero,P.list_bounds hαSmall⟩


private theorem zeroTail_tensor_cost_transport {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
    {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s T h : ℝ}
    {X Y : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))} {f : ℝ→ℝ}
    (e : X=Y) (Z : CommonOrderSquareTensorData (T:=T) (h:=h) X f) :
    (e ▸ Z : CommonOrderSquareTensorData (T:=T) (h:=h) Y f).cost=Z.cost := by
  subst Y
  rfl

set_option maxHeartbeats 8000000 in
/-- Choose the single actual common tail with all the earlier recovery
requirements already verified, including the shared physical M6/M18/M25
cost. This witnesses an activated mass bounded away from zero. -/
theorem exists_recovery_selected_tail_zero_tail
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 12287≤j) (hJ : baseMaskErrorConstant L / j < 1/98304)
    {c₀ ci Ci C₀ : ℝ} (hc₀ : 0<c₀) (hci : c₀<ci) (hii : ci≤Ci) (hCi : Ci<C₀)
    (hcW : c₀≤1/8) (hCW : 16≤C₀)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ v,|f v|≤1)
    (hSupp : ∀ v∉Icc ci Ci,f v=0) {Lf : ℝ} (hLf : 0≤Lf) (hLd : ∀ v,|deriv f v|≤Lf) :
    ∃ (c T : ℕ→ℝ) (Pgrad Ptens Pvol : ℝ) (hc : ∀ j,0<c j ∧ c j≤1),
      0<Pgrad ∧ 0<Ptens ∧ 0≤Pvol ∧
      ∃ Nmin : ℕ→ℕ,∃ K>0,∃ σ : ℕ→ℕ,∃ hσ : StrictMono σ,∃ sign : ℕ→ℝ,
        ∃ hsign : ∀ J,sign J^2=1,∃ α : ℕ→ℝ,∃ V≥0,∃ D≥0,∃ B₀≥0,∃ E>0,
          let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
          ∃ Q : RecoverySelectedTail (I∘σ) r' (fun k=>p (σ k)) L (Nmin∘σ) j K c T α
            (fun j=>(hc j).1) f Pgrad Ptens Pvol V D B₀ E,
            ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0 := by
  obtain ⟨c,T,Pgrad,Ptens,Pvol,hc,hPgt,hPti,hPvo,hTL,hT,hCosts⟩ :=
    actual_common_order_gradient_tensor_volume L hL hc₀ hci hii hCi hf hfC hF hSupp hLf hLd
  let hc' : ∀ j,0<c j := fun j=>(hc j).1
  obtain ⟨Nmin,K,hK,σ,hσ,sign,hsign,α,hSel⟩ :=
    selected_recovery_diagonal_zero_tail I r p hL hj hJ c T hc' (fun J=>(hT J).1) hTL (fun J=>(hT J).2.2.1)
  let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
  let p' := fun k=>p (σ k)
  let I' := I∘σ
  obtain ⟨W,hW,hMaj⟩ := selected_clipping_majorant I' r' p'
  have hBgraph := selected_recovery_b_form_bound I' r' p'
  let V := max (W^2) (3*B+1)
  have hV : 0≤V := (sq_nonneg W).trans (le_max_left _ _)
  have hMj : ∀ᶠ J in atTop,(graphClipNorm (p' J) (I' J).pair (r'.s J)
    (recoverySelectedMajorant I' r' p' J))^2≤V := by
    filter_upwards [hMaj] with J h
    have hN : 0≤graphClipNorm (p' J) (I' J).pair (r'.s J) (recoverySelectedMajorant I' r' p' J) :=
      Real.sqrt_nonneg _
    exact (pow_le_pow_left₀ hN h.1 2).trans (le_max_left _ _)
  have hBj : ∀ᶠ J in atTop,(graphClipNorm (p' J) (I' J).pair (r'.s J)
      (smoothGraphMap (I' J).dim ⟨r'.b J,(r'.smooth J).2.2.1⟩))^2≤V :=
    hBgraph.mono fun _ h=>h.trans (le_max_right _ _)
  obtain ⟨D,hD,B₀,hB₀,E,hE,hReady⟩ :=
    selected_recovery_detector_uniform L j (by omega) c hc' hK hV hPgt.le hPvo hL
  obtain ⟨q,hq⟩ := eventually_atTop.1 (hSel.and (hMj.and hBj))
  have hl (k : ℕ) := hq (k+q) (by omega)
  have hr (k : ℕ) := (hl k).1.2.2.2.2.2.2
  choose row hZero hPos hMass using hr
  let R (k : ℕ) := row k
  have hNorm (k : ℕ) := (hl k).1.2.2.2.2.2.1
  have hKCost (k : ℕ) := hCosts (zero_lt_two.trans_le (I' (k+q)).dim_ge) (I' (k+q)).dim_ge
    (r'.scale_pos (k+q)) (r'.smooth (k+q)).2.1 (hNorm k) (R k).O (k+q) (R k).indices (R k).hq
  have hGradVol (k : ℕ) := recovery_shared_schedule_row_bounds (R k).O (k+q) (R k).indices c hc'
      (R k).hq (R k).Q (R k).hQ hcW hCW (hKCost k).1 (hKCost k).2.1
  have hHorizon (k : ℕ) := recovery_shared_horizon_ranges (R k).O (k+q) (R k).indices c hc'
    (R k).hq (R k).Q (R k).hQ hcW hCW (hT (k+q)).1 (hT (k+q)).2.2.1
      (hT (k+q)).2.2.2.1 (hT (k+q)).2.2.2.2
  refine ⟨c,T,Pgrad,Ptens,Pvol,hc,hPgt,hPti,hPvo,Nmin,K,hK,σ,hσ,sign,hsign,α,V,hV,D,hD,B₀,hB₀,E,hE,?_⟩
  refine ⟨⟨q,R,(fun k=>(hl k).1.2.2.2.1),
    (fun k=>⟨(hT (k+q)).1,(hl k).1.2.2.2.2.1⟩),hTL,
    (fun k=>⟨(hl k).1.1,(hl k).1.2.1,(hl k).1.2.2.1⟩),hNorm,
    (fun k=>(hl k).2.1),(fun k=>(hl k).2.2),
    (fun k=>(hHorizon k).1),(fun k=>(hHorizon k).2.1),(fun k=>(hHorizon k).2.2),
    (fun k=>(hGradVol k).1),(fun k=>(hGradVol k).2),?_,hPos,hMass,?_⟩,hZero⟩
  · intro k h hh
    obtain ⟨Z,hZ⟩ := (hKCost k).2.2 h hh
    let F (i : {i // i∈(R k).indices}) :=
      (R k).O.physicalSources (k+q) i.1 c hc' ((R k).hq i.1 i.2)
    have hEq (i : {i // i∈(R k).indices}) : ((R k).Q i.1)=(F i).pruneZero := (R k).hQ i.1 i.2
    let Z' (i : {i // i∈(R k).indices}) : CommonOrderSquareTensorData (T:=T (k+q)) (h:=h) ((R k).Q i.1) f :=
      (hEq i).symm ▸ Z i
    refine ⟨Z',?_⟩
    refine le_trans ?_ hZ
    apply Finset.sum_le_sum
    intro i hi
    have he : (Z' i).cost=(Z i).cost := by
      exact zeroTail_tensor_cost_transport (hEq i).symm (Z i)
    rw [he]
  · intro k
    exact Classical.choice (hReady I' r' p' (Nmin∘σ) (hl k).1.2.2.2.1
      (hT (k+q)).1 (hT (k+q)).2.1 (R k) (hHorizon k).1 (hHorizon k).2.2
        (hNorm k) (hl k).2.1 (hl k).2.2 (hGradVol k).2 (hGradVol k).1)

end YauGap.Recovery
