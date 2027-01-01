module
public import Gap.Recovery.ActualRecoverySelectedDetector
public import Gap.Recovery.ActualRecoveryDetectorReadyLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

/-- A complete uniform physical selection for the last proof: the same
base, all coefficient orders, every actual pruned component, one horizon,
and the original activated patch. The displacement theorem still has to
be proved on these very data. The tensor budget has its exact original
M:18 physical profile. -/
structure RecoverySelectedTail (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ) (L : NNReal)
    (Nmin : ℕ→ℕ) (j : ℕ) (K : ℝ) (c T α : ℕ→ℝ) (hc : ∀ j,0<c j)
    (f : ℝ→ℝ) (Pgrad Ptens Pvol V D B₀ E : ℝ) where
  offset : ℕ
  row : ∀ k,RecoveryRetainedSelection I r p L Nmin j (k+offset) (k+offset) K
      (T (k+offset)) (α (k+offset)) c hc
  hJ : ∀ k,j≤k+offset
  hT : ∀ k,0<T (k+offset) ∧ T (k+offset)≤1/4
  hTL : Tendsto T atTop (𝓝 0)
  hα : ∀ k,0<α (k+offset) ∧ α (k+offset)≤1 ∧ α (k+offset)/T (k+offset)≤1/((↑(k+offset):ℝ)+1)
  hNorm : ∀ k,(graphClipNorm (p (k+offset)) (I (k+offset)).pair (r.s (k+offset))
      (smoothGraphMap (I (k+offset)).dim ⟨r.a (k+offset),(r.smooth (k+offset)).2.1⟩))^2≤4
  hM : ∀ k,(graphClipNorm (p (k+offset)) (I (k+offset)).pair (r.s (k+offset))
      (recoverySelectedMajorant I r p (k+offset)))^2≤V
  hB : ∀ k,(graphClipNorm (p (k+offset)) (I (k+offset)).pair (r.s (k+offset))
      (smoothGraphMap (I (k+offset)).dim ⟨r.b (k+offset),(r.smooth (k+offset)).2.2.1⟩))^2≤V
  wide : ∀ k,∀ i∈(row k).indices,Transport.Range ((row k).Q i) (1/256) 64 (T (k+offset))
  normal : ∀ k,∀ i∈(row k).indices,Transport.Range ((row k).Q i) (1/8) 16 (T (k+offset))
  smallTail : ∀ k,∀ i∈(row k).indices,(2/3:ℝ)*(T (k+offset)^96/((row k).Q i).U^144)≤(1/8)/2
  gradient : ∀ k,(∑ i∈(row k).indices,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 (r.s (k+offset)) ((row k).Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy ((row k).Q i) t x)
          ∂((row k).Q i).law ∂logTime (T (k+offset))))≤ENNReal.ofReal Pgrad
  volume : ∀ k,(∑ i∈(row k).indices,ENNReal.ofReal (amplitudeLevel i)^2*
      ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*((row k).Q i).volumeBandBudget))≤ENNReal.ofReal Pvol
  tensors : ∀ k,∀ h∈Ioc (0:ℝ) 1,
      ∃ Z : ∀ i : {i // i∈(row k).indices}, CommonOrderSquareTensorData
        (T:=T (k+offset)) (h:=h) ((row k).Q i.1) f,
        (∑ i∈(row k).indices.attach,(amplitudeLevel i.1)^2*(Z i).cost)≤r.s (k+offset)*Ptens
  positiveMass : ∀ k,ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞)≤(row k).list.mass
  boundedMass : ∀ k,(row k).list.mass≤12*((3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48))
  ready : ∀ k,RecoveryDetectorReady (row k).list (zero_lt_two.trans_le (I (k+offset)).dim_ge)
      (I (k+offset)).A (row k).g (row k).V (row k).ψ (row k).β (row k).ε
      D B₀ (E*(row k).correctedCost) (row k).errorCost (E*((row k).correctedCost+T (k+offset)))

private theorem tensor_cost_transport {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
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
theorem exists_recovery_selected_tail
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
          Nonempty (RecoverySelectedTail (I∘σ) r' (fun k=>p (σ k)) L (Nmin∘σ) j K c T α
            (fun j=>(hc j).1) f Pgrad Ptens Pvol V D B₀ E) := by
  obtain ⟨c,T,Pgrad,Ptens,Pvol,hc,hPgt,hPti,hPvo,hTL,hT,hCosts⟩ :=
    actual_common_order_gradient_tensor_volume L hL hc₀ hci hii hCi hf hfC hF hSupp hLf hLd
  let hc' : ∀ j,0<c j := fun j=>(hc j).1
  obtain ⟨Nmin,K,hK,σ,hσ,sign,hsign,α,hSel⟩ :=
    selected_recovery_diagonal I r p hL hj hJ c T hc' (fun J=>(hT J).1) hTL (fun J=>(hT J).2.2.1)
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
  choose row hPos hMass using hr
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
    (fun k=>(hGradVol k).1),(fun k=>(hGradVol k).2),?_,hPos,hMass,?_⟩⟩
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
      exact tensor_cost_transport (hEq i).symm (Z i)
    rw [he]
  · intro k
    exact Classical.choice (hReady I' r' p' (Nmin∘σ) (hl k).1.2.2.2.1
      (hT (k+q)).1 (hT (k+q)).2.1 (R k) (hHorizon k).1 (hHorizon k).2.2
        (hNorm k) (hl k).2.1 (hl k).2.2 (hGradVol k).2 (hGradVol k).1)

end YauGap.Recovery
