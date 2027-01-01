module
public import Gap.Recovery.ActualRecoveryZeroTailSelection
public import Gap.Recovery.ActualPhaseP31CostSchedule

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Comparison Heat
open scoped ENNReal ContDiff NNReal Topology

private theorem p31_tensor_cost_transport {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
    {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s T h : ℝ}
    {X Y : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))} {f : ℝ→ℝ}
    (e : X=Y) (Z : CommonOrderSquareTensorData (T:=T) (h:=h) X f) :
    (e ▸ Z : CommonOrderSquareTensorData (T:=T) (h:=h) Y f).cost=Z.cost := by
  subst Y
  rfl

set_option maxHeartbeats 8000000 in
/-- Keep the original wide-band M6 bound alongside the same selected tail, exact zero tails, M13 and M18. No property is added to an arbitrary preselected row. -/
theorem exists_recovery_selected_tail_P31_full_cost
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 12287≤j) (hJ : baseMaskErrorConstant L / j < 1/98304)
    {c₀ ci Ci C₀ : ℝ} (hc₀ : 0<c₀) (hci : c₀<ci) (hii : ci≤Ci) (hCi : Ci<C₀)
    (hcW : c₀≤1/8) (hCW : 16≤C₀)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ v,|f v|≤1)
    (hSupp : ∀ v∉Icc ci Ci,f v=0) {Lf : ℝ} (hLf : 0≤Lf) (hLd : ∀ v,|deriv f v|≤Lf)
    (hcB : c₀<1/256) (hCB : 64<C₀) (haB : 4*c₀≤C₀/96) :
    ∃ (c T : ℕ→ℝ) (Pgrad Ptens Pvol Pang : ℝ) (hc : ∀ j,0<c j ∧ c j≤1),
      0<Pgrad ∧ 0<Ptens ∧ 0≤Pvol ∧ 0<Pang ∧
      ∃ Nmin : ℕ→ℕ,∃ K>0,∃ σ : ℕ→ℕ,∃ hσ : StrictMono σ,∃ sign : ℕ→ℝ,
        ∃ hsign : ∀ J,sign J^2=1,∃ α : ℕ→ℝ,∃ V≥0,∃ D≥0,∃ B₀≥0,∃ E>0,
          let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
          ∃ Q : RecoverySelectedTail (I∘σ) r' (fun k=>p (σ k)) L (Nmin∘σ) j K c T α
            (fun j=>(hc j).1) f Pgrad Ptens Pvol V D B₀ E,
            (∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0) ∧
            (∀ k i,i∈(Q.row k).indices→∀ᵐ x∂round ((I∘σ) (k+Q.offset)).dim,((Q.row k).Q i).weight x≤2) ∧
            (∀ k,(∑ i∈(Q.row k).indices,(amplitudeLevel i)^2*(∑ z∈((Q.row k).Q i).indices,((Q.row k).Q i).c z*
              ∫ x,componentFisherBase (((Q.row k).Q i).component z) x ∂weighted ((I∘σ) (k+Q.offset)).ρ))≤72) ∧
            (∀ k,(∑ i∈(Q.row k).indices,(amplitudeLevel i)^2*(∑ z∈((Q.row k).Q i).indices,((Q.row k).Q i).c z*
              (((Q.row k).Q i).component z).M^2*
              ∫ x,chargeDefectDensity ((I∘σ) (k+Q.offset)).ρ (weightedH2Value (p (σ (k+Q.offset))) (((Q.row k).Q i).component z).q)
                ((I∘σ) (k+Q.offset)).A x∂round ((I∘σ) (k+Q.offset)).dim))≤r'.s (k+Q.offset)*72) ∧
            (∀ k,(∑ i∈(Q.row k).indices,ENNReal.ofReal (amplitudeLevel i)^2*
              (∫⁻ t,∫⁻ x in centralBand c₀ C₀ (r'.s (k+Q.offset)) ((Q.row k).Q i).scale t,
              ENNReal.ofReal (commonNormalizedScaleStressEnergy ((Q.row k).Q i) t x)
                ∂((Q.row k).Q i).law ∂logTime (T (k+Q.offset))))≤ENNReal.ofReal Pgrad) ∧
            (∀ k,∀ η∈Ioc (0:ℝ) 1,
              ∀ W : {i // i∈(Q.row k).indices}→Amb ((I∘σ) (k+Q.offset)).dim→ℝ,
                (∀ i,Charge (W i) ∧ W i =ᵐ[weighted ((I∘σ) (k+Q.offset)).ρ] ((Q.row k).Q i.1).weight ∧
                  raw (((I∘σ) (k+Q.offset)).ρ*W i)=((Q.row k).Q i.1).law) →
                (∑ i∈(Q.row k).indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
                  mixedTime (T (k+Q.offset)) η (RoundNormal.angularI ((I∘σ) (k+Q.offset)).dim
                    (zero_lt_two.trans_le ((I∘σ) (k+Q.offset)).dim_ge) ((I∘σ) (k+Q.offset)).ρ ((I∘σ) (k+Q.offset)).A)
                    (W i) (W i) (commonScaleFactor ((Q.row k).Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2)))≤
                        ENNReal.ofReal (Pang*r'.s (k+Q.offset)) ∧
                (∑ i∈(Q.row k).indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
                  mixedTime (T (k+Q.offset)) η (RoundNormal.angularIHat ((I∘σ) (k+Q.offset)).dim
                    (zero_lt_two.trans_le ((I∘σ) (k+Q.offset)).dim_ge) ((I∘σ) (k+Q.offset)).ρ ((I∘σ) (k+Q.offset)).A)
                    (W i) (W i) (commonScaleFactor ((Q.row k).Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2)))≤
                        ENNReal.ofReal (Pang*r'.s (k+Q.offset))) := by
  obtain ⟨c,T,Pgrad,Ptens,Pvol,Pang,hc,hPgt,hPti,hPvo,hPang,hTL,hT,hCosts⟩ :=
    actual_common_order_P31_cost_schedule L hL hc₀ hci hii hCi hf hfC hF hSupp hLf hLd hcB hCB haB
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
  have hKCostFull (k : ℕ) := hCosts (zero_lt_two.trans_le (I' (k+q)).dim_ge) (I' (k+q)).dim_ge
    (r'.scale_pos (k+q)) (r'.smooth (k+q)).2.1 (hNorm k) (R k).O (k+q) (R k).indices (R k).hq
  have hKCost (k : ℕ) := (hKCostFull k).2.2.2
  have hGradVol (k : ℕ) := recovery_shared_schedule_row_bounds (R k).O (k+q) (R k).indices c hc'
      (R k).hq (R k).Q (R k).hQ hcW hCW (hKCost k).1 (hKCost k).2.1
  have hHorizon (k : ℕ) := recovery_shared_horizon_ranges (R k).O (k+q) (R k).indices c hc'
    (R k).hq (R k).Q (R k).hQ hcW hCW (hT (k+q)).1 (hT (k+q)).2.2.1
      (hT (k+q)).2.2.2.1 (hT (k+q)).2.2.2.2
  refine ⟨c,T,Pgrad,Ptens,Pvol,Pang,hc,hPgt,hPti,hPvo,hPang,Nmin,K,hK,σ,hσ,sign,hsign,α,V,hV,D,hD,B₀,hB₀,E,hE,?_⟩
  refine ⟨⟨q,R,(fun k=>(hl k).1.2.2.2.1),
    (fun k=>⟨(hT (k+q)).1,(hl k).1.2.2.2.2.1⟩),hTL,
    (fun k=>⟨(hl k).1.1,(hl k).1.2.1,(hl k).1.2.2.1⟩),hNorm,
    (fun k=>(hl k).2.1),(fun k=>(hl k).2.2),
    (fun k=>(hHorizon k).1),(fun k=>(hHorizon k).2.1),(fun k=>(hHorizon k).2.2),
    (fun k=>(hGradVol k).1),(fun k=>(hGradVol k).2),?_,hPos,hMass,?_⟩,hZero,?_,?_,?_,?_,?_⟩
  · intro k h hh
    obtain ⟨Z,hZ⟩ := (hKCost k).2.2.2 h hh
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
      exact p31_tensor_cost_transport (hEq i).symm (Z i)
    rw [he]
  · intro k
    exact Classical.choice (hReady I' r' p' (Nmin∘σ) (hl k).1.2.2.2.1
      (hT (k+q)).1 (hT (k+q)).2.1 (R k) (hHorizon k).1 (hHorizon k).2.2
        (hNorm k) (hl k).2.1 (hl k).2.2 (hGradVol k).2 (hGradVol k).1)
  · intro k i hi
    rw [(R k).hQ i hi]
    exact (hKCostFull k).1 ⟨i,hi⟩
  · intro k
    have h := (hKCostFull k).2.1
    let F (i:{i//i∈(R k).indices}) :=
      ((R k).O.physicalSources (k+q) i.1 c hc' ((R k).hq i.1 i.2)).pruneZero
    have hEq (i:{i//i∈(R k).indices}) : (R k).Q i.1=F i := (R k).hQ i.1 i.2
    rw [←Finset.sum_attach]
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEq i]
    rfl
  · intro k
    have h := (hKCostFull k).2.2.1
    let F (i:{i//i∈(R k).indices}) :=
      ((R k).O.physicalSources (k+q) i.1 c hc' ((R k).hq i.1 i.2)).pruneZero
    have hEq (i:{i//i∈(R k).indices}) : (R k).Q i.1=F i := (R k).hQ i.1 i.2
    rw [←Finset.sum_attach]
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEq i]
    rfl
  · intro k
    have h := (hKCost k).1
    let F (i : {i // i∈(R k).indices}) :=
      (R k).O.physicalSources (k+q) i.1 c hc' ((R k).hq i.1 i.2)
    have hEq (i:{i//i∈(R k).indices}): (R k).Q i.1=(F i).pruneZero := (R k).hQ i.1 i.2
    rw [←Finset.sum_attach]
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEq i]
  · intro k η hη W hW
    let F (i : {i // i∈(R k).indices}) :=
      (R k).O.physicalSources (k+q) i.1 c hc' ((R k).hq i.1 i.2)
    have hEq (i:{i//i∈(R k).indices}): (R k).Q i.1=(F i).pruneZero := (R k).hQ i.1 i.2
    have hW' (i:{i//i∈(R k).indices}): Charge (W i) ∧
      W i=ᵐ[weighted (I' (k+q)).ρ](F i).pruneZero.weight ∧
      raw ((I' (k+q)).ρ*W i)=(F i).pruneZero.law := by
      rw [←hEq i]; exact hW i
    have hh := (hKCost k).2.2.1 η hη W hW'
    -- Same actual row, merely transport the indexed source equality.
    simp_rw [hEq]
    exact hh

end YauGap.Recovery
