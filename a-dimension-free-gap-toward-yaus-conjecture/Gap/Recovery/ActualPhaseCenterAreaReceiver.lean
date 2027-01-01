module
public import Gap.Recovery.ActualPhaseCenterRestriction
public import Gap.Recovery.ActualPhaseP23Tail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison Transfer
open scoped ENNReal ContDiff NNReal InnerProductSpace Topology
set_option maxHeartbeats 3000000

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- True P25 center sets formed with the actual restricted common
obstacle law and the physical threshold ηs/t. -/
def phaseSelectedCenterSet (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (W : ℕ→Amb (I k).dim→ℝ) (ε η : ℝ) (i : ℕ) : Set (ℝ×Amb (I k).dim) :=
  actualPhaseExceptionalCenters (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A ε η (r.s k)
    (actualPhaseRestrictedWeight (P.Q i) (W i))

theorem phaseSelectedCenterSet_measurable
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (ε η : ℝ) (i : ℕ) : MeasurableSet (phaseSelectedCenterSet P W ε η i) :=
  actualPhaseExceptionalCenters_measurable _ (I k).pair ε η (r.s k)
    (actualPhaseRestrictedWeight_measurable (P.Q i) (r.scale_pos k).le (hW i))

/-- Conditional receiver for the exact remaining M13 fixed-fraction
mixed-angle bracket. It converts the true variance bad centers to
P23's actual uniform area cost, with no pointwise angular assumption.
The law identity is included to bind W to the known physical source. -/
theorem actual_phase_selected_center_area_budget
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hWide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (_hLaw : ∀ i,raw ((I k).ρ*W i)=(P.Q i).law)
    {ε η Cang : ℝ} (hε : 0<ε) (hη : 0<η) (hC : 0≤Cang)
    (hAngle : recoveryBracket P.indices P.list.weight T (fun i t=>
      ENNReal.ofReal (RoundNormal.angularI (I k).dim (zero_lt_two.trans_le (I k).dim_ge)
        (I k).ρ (I k).A (2*(ε*t)) ((actualPhaseRestrictedWeight (P.Q i) (W i) t)∘radial (I k).dim)
        ((W i)∘radial (I k).dim)))≤ENNReal.ofReal (r.s k*Cang)) :
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
        (phaseCenterAreaCost (r.s k) (phaseSelectedCenterSet P W ε η) i t))≤ENNReal.ofReal (Cang/η^2) := by
  let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
  let s := r.s k
  have hs : 0<s := r.scale_pos k
  let F i (t : ℝ) := ENNReal.ofReal (RoundNormal.angularI (I k).dim hn
        (I k).ρ (I k).A (2*(ε*t)) ((actualPhaseRestrictedWeight (P.Q i) (W i) t)∘radial (I k).dim)
        ((W i)∘radial (I k).dim))
  let q := ENNReal.ofReal (1/(η^2*s))
  have hq : 0≤1/(η^2*s) := by positivity
  -- The Borel angular representative is used only on actual log times.
  have hG (i : ℕ) (hi : i∈P.indices) :
      ∃ G : ℝ→ℝ≥0∞,Measurable G ∧ ∀ t∈Ioc 0 T,F i t=G t := by
    have m := actualPhaseCenterBump_mask (P.Q i) (hWide i hi)
    obtain ⟨In,Jn,hIn,hJn,hEq⟩ := common_angle_pair_borel (P.Q i) (hW i) m
    refine ⟨fun t=>In (t,2*(ε*t)),hIn.comp (measurable_id.prodMk
      ((measurable_id.const_mul ε).const_mul 2)),?_⟩
    intro t ht
    exact (hEq t ht (2*(ε*t))).1.symm
  have hG' : ∀ i,∃ G : ℝ→ℝ≥0∞,Measurable G ∧ (i∈P.indices→∀ t∈Ioc 0 T,F i t=G t) := by
    intro i
    by_cases hi : i∈P.indices
    · obtain ⟨G,hm,he⟩ := hG i hi
      exact ⟨G,hm,fun _=>he⟩
    · exact ⟨0,measurable_const,fun h=>False.elim (hi h)⟩
  choose G hGm hGe using hG'
  have hb : recoveryBracket P.indices P.list.weight T G≤ENNReal.ofReal (s*Cang) := by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=F) ?_).trans hAngle
    intro i hi
    filter_upwards [ae_time T] with t ht
    exact (hGe i hi t ht).ge
  have hPoint (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T) :
      ENNReal.ofReal (phaseCenterAreaCost s (phaseSelectedCenterSet P W ε η) i t)≤q*G i t := by
    let U := actualPhaseRestrictedWeight (P.Q i) (W i)
    have hMask := (actualPhaseCenterBump_mask (P.Q i) (hWide i hi)).mask t ht
    have hU : Charge (U t) := (hW i).mul hMask.charge
    obtain ⟨M,hM⟩ := hU.bdd
    have hArea := actual_phase_exceptional_center_cost hn (I k).pair hε hη hs ht.1
      (actualPhaseRestrictedWeight_measurable (P.Q i) hs.le (hW i)) hM hU.pos
    have hLe := actual_center_self_angle_le_mixed (hn:=hn) (p k) (I k).pair (hW i) hU
      (fun x hx=>mul_le_of_le_one_right ((hW i).pos x hx) (hMask.sup x hx)) (2*(ε*t))
    have hBound := ENNReal.ofReal_le_ofReal hArea
    change _≤ENNReal.ofReal (RoundNormal.angularI (I k).dim hn (I k).ρ (I k).A (2*(ε*t))
      ((U t)∘radial (I k).dim) ((U t)∘radial (I k).dim)/(η^2*s)) at hBound
    have hd (a : ℝ) : a/(η^2*s)=(1/(η^2*s))*a := by ring
    rw [hd,ENNReal.ofReal_mul hq] at hBound
    have hRes := hBound.trans (mul_le_mul_of_nonneg_left hLe (show (0:ℝ≥0∞)≤q from bot_le))
    rw [← hGe i hi t ht]
    exact hRes
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>q*G i t) ?_).trans ?_
  · intro i hi
    filter_upwards [ae_time T] with t ht
    exact hPoint i hi t ht
  rw [recoveryBracket_const_mul _ _ _ (fun i _=>hGm i)]
  refine (mul_le_mul_of_nonneg_left hb (show (0:ℝ≥0∞)≤q from bot_le)).trans_eq ?_
  unfold q
  rw [← ENNReal.ofReal_mul hq]
  congr 1
  field_simp [hη.ne',hs.ne']

end YauGap.Recovery
