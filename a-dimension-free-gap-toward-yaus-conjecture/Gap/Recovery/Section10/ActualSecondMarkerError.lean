module

public import Gap.Recovery.Section10.ActualMarkerErrorBracket
public import Gap.Recovery.ActualPhaseSecondMarkerGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseSecondMarkerData
variable (D:ActualPhaseSecondMarkerData P δ C hδ)

/-- Use the actual jointly measurable second marker on the chosen rows.
Outside the retained index set the value is irrelevant to its measure. -/
def sec10F (x:ℕ×(ℝ×Amb (I k).dim)):ℝ:=
  if x.1∈P.indices then D.F x.1 x.2 else 0

theorem sec10F_measurable : Measurable D.sec10F:=by
  apply measurable_from_prod_countable_right
  intro i
  by_cases hi:i∈P.indices
  · simpa only [sec10F,hi,if_true] using (D.fields i hi).1
  · simp only [sec10F,hi,if_false];exact measurable_const

theorem sec10F_between (x:ℕ×(ℝ×Amb (I k).dim)):D.sec10F x∈Icc (0:ℝ) 1:=by
  unfold sec10F
  split_ifs with hi
  · exact (D.fields x.1 hi).2.2.2.2.1 x.2
  · norm_num

/-- Literal residual square of the jointly measurable physical marker F-w,
dominated by the actual P18 complete residual graph budget. -/
theorem sec10F_residual :
    (∫⁻x,ENNReal.ofReal ((D.sec10F x-P.sec10W x)^2)∂P.sec10AreaLaw)≤
      ENNReal.ofReal δ*ENNReal.ofReal C:=by
  let n:=(I k).dim
  let ρ:=(I k).ρ
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let U i t := D.domain i t
  let V:=weightedH2Value (p k)
  let Z:=roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k)
  let N:=roundGraphNormalDefect (I k).A (I k).pair.2.1.continuous (r.s k)
  have hm:Measurable (fun x=>ENNReal.ofReal ((D.sec10F x-P.sec10W x)^2)):=
    ((D.sec10F_measurable.sub P.sec10W_measurable).pow_const 2).ennreal_ofReal
  rw [RecoveryRetainedSelection.sec10AreaLaw,sec10RowAreaLaw_lintegral P.indices P.list.weight T τ hm]
  change recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal ((D.sec10F (i,t,x)-P.sec10W (i,t,x))^2)∂τ)≤_
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>ENNReal.ofReal (‖V (U i t)-D.W i t‖^2+(r.s k)⁻¹*
        (‖Z ((-δ) • U i t)‖^2+‖N ((-δ) • U i t)‖^2))) ?_).trans D.residualBudget
  intro i hi
  filter_upwards [] with t
  have hU:= (D.fields i hi).2.2.2.2.2.2.2 t
  have hW:= (D.fields i hi).2.2.2.2.2.2.1 t
  have hV:V (U i t)=ᵐ[τ] fun x=>D.F i (t,x):=D.domain_value_ae i hi t
  have hEq : (∫⁻x,ENNReal.ofReal ((D.sec10F (i,t,x)-P.sec10W (i,t,x))^2)∂τ)=
      ENNReal.ofReal (‖V (U i t)-D.W i t‖^2):=by
    rw [hilbert_Lp_normSq,ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (V (U i t)-D.W i t)).integrable_norm_pow (p:=2) (by norm_num))
      (Eventually.of_forall fun _=>sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hV,hW,Lp.coeFn_sub (V (U i t)) (D.W i t)] with x hx hy hz
    change (V (U i t)) x=D.F i (t,x) at hx
    change (D.W i t) x=P.sec10W (i,t,x) at hy
    change (V (U i t)-D.W i t) x=(V (U i t)) x-(D.W i t) x at hz
    rw [hz,hx,hy,Real.norm_eq_abs,sq_abs]
    simp only [sec10F,hi,if_true]
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity [(r.scale_pos k)]))

/-- The original initial error on this very P18 second marker is O(√δ),
using only the actual residual budget and P15 mass, with a fixed
frequency-independent coefficient. -/
theorem sec10F_initial_error
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφ1:∀x∈Icc (1/2:ℝ) 3,φ x=1)(hK:0<K):
    ∃ C₀≥0,∀{M:ℝ},0≤M→0≤C→P.list.mass≤ENNReal.ofReal M→
      (∫⁻x,ENNReal.ofReal (P.sec10U x*
        |risingCutoff (1/3) (2/3) (D.sec10F x)*φ (P.list.f x.1 x.2.2)-P.sec10U x|)
        ∂P.sec10AreaLaw)≤ENNReal.ofReal (C₀*(Real.sqrt M*Real.sqrt (δ*C))):=by
  obtain ⟨C₀,hC₀,hErr⟩:=P.sec10_initial_error_bracket hφ hφ1 hK
  refine ⟨C₀,hC₀,?_⟩
  intro M hM hC hMass
  apply hErr D.sec10F D.sec10F_measurable (Eventually.of_forall D.sec10F_between)
    hM (mul_nonneg hδ.le hC) hMass
  rw [ENNReal.ofReal_mul hδ.le]
  exact D.sec10F_residual

end ActualPhaseSecondMarkerData

end YauGap.Recovery
