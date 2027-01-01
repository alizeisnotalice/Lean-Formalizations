module
public import Gap.Recovery.ActualPhaseDefectSlices
public import Gap.Recovery.ActualDyadicExteriorCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseCenterAreaCost {n : ℕ} (s : ℝ) (D : ℕ→Set (ℝ×Amb n)) (i : ℕ) (t : ℝ) : ℝ :=
  (s/t^2)*(round n).real (exceptionalSection (D i) t)

theorem phaseCenterAreaCost_nonneg {n : ℕ} {s : ℝ} (hs : 0≤s) (D : ℕ→Set (ℝ×Amb n))
    (i : ℕ) (t : ℝ) : 0≤phaseCenterAreaCost s D i t :=
  mul_nonneg (div_nonneg hs (sq_nonneg _)) ENNReal.toReal_nonneg

theorem phaseCenterAreaCost_measurable {n : ℕ} (s : ℝ) {D : ℕ→Set (ℝ×Amb n)}
    (hD : ∀ i,MeasurableSet (D i)) (i : ℕ) : Measurable (phaseCenterAreaCost s D i) := by
  let G (t : ℝ) := ∫⁻ x,(D i).indicator (fun _=>(1:ℝ≥0∞)) (t,x) ∂round n
  have hG : Measurable G := (measurable_const.indicator (hD i)).lintegral_prod_right'
  have he t : G t=(round n) (exceptionalSection (D i) t) := by
    change (∫⁻ x,(D i).indicator (fun _=>(1:ℝ≥0∞)) (t,x) ∂round n)=_
    have hEq : (fun x=>(D i).indicator (fun _=>(1:ℝ≥0∞)) (t,x)) =
        (exceptionalSection (D i) t).indicator (fun _=>(1:ℝ≥0∞)) := by
      funext x
      by_cases h : (t,x)∈D i <;> simp [exceptionalSection,h]
    rw [hEq]
    exact lintegral_indicator_one (exceptionalSection_measurable (hD i) t)
  have hEq : phaseCenterAreaCost s D i = fun t=>(s/t^2)*(G t).toReal := by
    funext t
    unfold phaseCenterAreaCost Measure.real
    rw [he]
  rw [hEq]
  exact (measurable_const.div (measurable_id.pow_const 2)).mul hG.ennreal_toReal

def phaseDefectStressCost {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x,⟪(I k).A x (phaseProductGradient S (x,i,t)),phaseProductGradient S (x,i,t)⟫_ℝ ∂weighted (I k).ρ

theorem phaseDefectStressCost_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (i : ℕ) : Measurable (phaseDefectStressCost S i) := by
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := (I k).pair.2.2.1.1
  let Z (z : ℝ×Amb (I k).dim) := phaseProductGradient S (z.2,i,z.1)
  have hZ : Measurable Z := (phaseProductGradient_measurable S).comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hA := (I k).pair.2.1.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ×Amb (I k).dim→Amb (I k).dim))
  have hIn : Continuous (fun p : Amb (I k).dim×Amb (I k).dim=>⟪p.1,p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact (hIn.measurable.comp (((continuous_fst.clm_apply continuous_snd).measurable.comp
    (hA.prodMk hZ)).prodMk hZ)).stronglyMeasurable.integral_prod_right'.measurable

theorem phaseDefectStressCost_eq {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    phaseDefectStressCost S i t =
      physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
        (roundH2Gradient (S.second.domain i t)) := by
  rw [S.second.domain_stress_eq i hi t]
  unfold phaseDefectStressCost
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by simp only [phaseProductGradient,if_pos hi])

theorem phaseDefectStressCost_nonneg {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (i : ℕ) (t : ℝ) : 0≤phaseDefectStressCost S i t :=
  integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)

theorem phaseDefectStressCost_budget {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ) :
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal (phaseDefectStressCost S i t))≤ENNReal.ofReal C := by
  have hb : recoveryBracket P.indices P.list.weight T S.second.formCost≤ENNReal.ofReal C := by
    exact (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) le_self_add).trans S.combinedBudget
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=S.second.formCost) ?_).trans hb
  intro i hi
  apply ae_of_all
  intro t
  change ENNReal.ofReal (phaseDefectStressCost S i t)≤S.second.formCost i t
  rw [phaseDefectStressCost_eq S i hi t]
  unfold ActualPhaseSecondMarkerData.formCost
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _))))

private theorem wedgeComponents_reverse {n : ℕ} (u v : Amb n) :
    wedgeComponents u v= -wedgeComponents v u := by
  unfold wedgeComponents
  ext ⟨i,j⟩
  simp [Mixed.alternation,real_inner_smul_right]
  rw [real_inner_comm (EuclideanSpace.single j 1) v,real_inner_comm (EuclideanSpace.single i 1) v,
    real_inner_comm (EuclideanSpace.single i 1) u,real_inner_comm (EuclideanSpace.single j 1) u]
  ring

theorem wedgeComponents_norm_reverse {n : ℕ} (u v : Amb n) :
    ‖wedgeComponents u v‖=‖wedgeComponents v u‖ := by rw [wedgeComponents_reverse u v,norm_neg]

/-- The P22 costs on the actual Borel fields, in the reversed wedge
orientation used by the P24 exterior formula (the square is unchanged). -/
def phaseDefectWedgeCost {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (U : ℕ→RoundDomain (I k).dim) (i : ℕ) (t : ℝ) : ℝ :=
  r.s k*(∫ x,‖wedgeComponents (roundH2Gradient (U i) x) (phaseProductGradient S (x,i,t))‖^2 ∂round (I k).dim)

theorem phaseDefectWedgeCost_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (U : ℕ→RoundDomain (I k).dim) (i : ℕ) : Measurable (phaseDefectWedgeCost S U i) := by
  let Z (z : ℝ×Amb (I k).dim) := phaseProductGradient S (z.2,i,z.1)
  have hZ : Measurable Z := (phaseProductGradient_measurable S).comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hU := (Lp.stronglyMeasurable (roundH2Gradient (U i))).measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ×Amb (I k).dim→Amb (I k).dim))
  exact ((continuous_wedgeComponents.measurable.comp (hU.prodMk hZ)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.const_mul _

theorem phaseDefectWedgeCost_nonneg {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (U : ℕ→RoundDomain (I k).dim) (i : ℕ) (t : ℝ) : 0≤phaseDefectWedgeCost S U i t :=
  mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _)

theorem phaseDefectWedgeCost_eq {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (U : ℕ→RoundDomain (I k).dim) (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    phaseDefectWedgeCost S U i t =
      r.s k*(∫ x,‖wedgeComponents (roundH2Gradient (S.second.domain i t) x) (roundH2Gradient (U i) x)‖^2 ∂round (I k).dim) := by
  unfold phaseDefectWedgeCost
  apply congrArg (r.s k*·)
  apply integral_congr_ae
  filter_upwards [(phaseProduct_slice S i hi t).2] with x hx
  rw [← hx,wedgeComponents_norm_reverse]

end YauGap.Recovery
