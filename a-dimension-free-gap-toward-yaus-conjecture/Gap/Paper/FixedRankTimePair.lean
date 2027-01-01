module
public import Gap.Paper.FixedRankTimeFTC
public import Gap.Paper.FixedRankHeatAdjoint
public import Gap.Recovery.VectorPrimitiveDual

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace Interval
set_option maxHeartbeats 2200000
variable {n rank:ℕ}
theorem fixedRankPair_timeIntegral {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → Amb n → FixedRank n rank} (hG : Continuous (Function.uncurry G))
    {W : Amb n → FixedRank n rank} (hW : Continuous W) :
    roundFixedRankPair n (fun x => ∫ r in 0..t,G r x) W =
      ∫ r in 0..t,roundFixedRankPair n (G r) W := by
  let P : Amb n × ℝ → ℝ := fun p => ⟪G p.2 p.1,W p.1⟫_ℝ
  have hP : Continuous P := (hG.comp continuous_swap).inner (hW.comp continuous_fst)
  change (∫ x, ⟪(∫ r in 0..t,G r x),W x⟫_ℝ ∂round n) = _
  simp only [intervalIntegral.integral_of_le ht]
  change _ = ∫ r,∫ x,P (x,r) ∂round n ∂volume.restrict (Ioc 0 t)
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩))
  have hi := hP.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := innerSL ℝ (W x)
  let I : ℝ → ℝ × Amb n := fun r => (r,x)
  have hI : Continuous I := continuous_id.prodMk continuous_const
  have hC : Continuous (fun r => G r x) := Continuous.comp (g := Function.uncurry G) (f := I) hG hI
  calc
    _ = L (∫ r,G r x ∂ν) := real_inner_comm _ _
    _ = ∫ r,L (G r x) ∂ν := (L.integral_comp_comm (hC.intervalIntegrable 0 t).1).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change ⟪W x,G r x⟫_ℝ = ⟪G r x,W x⟫_ℝ
        exact real_inner_comm _ _


end YauGap.Geometry
