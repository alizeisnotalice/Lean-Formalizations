module

public import Gap.Recovery.ActualAnnulusChargeChange
public import Gap.Recovery.RoundHeatHOneSmoothing

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

def chargeAnnulusKernel (n : ℕ) (l : ℝ) (x y : Amb n) : ℝ :=
  ∫ t in l/2..l, kernel n t x y

theorem chargeAnnulusKernel_smooth (hn : 0 < n) {l : ℝ} (hl : 0 < l) :
    ContDiff ℝ ∞ (Function.uncurry (chargeAnnulusKernel n l)) := by
  let a := l/2
  let T := Icc a l
  let μ := volume.restrict (Ioc a l)
  let K := fun p : (Amb n × Amb n) × ℝ => kernel n p.2 p.1.1 p.1.2
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hK : ContDiffOn ℝ ∞ K (univ ×ˢ T) := by
    let j := fun p : (Amb n × Amb n) × ℝ => (p.1.1,(p.2,p.1.2))
    have hc : ContDiff ℝ ∞ j :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hj : MapsTo j (univ ×ˢ T) (spatialHeatDomain n) := fun p hp =>
      ⟨mem_univ _,(half_pos hl).trans_le hp.2.1,mem_univ _⟩
    exact (kernel_spatial_joint_smooth hn).comp hc.contDiffOn hj
  have hs : ∀ᵐ t ∂μ, t ∈ T := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hd := contDiffOn_integral_compact_support (F := fun p t => K (p,t)) μ
    isCompact_Icc hs isOpen_univ hK
  apply contDiffOn_univ.mp
  refine hd.congr fun p _ => ?_
  change (∫ t in l/2..l,kernel n t p.1 p.2) = ∫ y,K (p,y) ∂μ
  rw [intervalIntegral.integral_of_le (show l/2 ≤ l by linarith)]

theorem chargeAnnulus_integral_eq (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : Integrable f (round n)) (x : Amb n) :
    weightedAnnulusHeat n (l/2) l (fun _ => 1) f x =
      ∫ y, f y • chargeAnnulusKernel n l x y ∂round n := by
  let a := l/2
  let μ := volume.restrict (Ioc a l)
  let area := round n
  let I := fun p : ℝ × Amb n => kernel n p.1 x p.2
  let J := fun p : ℝ × Amb n => f p.2 • I p
  let T := Icc a l
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hK : IsCompact (T ×ˢ S) := isCompact_Icc.prod (isCompact_sphere _ _)
  have hS : ∀ᵐ y ∂area, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hT : ∀ᵐ t ∂μ, t ∈ T := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hSupp : ∀ᵐ p ∂μ.prod area, p ∈ T ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod isClosed_sphere.measurableSet)).2
      (hT.mono fun t ht => hS.mono fun y hy => ⟨ht,hy⟩)
  have hI : ContinuousOn I (T ×ˢ S) := by
    have hc : Continuous (fun p : ℝ × Amb n => (x,p)) := continuous_const.prodMk continuous_id
    have he : MapsTo (fun p : ℝ × Amb n => (x,p)) (T ×ˢ S) (spatialHeatDomain n) :=
      fun p hp => ⟨mem_univ _,(half_pos hl).trans_le hp.1.1,mem_univ _⟩
    exact (kernel_spatial_joint_smooth hn).continuousOn.comp hc.continuousOn he
  have hJ : Integrable J (μ.prod area) :=
    integrable_smul_of_continuousOn_compact_support hK hSupp hI (hf.comp_snd (μ := μ))
  unfold weightedAnnulusHeat chargeAnnulusKernel
  rw [intervalIntegral.integral_of_le (show l/2 ≤ l by linarith)]
  have he : (∫ t, 1 * heatApply (kernel n) t f x ∂μ) =
      ∫ t, ∫ y,J (t,y) ∂area ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a l))]
      with t ht
    rw [one_mul,heatApply,ite_eq_right (ht.1.trans_le' (half_pos hl).le).ne']
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp [J,I]; exact mul_comm _ _)
  rw [he,integral_integral_swap hJ]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only [J,I]
    rw [integral_smul,intervalIntegral.integral_of_le (a := l/2) (b := l) (by linarith)]

/-- The actual positive-time annulus primitive smooths integrable
sources, with its gradient given by the derivative of the annulus
kernel. -/
theorem chargeAnnulus_smooth_integrable (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : Integrable f (round n)) :
    ContDiff ℝ ∞ (weightedAnnulusHeat n (l/2) l (fun _ => 1) f) ∧
      ∀ x, gradS (weightedAnnulusHeat n (l/2) l (fun _ => 1) f) x =
        ∫ y,f y • roundGradKernel (chargeAnnulusKernel n l) (x,y) ∂round n := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hS : ∀ᵐ y ∂round n, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hK := chargeAnnulusKernel_smooth hn hl
  have he := funext (chargeAnnulus_integral_eq hn hl hf)
  rw [he]
  refine ⟨?_,roundGrad_weighted_integral hK hf⟩
  have hRep := hf.aemeasurable.ae_eq_mk
  have hEq : (fun x => ∫ y,f y • chargeAnnulusKernel n l x y ∂round n) =
      fun x => ∫ y,chargeAnnulusKernel n l x y*hf.aemeasurable.mk f y ∂round n := by
    funext x
    apply integral_congr_ae
    filter_upwards [hRep] with y hy
    rw [smul_eq_mul,hy,mul_comm]
  rw [hEq]
  apply contDiffOn_univ.mp
  exact contDiffOn_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hS isOpen_univ hK.contDiffOn
    (hf.congr hRep) hf.aemeasurable.measurable_mk

end YauGap.Recovery
