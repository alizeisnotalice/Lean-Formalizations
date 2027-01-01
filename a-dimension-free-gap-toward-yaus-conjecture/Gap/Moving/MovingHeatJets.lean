module

public import Gap.Moving.JointHeatKernel
public import Gap.Moving.MovingKernelContinuity
public import Gap.Moving.SpatialTimeTransport

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery YauGap.Geometry

variable {n : ℕ}

abbrev spatialHeatDomain (n : ℕ) :=
  (univ : Set (Amb n)) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (Amb n)))

theorem kernel_spatial_joint_smooth (hn : 0 < n) :
    ContDiffOn ℝ ∞ (fun p : Amb n × (ℝ × Amb n) => kernel n p.2.1 p.1 p.2.2)
      (spatialHeatDomain n) := by
  have hR : ContDiff ℝ ∞ (fun p : Amb n × (ℝ × Amb n) => ((p.2.1,p.1),p.2.2)) := by
    fun_prop
  exact (kernel_joint_smooth hn).comp hR.contDiffOn
    (fun p hp => ⟨⟨hp.2.1,mem_univ _⟩,mem_univ _⟩)

theorem kernel_spatial_fderiv_smooth (hn : 0 < n) :
    ContDiffOn ℝ ∞ (fun p : Amb n × (ℝ × Amb n) =>
      fderiv ℝ (fun x => kernel n p.2.1 x p.2.2) p.1) (spatialHeatDomain n) :=
  by
    let f := fun (x : Amb n) (z : ℝ × Amb n) => kernel n z.1 x z.2
    exact ContDiffOn.fderiv_left (f := f) (n := ∞) isOpen_univ (kernel_spatial_joint_smooth hn)

theorem kernel_spatial_grad_smooth (hn : 0 < n) :
    ContDiffOn ℝ ∞ (fun p : Amb n × (ℝ × Amb n) =>
      roundGradKernel (kernel n p.2.1) (p.1,p.2.2)) (spatialHeatDomain n) := by
  let T := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  exact ((contDiff_roundProj.comp contDiff_fst).contDiffOn).clm_apply
    (T.contDiff.comp_contDiffOn (kernel_spatial_fderiv_smooth hn))

theorem kernel_spatial_grad_fderiv_smooth (hn : 0 < n) :
    ContDiffOn ℝ ∞ (fun p : Amb n × (ℝ × Amb n) =>
      fderiv ℝ (fun x => roundGradKernel (kernel n p.2.1) (x,p.2.2)) p.1) (spatialHeatDomain n) :=
  by
    let f := fun (x : Amb n) (z : ℝ × Amb n) => roundGradKernel (kernel n z.1) (x,z.2)
    exact ContDiffOn.fderiv_left (f := f) (n := ∞) isOpen_univ (kernel_spatial_grad_smooth hn)

theorem heat_grad_under_weight {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {F : Amb n → ℝ}
    (hF : Integrable F (weighted ρ)) (x : Amb n) :
    gradS (fun x => stressHeatApply (weighted ρ) F l x) x =
      ∫ y, F y • roundGradKernel (kernel n l) (x,y) ∂weighted ρ := by
  let D := fun y => fderiv ℝ (fun z => kernel n l z y) x
  let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD := stressHeatApply_hasFDerivAt hn h hl hF x
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂weighted ρ, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using h.2.2.1.2.1
  have hPar : Continuous (fun y : Amb n => (x,(l,y))) := by fun_prop
  have hd : ContinuousOn D S := (kernel_spatial_fderiv_smooth hn).continuousOn.comp
    hPar.continuousOn (fun y _ => ⟨mem_univ _,hl,mem_univ _⟩)
  have hi := integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hτS hd hF
  unfold gradS gradient
  rw [hD.fderiv]
  change L (∫ y, F y • D y ∂weighted ρ) = ∫ y, F y • L (D y) ∂weighted ρ
  rw [← L.integral_comp_comm hi]
  simp only [map_smul]

theorem heat_grad_fderiv_under_weight {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {F : Amb n → ℝ}
    (hF : Integrable F (weighted ρ)) (x : Amb n) :
    fderiv ℝ (gradS (fun x => stressHeatApply (weighted ρ) F l x)) x =
      ∫ y, F y • fderiv ℝ (fun z => roundGradKernel (kernel n l) (z,y)) x ∂weighted ρ := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂weighted ρ, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using h.2.2.1.2.1
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let k := fun (z y : Amb n) => roundGradKernel (kernel n l) (z,y)
  have hc : ContDiffOn ℝ 1 (Function.uncurry k) (univ ×ˢ S) :=
    ((roundGradKernel_contDiff (kernel_smooth hn hl)).of_le (by simp)).contDiffOn
  have hd := hasFDerivAt_weighted_integral_compact_support (weighted ρ)
    (isCompact_sphere _ _) hτS isOpen_univ hc hF (mem_univ x)
  rw [funext (heat_grad_under_weight hn h hl hF)]
  exact hd.fderiv

set_option maxHeartbeats 500000 in
/-- All spatial derivatives needed for round gradient and Laplacian transport
vary jointly continuously with a moving L² heat input. -/
theorem moving_heat_spatial_jets {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) {t U : ℝ} (ht : 0 < t)
    {F : ℝ → Lp ℝ 2 (weighted ρ)} (hF : ContinuousOn F (Icc t U)) :
    let H := fun l x => stressHeatApply (weighted ρ) (F l) l x
    let D := (univ : Set (Amb n)) ×ˢ Icc t U
    ContinuousOn (fun z : Amb n × ℝ => H z.2 z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (H z.2) z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (H z.2)) z.1) D := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let D := (univ : Set (Amb n)) ×ˢ Icc t U
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂weighted ρ, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using h.2.2.1.2.1
  have hd : IsClosed D := isClosed_univ.prod isClosed_Icc
  have hFc : ContinuousOn (fun z : Amb n × ℝ => F z.2) D :=
    hF.comp continuousOn_snd (fun z hz => hz.2)
  let reorder := fun p : (Amb n × ℝ) × Amb n => (p.1.1,(p.1.2,p.2))
  have hr : ContinuousOn reorder (D ×ˢ S) := Continuous.continuousOn (by fun_prop)
  have hr' : MapsTo reorder (D ×ˢ S) (spatialHeatDomain n) := fun z hz =>
    ⟨mem_univ _,ht.trans_le hz.1.2.1,mem_univ _⟩
  have hi (l : ℝ) : Integrable (F l) (weighted ρ) := (Lp.memLp _).integrable (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have hC := continuousOn_moving_kernel_pairing
      (K := fun z y => kernel n z.2 z.1 y) (isCompact_sphere _ _) hτS hd
      ((kernel_spatial_joint_smooth hn).continuousOn.comp hr hr') hFc
    apply hC.congr
    intro z hz
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  · have hC := continuousOn_moving_kernel_pairing
      (K := fun z y => fderiv ℝ (fun x => kernel n z.2 x y) z.1) (isCompact_sphere _ _) hτS hd
      ((kernel_spatial_fderiv_smooth hn).continuousOn.comp hr hr') hFc
    apply hC.congr
    intro z hz
    exact (stressHeatApply_hasFDerivAt hn h (ht.trans_le hz.2.1) (hi z.2) z.1).fderiv
  · let K₂ : (Amb n × ℝ) → Amb n → End n := fun z y =>
      fderiv ℝ (fun x => roundGradKernel (kernel n z.2) (x,y)) z.1
    have hK₂ : ContinuousOn (Function.uncurry K₂) (D ×ˢ S) := by
      change ContinuousOn ((fun p : Amb n × (ℝ × Amb n) =>
        fderiv ℝ (fun x => roundGradKernel (kernel n p.2.1) (x,p.2.2)) p.1) ∘ reorder)
        (D ×ˢ S)
      exact (kernel_spatial_grad_fderiv_smooth hn).continuousOn.comp hr hr'
    have hC : ContinuousOn (fun z => ∫ y, (F z.2) y • K₂ z y ∂weighted ρ) D :=
      continuousOn_moving_kernel_pairing (K := K₂) (isCompact_sphere _ _) hτS hd hK₂ hFc
    apply hC.congr
    intro z hz
    exact heat_grad_fderiv_under_weight hn h (F := F z.2) (ht.trans_le hz.2.1) (hi z.2) z.1

end YauGap.Moving
