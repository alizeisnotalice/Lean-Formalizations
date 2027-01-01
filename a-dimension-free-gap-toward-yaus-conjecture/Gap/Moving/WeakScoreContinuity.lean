module

public import Gap.Moving.WeakProjectedMovingScore
public import Gap.Moving.MovingHeatJets

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 750000 in
/-- The angle and both scores of a fixed weak (L^2) source are
continuous on every compact interval of strictly positive heat times. -/
theorem weak_score_time_continuous (hn : 0 < n) (pair : SmoothPair ρ A)
    {t L : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {W : Amb n → ℝ} (hW : MemLp W 2 (weighted ρ)) (e : Amb n ⊗[ℝ] Amb n) :
    ContinuousOn (fun l => ∫ y, kernel n l x y*W y*projectedLineGap n A e y ∂weighted ρ) (Icc t L) ∧
    ContinuousOn (fun l => ∫ y, normalHeatScore A l x y*W y ∂weighted ρ) (Icc t L) ∧
    ContinuousOn (fun l => normalScoreVector n (weighted ρ) A W l x) (Icc t L) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let J := Icc t L
  let K := fun l y => kernel n l x y
  let g := fun l y => gradS (K l) y
  let φ := hW.toLp W
  have hφ : φ =ᵐ[τ] W := hW.coeFn_toLp
  have hS : IsCompact S := isCompact_sphere _ _
  have hτ : ∀ᵐ y ∂τ, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using pair.2.2.1.2.1
  have hK : ContinuousOn (Function.uncurry K) (J ×ˢ S) :=
    (kernel_joint_smooth hn).continuousOn.comp
      (by fun_prop : Continuous (fun p : ℝ × Amb n => ((p.1,x),p.2))).continuousOn
      (fun p hp => ⟨⟨ht.trans_le hp.1.1,mem_univ _⟩,mem_univ _⟩)
  have hg : ContinuousOn (Function.uncurry g) (J ×ˢ S) := by
    have hd := (kernel_spatial_grad_smooth hn).continuousOn.comp
      (by fun_prop : Continuous (fun p : ℝ × Amb n => (p.2,(p.1,x)))).continuousOn
      (fun p (hp : p ∈ J ×ˢ S) => ⟨mem_univ _,ht.trans_le hp.1.1,mem_univ _⟩)
    apply hd.congr
    intro p hp
    change gradS (fun y => kernel n p.1 x y) p.2 =
      roundGradKernel (kernel n p.1) (p.2,x)
    rw [show (fun y => kernel n p.1 x y) = (fun y => kernel n p.1 y x) from funext (kernel_symm p.1 x)]
    rfl
  have hB : Continuous (fun p : ℝ × Amb n => complement A p.2) :=
    (continuous_complement pair.2.1.continuous).comp continuous_snd
  have hBg : ContinuousOn (fun p => complement A p.2 (g p.1 p.2)) (J ×ˢ S) :=
    hB.continuousOn.clm_apply hg
  have hN : ContinuousOn (Function.uncurry (fun l y => normalHeatScore A l x y)) (J ×ˢ S) := by
    exact (hBg.inner hg).div hK (fun p hp =>
      (kernel_positive hn (ht.trans_le hp.1.1) hx
        (by simpa only [S,mem_sphere,dist_zero_right] using hp.2)).ne')
  have hA : ContinuousOn (Function.uncurry (fun l y => K l y*projectedLineGap n A e y)) (J ×ˢ S) :=
    hK.mul (((continuous_projectedLineGap pair.2.1.continuous e).comp continuous_snd).continuousOn)
  have hT : ContinuousOn (Function.uncurry (fun l y => sphereBivector n y (complement A y (g l y)))) (J ×ˢ S) := by
    have hb : Continuous (fun p : Amb n × Amb n => bivector p.1 p.2) :=
      continuous_bivector continuous_fst continuous_snd
    have hSnd : Continuous (fun p : ℝ × Amb n => (Real.sqrt (n:ℝ))⁻¹ • p.2) :=
      (continuous_const (y := (Real.sqrt (n:ℝ))⁻¹)).smul
        (continuous_snd : Continuous (fun p : ℝ × Amb n => p.2))
    have hPairFg : ContinuousOn (fun p : ℝ × Amb n =>
      ((Real.sqrt (n:ℝ))⁻¹ • p.2,complement A p.2 (g p.1 p.2))) (J ×ˢ S) :=
      hSnd.continuousOn.prodMk hBg
    have hRes := hb.comp_continuousOn hPairFg
    change ContinuousOn (fun p : ℝ × Amb n => bivector ((Real.sqrt (n:ℝ))⁻¹ • p.2)
      (complement A p.2 (g p.1 p.2))) (J ×ˢ S)
    exact hRes
  have hPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {Z : ℝ → Amb n → F} (hZ : ContinuousOn (Function.uncurry Z) (J ×ˢ S)) :
      ContinuousOn (fun l => ∫ y, W y • Z l y ∂τ) J := by
    apply (continuousOn_moving_kernel_pairing hS hτ isClosed_Icc hZ
      (g := fun _ => φ) continuousOn_const).congr
    intro l _
    exact integral_congr_ae (hφ.mono fun y hy => by change W y • Z l y = φ y • Z l y; rw [hy])
  have hVec : ContinuousOn (fun l => normalScoreVector n τ A W l x) J := by
    have hh := hPair (Z := fun l y => sphereBivector n y (complement A y (g l y))) hT
    exact hh.neg
  refine ⟨(hPair (Z := fun l y => K l y*projectedLineGap n A e y) hA).congr ?_,
    (hPair (Z := fun l y => normalHeatScore A l x y) hN).congr ?_,hVec⟩
  · intro l _
    apply integral_congr_ae
    exact ae_of_all _ fun y => by change _ = W y*(K l y*projectedLineGap n A e y); dsimp only [K]; ring
  · intro l _
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [smul_eq_mul,mul_comm]

end YauGap.Moving
