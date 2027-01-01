module

public import Gap.Angular.LocalCasimirPolar
public import Gap.Recovery.VectorHeatAdjoint

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem normalChargeTensor_symmetric (h : SmoothPair ρ A) (g : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
    ⟪u,normalChargeTensor ρ A g x v⟫_ℝ = ⟪v,normalChargeTensor ρ A g x u⟫_ℝ := by
  change ⟪u,(ρ x*g x) • complement A x v⟫_ℝ = ⟪v,(ρ x*g x) • complement A x u⟫_ℝ
  simp only [real_inner_smul_right]
  have hA := (h.2.2.2 x hx).2.1
  exact congrArg (fun v ↦ (ρ x*g x)*v) ((complement_symmetric hA u v).symm.trans (real_inner_comm _ _))

theorem vectorRotationHeat_sub_on_round (hn : 0 < n) (t : NNReal)
    {U V W : Amb n → Amb n} (hV : Continuous V) (hW : Continuous W)
    (he : ∀ x, ‖x‖ = Real.sqrt n → U x = V x-W x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    vectorRotationHeat hn t U x = vectorRotationHeat hn t V x-vectorRotationHeat hn t W x := by
  unfold vectorRotationHeat
  rw [← integral_sub (rotateVector_integrable hn t hV x) (rotateVector_integrable hn t hW x)]
  apply integral_congr_ae
  exact ae_of_all _ fun g ↦ by
    have hg : ‖(g : End n) x‖ = Real.sqrt n := by rwa [Unitary.norm_map]
    change (star g : End n) (U ((g : End n) x)) =
      (star g : End n) (V ((g : End n) x))-(star g : End n) (W ((g : End n) x))
    rw [he _ hg,map_sub]

theorem divTensor_normalChargeHeat (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divTensor (tensorRotationHeat hn t (normalChargeTensor ρ A g)) x =
      gradS (scalarRotationHeat hn t (ρ*g)) x -
        vectorRotationHeat hn t (chargeGradientSource ρ A g) x := by
  rw [divTensor_rotationHeat hn t (normalChargeTensor_smooth h hg),
    vectorRotationHeat_sub_on_round hn t (contDiff_gradS (h.1.mul hg)).continuous
      (chargeCurrent_smooth h hg).continuous (fun _ hy ↦ normalChargeTensor_div hn h hg hy) hx]
  have he := gradS_rotationHeat hn t (f := ρ*g) (h.1.mul hg) x
  change vectorRotationHeat hn t (gradS (ρ*g)) x - vectorRotationHeat hn t (chargeGradientSource ρ A g) x = _
  rw [← he]

theorem chargeGradientSource_pairing (_hn : 0 < n) (h : SmoothPair ρ A)
    {f g : Amb n → ℝ} (_hf : ContDiff ℝ ∞ f) (_hg : ContDiff ℝ ∞ g) :
    roundVectorPair n (chargeGradientSource ρ A f) (gradS g) = mixedEnergy (weighted ρ) A f g := by
  rw [mixedEnergy,weighted_integral_eq_mul h]
  unfold roundVectorPair
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hA := (h.2.2.2 x hx).2.1
  have hLeft : A x (proj x (gradient f x)) = A x (gradient f x) := by
    exact DFunLike.congr_fun (comp_proj_of_annihilates hA.1) _
  have hRight : proj x (A x (gradient f x)) = A x (gradient f x) :=
    DFunLike.congr_fun (proj_comp_of_admissible hA) _
  unfold chargeGradientSource gradS
  rw [real_inner_smul_left,hLeft,← proj_inner_swap,hRight]

theorem normalChargeHeat_trace (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundTensorTrace (tensorRotationHeat hn t (normalChargeTensor ρ A g)) x =
      scalarRotationHeat hn t (ρ*g) x := by
  unfold roundTensorTrace
  rw [tensorRotationHeat_trace hn t (normalChargeTensor_smooth h hg).continuous x]
  exact scalarRotationHeat_congr_round hn t (fun _ hy ↦ normalChargeTensor_trace hn h g hy) hx

end YauGap.Geometry
