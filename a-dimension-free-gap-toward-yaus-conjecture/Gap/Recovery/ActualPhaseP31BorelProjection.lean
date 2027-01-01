module
public import Gap.Recovery.ActualPhaseP31BorelFisher
public import Gap.Recovery.ActualPhaseP31BorelTensorL2
public import Gap.Recovery.ActualPhaseP31GreenReadout

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem actual_scalar_charge_tensor_memLp {V : Amb n→End n} (hV : Continuous V)
    {f : Amb n→ℝ} (hf : MemLp f 2 (round n)) :
    MemLp (fun x=>Geometry.tensorCoordinates (f x • V x)) 2 (round n) := by
  let T x:=ContinuousLinearMap.toSpanSingleton ℝ (Geometry.tensorCoordinates (V x))
  have hT : Continuous T :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜:=ℝ) (E:=TensorCoordinates n)).continuous.comp
      ((tensorCoordinatesCLM n).continuous.comp hV)
  apply (phase_memLp_fiber hf hT).ae_eq
  exact ae_of_all _ fun x=>by change f x • Geometry.tensorCoordinates (V x)=Geometry.tensorCoordinates (f x • V x);rw [map_smul]

theorem actual_projected_heat_eq (hn : 0<n) {l : ℝ} (hl : 0<l)
    {ρ w : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    (hw : Measurable w) (hL : MemLp w 2 (round n)) {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    projected (tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A w))
      (scalarRotationHeat hn l.toNNReal (ρ*w)) x=
      tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x := by
  let F:=ρ*w
  let S y:=F y • proj y
  let V:=normalChargeTensor ρ A w
  have hFm : Measurable F := pair.1.continuous.measurable.mul hw
  have hFL : MemLp F 2 (round n) :=
    memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hL
      (norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn).choose_spec
  have hSm : Measurable S := hFm.smul continuous_proj.measurable
  have hVm : Measurable V := hFm.smul (continuous_complement pair.2.1.continuous).measurable
  have hSL := actual_scalar_charge_tensor_memLp continuous_proj hFL
  have hVL := actual_scalar_charge_tensor_memLp (continuous_complement pair.2.1.continuous) hFL
  have he : S-V=stressSource ρ A w := by
    funext y
    change (ρ y*w y) • proj y-(ρ y*w y) • complement A y=(ρ y*w y) • A y
    unfold complement
    rw [smul_sub,sub_sub_cancel]
  have h := actual_tensor_heat_sub hn hl hSm hVm (hSL.integrable (by norm_num)) (hVL.integrable (by norm_num)) hx
  rw [he,show tensorRotationHeat hn l.toNNReal S x=scalarRotationHeat hn l.toNNReal F x • proj x from
    actual_tensor_heat_scalar_metric hn hl hFm (hFL.integrable (by norm_num)) hx] at h
  exact h.symm

theorem actual_heat_angle_nonneg (hn : 0<n) {l : ℝ} (hl : 0<l)
    {ρ w : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    (hw : Measurable w) (hL : MemLp w 2 (round n))
    (hw0 : ∀ᵐ x∂round n,0≤w x) :
    ∀ᵐ x∂round n,0≤angle A (tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A w))
      (scalarRotationHeat hn l.toNNReal (ρ*w)) x := by
  let μ:=round n
  let F:=ρ*w
  have hFL : MemLp F 2 μ := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hL
    (norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn).choose_spec
  have hI := hFL.integrable (by norm_num)
  have hF : (fun x=>ρ x*|w x|)=ᵐ[μ] F := by
    filter_upwards [hw0] with x hx
    rw [abs_of_nonneg hx];rfl
  have hFm : Measurable F := pair.1.continuous.measurable.mul hw
  filter_upwards [round_support n] with x hx
  let U := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A w)
  have hB : ‖Geometry.tensorCoordinates (complement A x)‖≤1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1).trans_eq (by norm_num)
  have hP := (normalCharge_rotation_heat_integrable hn hl pair hw hI).2.1 x hx
  have hE : heatApply (kernel n) l (fun x=>ρ x*|w x|) x=heatApply (kernel n) l F x := by
    unfold heatApply
    simp only [hl.ne',if_false]
    apply integral_congr_ae
    exact hF.mono fun y hy=>by change kernel n l x y*(ρ y*|w y|)=kernel n l x y*F y; exact congrArg (fun a:ℝ=>kernel n l x y*a) hy
  have hp : ‖Geometry.tensorCoordinates (U x)‖≤scalarRotationHeat hn l.toNNReal F x :=
    hP.trans_eq (hE.trans (scalarRotationHeat_eq_heatApply_borel hn hl hFm hx).symm)
  unfold angle
  apply sub_nonneg.mpr
  exact (real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hB).trans hp)

end YauGap.Recovery
