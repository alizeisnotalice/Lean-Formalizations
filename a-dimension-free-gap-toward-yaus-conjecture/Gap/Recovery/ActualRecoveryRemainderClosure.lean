module

public import Gap.Recovery.ActualRecoveryNormalHeatClosure

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Heat
open scoped ENNReal ContDiff InnerProductSpace NNReal Topology

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The actual weak Hessian is in the same symmetric tangent L²
completion used for M:17; this follows from the original graph. -/
theorem recovery_weak_hessian_mem_tensorSpace (hn : 0<n) (u : RoundDomain n) :
    (Geometry.tensorCoordinates.toContinuousLinearMap.compLpL 2 (round n) (roundH2Hess u))
      ∈ smoothTensorLTwoSpace n := by
  let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let H := (J.compLpL 2 (round n)).comp (roundH2Hess (τ:=round n) (hτ:=round_support n))
  let S : Set (RoundDomain n) := {v| H v∈smoothTensorLTwoSpace n}
  have hS : IsClosed S := (smoothTensorLTwoSpace_closed n).preimage H.continuous
  change u∈S
  apply closure_minimal _ hS (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f,rfl⟩
  let W := smoothHessTensor hn f.property
  let z := smoothRoundH2 (round n) (round_support n) f.val f.property
  have he : H z=smoothSymTangentToLp W := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL (roundH2Hess z),roundH2Hess_smooth_ae (τ:=round n) (hτ:=round_support n) f.property,
      smoothSymTangentToLp_ae W] with x hx hy hz
    change H z x=J (roundH2Hess z x) at hx
    rw [hx,hy,hz]
    rfl
  change H z∈smoothTensorLTwoSpace n
  rw [he]
  exact (smoothTensorLTwo n W).property

/-- The rotation average of the weak Borel normal tensor preserves
membership in the symmetric tangent completion. Only the genuine
H¹ smooth approximation of the charge is used. -/
theorem recovery_weak_normal_heat_mem_tensorSpace (hn : 0<n) (pair : SmoothPair ρ A)
    {g : Amb n→ℝ} {dg : Amb n→Amb n} (hg : Measurable g)
    (hG : VolumeHOne g dg) (hρG : MemLp (fun x=>ρ x*g x) 2 (round n))
    {l : ℝ} (hl : 0<l) :
    let H := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
    let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
    let hp := J.comp_memLp' (normalCharge_rotation_heat_memLp hn hl pair hg (hρG.integrable (by norm_num)))
    hp.toLp (fun x=>J (H x))∈smoothTensorLTwoSpace n := by
  intro H J hp
  obtain ⟨hgL,hdL,G,hGs,hConv,hDG⟩ := hG
  have hGL (j : ℕ) : MemLp (G j) 2 (round n) := memLp_roundSupport (round_support n) (hGs j).continuous
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  let K := max B 0
  have hK : 0≤K := le_max_right _ _
  have hBound : ∀ᵐ x ∂round n, |ρ x|≤K := hB.mono fun x hx=>hx.trans (le_max_left _ _)
  let F j x := ρ x*G j x
  let f x := ρ x*g x
  have hF (j : ℕ) : MemLp (F j) 2 (round n) :=
    memLp_roundSupport (round_support n) (pair.1.continuous.mul (hGs j).continuous)
  have hρConv : Tendsto (fun j=>∫ x,(F j x-f x)^2 ∂round n) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun j=>K^2*(∫ x,(G j x-g x)^2 ∂round n))
    · exact fun j=>integral_nonneg fun _=>sq_nonneg _
    · intro j
      rw [← integral_const_mul]
      apply integral_mono_ae (((hF j).sub hρG).integrable_norm_pow (p:=2) (by norm_num) |>.congr
        (ae_of_all _ fun _=>by simp [Real.norm_eq_abs,sq_abs,f]))
        (((((hGL j).sub hgL).integrable_norm_pow (p:=2) (by norm_num)).congr
          (ae_of_all _ fun _=>by simp [Real.norm_eq_abs,sq_abs])).const_mul (K^2))
      filter_upwards [hBound] with x hx
      change (ρ x*G j x-ρ x*g x)^2≤K^2*(G j x-g x)^2
      rw [← mul_sub,mul_pow]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (ρ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
    · have h := hConv.const_mul (K^2)
      simpa only [mul_zero] using h
  let P j := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A (G j))
  have hP (j : ℕ) : ContDiff ℝ ∞ (P j) :=
    tensorRotationHeat_contDiff hn _ (normalChargeTensor_smooth pair (hGs j))
  let W (j : ℕ) : SmoothSymTangentTensorFields n := ⟨P j,hP j,
    tensorRotationHeat_tangent hn _ (normalChargeTensor_smooth pair (hGs j)).continuous
      (fun _ hx=>normalChargeTensor_tangent hn pair (G j) hx)
      (fun x hx u v=>normalChargeTensor_symmetric pair (G j) hx u v),
    fun x hx=>tensorRotationHeat_symmetric hn _ (normalChargeTensor_smooth pair (hGs j)).continuous hx
      (fun x hx u v=>normalChargeTensor_symmetric pair (G j) hx u v)⟩
  let z := hp.toLp (fun x=>J (H x))
  have hCost (j : ℕ) : ‖smoothSymTangentToLp (W j)-z‖^2 ≤∫ x,(F j x-f x)^2 ∂round n := by
    rw [hilbert_Lp_normSq]
    have he : (∫ x,‖(smoothSymTangentToLp (W j)-z) x‖^2 ∂round n)=
        ∫ x,hsSq (tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A (G j-g)) x) ∂round n := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (smoothSymTangentToLp (W j)) z,
        smoothSymTangentToLp_ae (W j),hp.coeFn_toLp,round_support n] with x hx hW hz hS
      have hsub := recovery_normal_heat_sub hn pair (hGs j).continuous.measurable hg
        ((hF j).integrable (by norm_num)) (hρG.integrable (by norm_num)) hl hS
      rw [hx]
      change ‖smoothSymTangentToLp (W j) x-z x‖^2=_
      rw [hW,show z x=J (H x) from hz,hsub]
      change ‖J (P j x)-J (H x)‖^2=‖J (P j x-H x)‖^2
      rw [map_sub]
    rw [he]
    have hh : MemLp (fun x=>ρ x*(G j-g) x) 2 (round n) := (hF j).sub hρG |>.ae_eq
      (ae_of_all _ fun x=>by change ρ x*G j x-ρ x*g x=ρ x*(G j x-g x); ring)
    refine (recovery_normal_heat_L2_cost hn pair ((hGs j).continuous.measurable.sub hg) hh hl).trans_eq ?_
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (ρ x*(G j x-g x))^2=(ρ x*G j x-ρ x*g x)^2
    ring
  have hT : Tendsto (fun j=>‖smoothSymTangentToLp (W j)-z‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>sq_nonneg _) hCost hρConv
  have hN : Tendsto (fun j=>‖smoothSymTangentToLp (W j)-z‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hT
  have hLim : Tendsto (fun j=>smoothSymTangentToLp (W j)) atTop (𝓝 z) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hN
  exact (smoothTensorLTwoSpace_closed n).mem_of_tendsto hLim
    (Eventually.of_forall fun j=>(smoothTensorLTwo n (W j)).property)

end YauGap.Recovery
