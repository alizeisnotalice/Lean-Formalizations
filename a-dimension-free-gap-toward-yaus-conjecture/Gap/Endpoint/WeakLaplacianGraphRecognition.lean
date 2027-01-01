module

public import Gap.Endpoint.BoundedWeakSquare
public import Gap.Angular.WeakFirstJetLinear
public import Gap.Recovery.RoundTraceSmoothing
public import Gap.Recovery.VolumeHOneZeroSet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace Limit
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ}

/-- The physical H² graph contains every bounded weak first jet with
an L² distributional round Laplacian. The value, gradient and
negative Laplacian all have their original representatives. -/
theorem round_graph_of_weak_laplacian (hn : 0 < n)
    {u Lu : Amb n → ℝ} {du : Amb n → Amb n} {B : ℝ}
    (hu : BoundedWeakRound u du Lu B) (hLap : MemLp Lu 2 (round n)) :
    ∃ z : RoundDomain n,
      (roundH2Value z =ᵐ[round n] u) ∧ (roundH2Gradient z =ᵐ[round n] du) ∧
        roundH2D n z =ᵐ[round n] (-Lu) := by
  let μ := round n
  let V := (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 μ)
  let D := roundH2D n
  let T := shiftedRoundLoad (n := n) 1 1
  let U := hu.jet.1.toLp u
  let L := hLap.toLp Lu
  obtain ⟨z,hz⟩ := (bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one).2 (U-L)
  change T z = U-L at hz
  have hT (v : RoundDomain n) : T v = V v+D v := by simp [T,V,D,shiftedRoundLoad]
  have hPair (f : SmoothSphereTests n) :
      ⟪U,D (smoothRoundH2 μ (round_support n) f.val f.property)⟫_ℝ =
        -⟪L,V (smoothRoundH2 μ (round_support n) f.val f.property)⟫_ℝ := by
    let q := smoothRoundH2 μ (round_support n) f.val f.property
    have hfV : V q =ᵐ[μ] f.val :=
      (memLp_roundSupport (round_support n) (SmoothSphereTests.smooth f).continuous).coeFn_toLp
    have hfD : D q =ᵐ[μ] (fun x => -lapS f.val x) := roundH2D_smooth_ae f.property
    change ⟪U,D q⟫_ℝ = -⟪L,V q⟫_ℝ
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    have h₁ : (∫ x,⟪U x,D q x⟫_ℝ ∂μ) = -(∫ x,u x*lapS f.val x ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hu.jet.1.coeFn_toLp,hfD] with x hx hy
      rw [show U x=u x from hx,hy,real_inner_comm]
      simp [mul_comm,mul_neg,neg_mul]
    have h₂ : (∫ x,-⟪L x,V q x⟫_ℝ ∂μ) = -(∫ x,Lu x*f.val x ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hLap.coeFn_toLp,hfV] with x hx hy
      rw [show L x=Lu x from hx,hy]
      simp [mul_comm]
    rw [h₁,h₂,hu.weak f.val f.property]
  let S : Set (Lp ℝ 2 μ) := {w | ⟪U-V z,w⟫_ℝ = 0}
  have hS : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hTr : DenseRange (fun f : SmoothSphereTests n =>
      T (smoothRoundH2 μ (round_support n) f.val f.property)) :=
    (denseRange_shiftedRoundLoad hn zero_lt_one zero_le_one).comp
      (smoothRoundH2_denseRange (round_support n)) T.continuous
  have hSZ : U-V z ∈ S := by
    apply closure_minimal _ hS (hTr (U-V z))
    rintro _ ⟨f,rfl⟩
    let q := smoothRoundH2 μ (round_support n) f.val f.property
    change ⟪U-V z,T q⟫_ℝ = 0
    rw [inner_sub_left,← shiftedRoundLoad_symmetric_pair hn 1 z q,hz,hT q,
      inner_add_right,inner_sub_left,hPair f]
    ring
  have hEq : U=V z := sub_eq_zero.mp (inner_self_eq_zero.mp hSZ)
  have hzu : V z =ᵐ[μ] u := hEq ▸ hu.jet.1.coeFn_toLp
  have hzd : D z = -L := by
    rw [hT z,hEq] at hz
    exact (add_left_cancel (show V z+D z=V z+(-L) by rw [← sub_eq_add_neg]; exact hz))
  have hBound : ∀ᵐ x ∂μ, |V z x| ≤ B := by
    filter_upwards [hzu,hu.abs_bound] with x hx hy
    rw [hx]
    exact hy
  have hWeak := volumeHOne_congr_ae (roundDomain_volumeHOne_bounded z hBound) hzu EventuallyEq.rfl
  have hZero : VolumeHOne (0 : Amb n → ℝ) (roundH2Gradient z-du) := by
    refine volumeHOne_congr_ae (volumeHOne_add hWeak (volumeHOne_smul (-1) hu.jet))
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change u x+(-1:ℝ)*u x=0
      ring
    · change roundH2Gradient z x+(-1:ℝ) • du x = roundH2Gradient z x-du x
      simp [sub_eq_add_neg]
  refine ⟨z,hzu,?_,?_⟩
  · filter_upwards [volumeHOne_gradient_zero_on_value_zero hn hZero measurable_const] with x hx
    exact sub_eq_zero.mp (hx rfl)
  · rw [show roundH2D n z=-L from hzd]
    filter_upwards [Lp.coeFn_neg L,hLap.coeFn_toLp] with x hx hy
    rw [hx,Pi.neg_apply,show L x=Lu x from hy]
    rfl

end YauGap.Endpoint
