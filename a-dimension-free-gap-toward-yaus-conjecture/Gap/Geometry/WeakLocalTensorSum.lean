module

public import Gap.Geometry.LocalCorrectedEnergy
public import Gap.Geometry.VolumeDualExtension
public import Gap.Recovery.ObservedVectorLp

/-! # The weak logarithmic-time sum in the actual volume (L²) space -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

def RoundSymmetric (W : Amb n → End n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ

abbrev SmoothSymTangentTensorFields (n : ℕ) : Submodule ℝ (Amb n → End n) where
  carrier := {V | ContDiff ℝ ∞ V ∧ TangentRoundTensor V ∧ RoundSymmetric V}
  add_mem' := by
    intro U V hU hV
    rcases hU with ⟨hUc,hUt,hUs⟩
    rcases hV with ⟨hVc,hVt,hVs⟩
    refine ⟨hUc.add hVc,?_,?_⟩
    · intro x hx
      refine ⟨?_,?_⟩
      · change U x x+V x x = 0
        rw [(hUt x hx).1,(hVt x hx).1,zero_add]
      · intro y
        change ⟪U x y+V x y,x⟫_ℝ = 0
        rw [inner_add_left,(hUt x hx).2 y,(hVt x hx).2 y,zero_add]
    · intro x hx u v
      change ⟪u,U x v+V x v⟫_ℝ = ⟪v,U x u+V x u⟫_ℝ
      rw [inner_add_right,inner_add_right,hUs x hx u v,hVs x hx u v]
  zero_mem' := by
    refine ⟨contDiff_const,?_,?_⟩
    · intro x hx
      exact ⟨rfl,fun _ => inner_zero_left _⟩
    · intro x hx u v
      change ⟪u,0⟫_ℝ = ⟪v,0⟫_ℝ
      simp only [inner_zero_right]
  smul_mem' := by
    intro a V hV
    rcases hV with ⟨hVc,hVt,hVs⟩
    refine ⟨hVc.const_smul a,?_,?_⟩
    · intro x hx
      refine ⟨?_,?_⟩
      · change a • V x x = 0
        rw [(hVt x hx).1,smul_zero]
      · intro y
        change ⟪a • V x y,x⟫_ℝ = 0
        rw [real_inner_smul_left,(hVt x hx).2 y,mul_zero]
    · intro x hx u v
      change ⟪u,a • V x v⟫_ℝ = ⟪v,a • V x u⟫_ℝ
      rw [real_inner_smul_right,real_inner_smul_right,hVs x hx u v]

theorem smoothSymTangent (W : SmoothSymTangentTensorFields n) :
    ContDiff ℝ ∞ W.val ∧ TangentRoundTensor W.val ∧ RoundSymmetric W.val := W.property

theorem smoothSymTangent_memLp (W : SmoothSymTangentTensorFields n) :
    MemLp (fun x => tensorCoordinates (W.val x)) 2 (round n) := by
  let T : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  exact memLp_roundSupport (round_support n) (T.continuous.comp (smoothSymTangent W).1.continuous)

def smoothSymTangentToLp (W : SmoothSymTangentTensorFields n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  (smoothSymTangent_memLp W).toLp (fun x => tensorCoordinates (W.val x))

theorem smoothSymTangentToLp_ae (W : SmoothSymTangentTensorFields n) :
    smoothSymTangentToLp W =ᵐ[round n] fun x => tensorCoordinates (W.val x) :=
  MemLp.coeFn_toLp (smoothSymTangent_memLp W)

def smoothSymTangentToLpLinear (n : ℕ) : SmoothSymTangentTensorFields n →ₗ[ℝ] Lp (TensorCoordinates n) 2 (round n) where
  toFun := smoothSymTangentToLp
  map_add' := by
    intro U W
    apply Lp.ext
    filter_upwards [smoothSymTangentToLp_ae U,smoothSymTangentToLp_ae W,
      smoothSymTangentToLp_ae (U+W),Lp.coeFn_add (smoothSymTangentToLp U) (smoothSymTangentToLp W)]
      with x hu hw hsum hcoe
    change smoothSymTangentToLp (U+W) x = (smoothSymTangentToLp U+smoothSymTangentToLp W) x
    rw [hsum,hcoe]
    change tensorCoordinates (U.val x+W.val x) = smoothSymTangentToLp U x+smoothSymTangentToLp W x
    rw [map_add,hu,hw]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [smoothSymTangentToLp_ae U,smoothSymTangentToLp_ae (a • U),
      Lp.coeFn_smul a (smoothSymTangentToLp U)] with x hu hAu hc
    change smoothSymTangentToLp (a • U) x = (a • smoothSymTangentToLp U) x
    rw [hAu,hc]
    change tensorCoordinates (a • U.val x) = a • smoothSymTangentToLp U x
    rw [map_smul,hu]

theorem smoothSymTangentToLp_normSq (W : SmoothSymTangentTensorFields n) :
    ‖smoothSymTangentToLp W‖^2 = ∫ x, hsSq (W.val x) ∂round n := by
  rw [hilbert_Lp_normSq]
  exact integral_congr_ae ((smoothSymTangentToLp_ae W).mono fun x hx => by
    change ‖smoothSymTangentToLp W x‖^2 = hsSq (W.val x)
    rw [hx]
    rfl)

def weakTimeTensorPairLinear (hn : 0 < n) (ν : Measure ℝ) (Z : ℝ → Amb n → End n)
    (hZ : ∀ r, Continuous (Z r))
    (hI : ∀ W : SmoothSymTangentTensorFields n, Integrable (fun r => roundTensorPair n (Z r) W.val) ν) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] ℝ where
  toFun W := ∫ r, roundTensorPair n (Z r) W.val ∂ν
  map_add' := by
    intro U W
    have hU := (smoothSymTangent U).1.continuous
    have hW := (smoothSymTangent W).1.continuous
    change (∫ r, roundTensorPair n (Z r) (U.val+W.val) ∂ν) = _
    simp_rw [fun r => roundTensorPair_add_right hn (hZ r) hU hW,integral_add (hI U) (hI W)]
  map_smul' := by
    intro a W
    change (∫ r, roundTensorPair n (Z r) (a • W.val) ∂ν) = a • _
    have h (r : ℝ) : roundTensorPair n (Z r) (a • W.val) = a * roundTensorPair n (Z r) W.val := by
      rw [roundTensorPair_comm (Z r) (a • W.val),roundTensorPair_smul_left,roundTensorPair_comm W.val (Z r)]
    simp_rw [h,integral_const_mul]
    rfl

set_option maxHeartbeats 500000 in
theorem weak_time_tensor_sum_exists (hn : 0 < n) {ν : Measure ℝ} {Z : ℝ → Amb n → End n}
    (hZ : ∀ r, Continuous (Z r))
    (hI : ∀ W : SmoothSymTangentTensorFields n, Integrable (fun r => roundTensorPair n (Z r) W.val) ν)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ W : SmoothSymTangentTensorFields n,
      |∫ r, roundTensorPair n (Z r) W.val ∂ν| ≤ B*Real.sqrt (∫ x, hsSq (W.val x) ∂round n)) :
    ∃ T : Lp (TensorCoordinates n) 2 (round n), ‖T‖ ≤ B ∧
      ∀ W : SmoothSymTangentTensorFields n,
        ⟪T,smoothSymTangentToLp W⟫_ℝ = ∫ r, roundTensorPair n (Z r) W.val ∂ν := by
  have h (W : SmoothSymTangentTensorFields n) :
      |weakTimeTensorPairLinear hn ν Z hZ hI W| ≤ B*‖smoothSymTangentToLpLinear n W‖ := by
    change |∫ r, roundTensorPair n (Z r) W.val ∂ν| ≤ B*‖smoothSymTangentToLp W‖
    rw [← Real.sqrt_sq (norm_nonneg (smoothSymTangentToLp W)),smoothSymTangentToLp_normSq]
    exact hBound W
  obtain ⟨T,hT,hR⟩ := exists_hilbert_test_of_linear_bound (D := SmoothSymTangentTensorFields n)
    (H := Lp (TensorCoordinates n) 2 (round n)) (smoothSymTangentToLpLinear n)
    (weakTimeTensorPairLinear hn ν Z hZ hI) hB h
  refine ⟨T,hT,?_⟩
  intro W
  exact (real_inner_comm (smoothSymTangentToLp W) T).trans (hR W)

end YauGap.Geometry
