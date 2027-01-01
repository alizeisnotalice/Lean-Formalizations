module

public import Gap.Angular.WeakRoundCurl
public import Gap.Endpoint.WeakCorrectedTensor

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def smoothHessTensor (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothSymTangentTensorFields n := by
  refine ⟨hessS f,contDiff_covD (contDiff_gradS hf),?_,?_⟩
  · intro x hx
    refine ⟨?_,fun _ ↦ proj_tangent hn hx _⟩
    change proj x (fderiv ℝ (gradS f) x (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  · intro x hx u v
    exact (real_inner_comm (hessS f x v) u).trans (hessS_symmetric hn hx hf v u)

def smoothComplementTensor (hn : 0 < n) (h : SmoothPair ρ A) :
    SmoothSymTangentTensorFields n := by
  refine ⟨complement A,contDiff_proj.sub h.2.1,?_,?_⟩
  · intro x hx
    have ha := (h.2.2.2 x hx).2.1
    refine ⟨?_,?_⟩
    · change proj x x-A x x=0
      rw [proj_position_zero hn hx,ha.1,sub_zero]
    · intro u
      change ⟪proj x u-A x u,x⟫_ℝ=0
      rw [inner_sub_left,proj_tangent hn hx,ha.2.1 u x,ha.1,inner_zero_right,sub_zero]
  · intro x hx u v
    exact (real_inner_comm _ _).trans (complement_symmetric (h.2.2.2 x hx).2.1 v u)

def smoothTensorScalarMul {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (W : SmoothSymTangentTensorFields n) : SmoothSymTangentTensorFields n := by
  obtain ⟨hs,ht,hA⟩ := smoothSymTangent W
  refine ⟨fun x ↦ f x • W.val x,hf.smul hs,?_,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · change f x • W.val x x = 0
      rw [(ht x hx).1,smul_zero]
    · intro u
      change ⟪f x • W.val x u,x⟫_ℝ = 0
      rw [real_inner_smul_left,(ht x hx).2 u,mul_zero]
  · intro x hx u v
    change ⟪u,f x • W.val x v⟫_ℝ = ⟪v,f x • W.val x u⟫_ℝ
    simp only [real_inner_smul_right,hA x hx u v]

/-- The true closed physical corrected Hessian can be used as the L²
input of the genuine distributional curl. -/
theorem roundGraphCorrectedTensor_mem_curlSpace (hn : 0 < n) (h : SmoothPair ρ A)
    (s : ℝ) (u : RoundDomain n) :
    roundGraphCorrectedTensor A h.2.1.continuous s u ∈ smoothTensorLTwoSpace n := by
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s
  let S : Set (RoundDomain n) := {v | Z v ∈ smoothTensorLTwoSpace n}
  have hCl : IsClosed S := (smoothTensorLTwoSpace_closed n).preimage Z.continuous
  change u ∈ S
  apply closure_minimal _ hCl (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f,rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  let W := s • smoothHessTensor hn hf+
    smoothTensorScalarMul ((contDiff_lapS hf).neg.mul (contDiff_const (c := s))) (smoothComplementTensor hn h)
  have hH : roundH2Hess z =ᵐ[round n] hessS f.val := roundH2Hess_smooth_ae hf
  have hD : roundH2D n z =ᵐ[round n] fun x => -lapS f.val x := roundH2D_smooth_ae hf
  have hW : Z z = smoothSymTangentToLp W := by
    apply Lp.ext
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s z,hH,hD,
      smoothSymTangentToLp_ae W] with x hZ hH hD hVal
    rw [hZ,hH,hD,hVal]
    change tensorCoordinates (s • hessS f.val x + (s*(-lapS f.val x)) • complement A x) =
      tensorCoordinates (s • hessS f.val x + ((-lapS f.val x)*s) • complement A x)
    rw [mul_comm s (-lapS f.val x)]
  change Z z ∈ smoothTensorLTwoSpace n
  rw [hW]
  exact (smoothTensorLTwo n W).property

def physicalCorrectedCurlInput (hn : 0 < n) (h : SmoothPair ρ A) (s : ℝ) (u : RoundDomain n) :
    smoothTensorLTwoSpace n :=
  ⟨roundGraphCorrectedTensor A h.2.1.continuous s u,roundGraphCorrectedTensor_mem_curlSpace hn h s u⟩

end YauGap.Geometry
