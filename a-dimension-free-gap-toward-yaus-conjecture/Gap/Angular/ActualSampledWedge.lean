module

public import Gap.Angular.SampledWedgeEnergy
public import Gap.Geometry.RankThreeLieAverage

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem wedgeRankThree_eq_sampled_complement {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ν : κ → Amb n) (d : Amb n) (B : End n)
    (hB : (∑ k,p k • rankOne ℝ (ν k) (ν k)) = B) :
    let J k := rankOne ℝ (ν k) (ν k)
    wedgeRankThree d B = ∑ k,p k • wedgeRankThree (d-J k d) (J k) := by
  let J k := rankOne ℝ (ν k) (ν k)
  let U k := wedgeRankThree (d-J k d) (J k)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ext ⟨i,j,k⟩
  have he (d : Amb n) (T : End n) :
      rankThreePair (wedgeRankThree d T) (e i) (e j) (e k) = wedgeTensor d T (e i) (e j) (e k) := by
    rw [rankThreePair_e]
    rfl
  change (wedgeRankThree d B).ofLp (i,j,k) = (∑ a, p a • U a).ofLp (i,j,k)
  rw [← rankThreePair_e,← rankThreePair_e,he]
  obtain ⟨L,hL⟩ := rankThreePair_linear_const (e i) (e j) (e k)
  rw [← hL,map_sum]
  simp only [hL,U,rankThreePair_smul,he]
  have hs := wedgeTensor_sampled_complement p ν d (e i) (e j) (e k)
  change (∑ a, p a*wedgeTensor (d-J a d) (J a) (e i) (e j) (e k)) =
    wedgeTensor d (∑ a,p a • J a) (e i) (e j) (e k) at hs
  rw [hB] at hs
  exact hs.symm

theorem actual_normal_wedge_normSq (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (d : Amb n) (hd : ⟪d,x⟫_ℝ = 0) :
    ‖wedgeRankThree d (complement A x)‖^2 ≤ 4*⟪d,A x d⟫_ℝ := by
  obtain ⟨p,ν,hm,hlaw⟩ := smoothPair_normal_sampling hn h
  let y : {x : Amb n // ‖x‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨hp,hP,hν,hB⟩ := hlaw y
  have hB' : (∑ i,p y i • rankOne ℝ (ν y i) (ν y i)) = proj x-A x := hB
  rw [wedgeRankThree_eq_sampled_complement (p y) (ν y) d (complement A x) hB]
  exact sampled_wedge_energy_bound (p y) (ν y) hp (fun i ↦ (hν i).1) hP d (A x) hd hB'

/-- The third term in (W14) is estimated before pairing with the
test tensor. The right side is precisely the positive quartic Fisher
quotient plus the stress energy of the charge. -/
theorem actual_normal_wedge_relative_energy (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {dW dq : Amb n} (hW : ⟪dW,x⟫_ℝ = 0) (hq : ⟪dq,x⟫_ℝ = 0)
    {w ξ B D : ℝ} (hw : 0 ≤ w) (hWB : w ≤ B)
    (hξ : |ξ| ≤ D*w) (hD : 0 ≤ D) (h0 : w = 0 → dW = 0) :
    let d := dW-ξ • dq
    ‖wedgeRankThree d (complement A x)‖^2 ≤
      8*w*(⟪A x dW,dW⟫_ℝ/w + D^2*B*⟪A x dq,dq⟫_ℝ) := by
  let d := dW-ξ • dq
  let E z := ⟪A x z,z⟫_ℝ
  have hd : ⟪d,x⟫_ℝ = 0 := by
    simp only [d,inner_sub_left,real_inner_smul_left,hW,hq,mul_zero,sub_zero]
  have hNorm := actual_normal_wedge_normSq hn h hx d hd
  rw [show ⟪d,A x d⟫_ℝ = E d from real_inner_comm _ _] at hNorm
  have hAd := (h.2.2.2 x hx).2.1
  have hEnergy : E d ≤ 2*(E dW+ξ^2*E dq) := by
    have hn := hAd.2.2.1 (dW+ξ • dq)
    unfold E d
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right] at hn ⊢
    nlinarith only [hn]
  have hq₀ : 0 ≤ E dq := hAd.2.2.1 _
  have hCoef : ξ^2 ≤ D^2*B*w := by
    have hC := pow_le_pow_left₀ (abs_nonneg _) hξ 2
    rw [sq_abs,mul_pow] at hC
    calc
      _ ≤ D^2*(w*w) := by simpa only [pow_two w] using hC
      _ ≤ D^2*(B*w) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hWB hw) (sq_nonneg _)
      _ = _ := by ring
  have hDiv : w*(E dW/w) = E dW := by
    by_cases hW0 : w = 0
    · rw [hW0,h0 hW0]
      simp [E]
    · field_simp
  change ‖wedgeRankThree d (complement A x)‖^2 ≤ 8*w*(E dW/w + D^2*B*E dq)
  refine hNorm.trans ((mul_le_mul_of_nonneg_left hEnergy (by norm_num)).trans ?_)
  calc
    _ ≤ 4*(2*(E dW+(D^2*B*w)*E dq)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hCoef hq₀) _) (by norm_num)) (by norm_num)
    _ = 8*(w*(E dW/w))+8*w*(D^2*B*E dq) := by rw [hDiv]; ring
    _ = _ := by ring

end YauGap.Geometry
