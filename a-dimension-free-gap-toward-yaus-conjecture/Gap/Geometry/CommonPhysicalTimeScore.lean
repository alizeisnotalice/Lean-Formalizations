module

public import Gap.Geometry.CommonPhysicalAngleAverage
public import Gap.Moving.ActualTimeIdentity

/-! # Actual common (W18) with the full projected error -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_projected_time_score (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L C : ℝ} (ht : 0 < t) (hC : 0 < C) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ S.U) (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) (hv : S.scale t x ≤ C*s) :
    let v := S.scale t x
    let J := ∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n (weighted ρ) A S.weight l x e
    let D := lineComplement e (sphereBivector n x (gradS (S.scale t) x))
    let E := movingBivectorError n (weighted ρ) A S.weight S.scale t L x e
    let I := J+(200/49 : ℝ)*‖E‖^2/v
    let b := 96*(v-saturatedScale s S.U heatCutoff S.density t x)-(49/200 : ℝ)*v
    0 ≤ I ∧ 0 < b ∧ ‖D‖^2 ≤ I*b := by
  intro v J D E I b
  obtain ⟨hJ,hβ,hN⟩ := actual_common_normal_angle_average S hs ht hC htL hL htU hCut htSmall hSmall hx he hv
  let R := averagedWeakNormal n (weighted ρ) A S.weight t L x e
  let β := t*deriv (fun r => S.scale r x) t-(49/100 : ℝ)*v
  change 0 ≤ β at hβ
  change 0 ≤ J at hJ
  change ‖R‖^2 ≤ J*β at hN
  have hv₀ : 0 < v := (S.temporal hs hx ht htU).1
  have hβ' : β+(49/200 : ℝ)*v = b := by
    dsimp only [β,b,v]
    rw [(S.scale_hasDerivAt hs hx ht (by linarith only [ht,htU])).deriv]
    field_simp [ht.ne']
    <;> ring
  have hb : 0 < b := hβ' ▸ add_pos_of_nonneg_of_pos hβ (mul_pos (by norm_num) hv₀)
  have hI : 0 ≤ I := add_nonneg hJ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hv₀.le)
  have hRE : R+E = D := by
    dsimp only [R,E,movingBivectorError,D]
    abel
  have h := moving_score_with_error (E := E) (v := (49/25 : ℝ)*v) hJ hβ
    (mul_pos (by norm_num) hv₀) hN
  have hE' : 8*‖E‖^2/((49/25 : ℝ)*v) = (200/49 : ℝ)*‖E‖^2/v := by
    field_simp [hv₀.ne']
    <;> ring
  have hFactor : (49/25 : ℝ)*v/8 = (49/200 : ℝ)*v := by ring
  rw [hRE,hE',hFactor,hβ'] at h
  exact ⟨hI,hb,h⟩

end YauGap.Geometry
