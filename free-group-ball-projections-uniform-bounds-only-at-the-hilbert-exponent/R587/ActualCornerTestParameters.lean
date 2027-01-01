module
public import R587.ActualCornerCodingBadWeight
public import R587.ActualCornerToeplitzNorms
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem cornerTest_parameters {M:ℕ}(hM:1000≤M) :
    let k:=codingK 100000 M
    let h:=cornerPaperH M
    8≤ k ∧ M^2≤ k ∧ 1600≤ (k:ℝ)*h ∧ 0<h^2 ∧ h^2≤1/16 ∧
      4096*((codingN M:ℕ):ℝ)/(h^2*(k:ℝ)^2)≤(1/1000:ℝ)/2:=by
  dsimp only
  let k:=codingK 100000 M
  let m:ℝ:=M
  have hm:1000 ≤ m :=by dsimp [m]; exact_mod_cast hM
  have hm0:0 < m :=by linarith
  have hm1:1 ≤ m :=by linarith
  have hK:100000*m^3≤ (k:ℝ):=(codingK_bounds (by norm_num:0<(100000:ℝ)) (by omega:0<M)).1
  have hm2:1≤ m^2:=one_le_pow₀ hm1
  have hm3:1≤ m^3:=one_le_pow₀ hm1
  have hk:0<(k:ℝ):=by nlinarith
  have h8:8≤ k:=by exact_mod_cast (show (8:ℝ)≤ (k:ℝ) by nlinarith)
  have hM2:m^2≤ (k:ℝ):=by
    have H:=mul_le_mul_of_nonneg_left hm1 (sq_nonneg m)
    nlinarith
  have hM2':M^2≤ k:=by dsimp [m] at hM2; exact_mod_cast hM2
  have hH:cornerPaperH M=1/m:=rfl
  refine ⟨h8,hM2',?_,?_,?_,?_⟩
  · rw [hH,mul_one_div]; apply (le_div_iff₀ hm0).2
    nlinarith [mul_le_mul_of_nonneg_right hm2 hm0.le]
  · rw [hH]; positivity
  · have HH:=cornerPaperH_small hM
    have HH0:=cornerPaperH_pos (by omega:0<M)
    nlinarith
  · rw [hH,codingN,Nat.cast_pow]
    change 4096*m^4/((1/m)^2*(k:ℝ)^2)≤(1/1000:ℝ)/2
    have hD:0<(1/m)^2*(k:ℝ)^2:=by positivity
    apply (div_le_iff₀ hD).2
    have H:=pow_le_pow_left₀ (show 0≤100000*m^3 by positivity) hK 2
    have Hm:0< m^2:=by positivity
    field_simp
    nlinarith

theorem cornerTest_center {M:ℕ}(hM:1000≤M)
    (D:SmallRadialProjection (codingK 100000 M)):
    let k:=codingK 100000 M;let n:=codingN M
    let h:=cornerPaperH M
    let δ:=h^2
    let hδ:= (cornerTest_parameters hM).2.2.2.1
    let hδ1:= (cornerTest_parameters hM).2.2.2.2.1
    let α:=paperCornerAlpha M (by omega)
    let β:=paperCornerBeta M (by omega)
    ∃ c:ℕ,(c:ℝ)≤33*(n:ℝ) ∧
      (paperSkeletonLaw (n:=n) D hδ hδ1 α β).toMeasure.real {s|(k:ℝ)/4 < |(s.d:ℝ)-c|}≤(1/1000:ℝ)/2:=by
  dsimp only
  obtain ⟨c,hnear,hc,ht⟩:=paperDegree_center_and_tail (codingN M) (codingN_pos (by omega))
    (cornerTest_parameters hM).2.2.2.1 (cornerTest_parameters hM).2.2.2.2.1
    (paperCornerAlpha M (by omega)) (paperCornerBeta M (by omega)) (cornerTest_parameters hM).1
  refine ⟨c,hc,?_⟩
  have HE:=paperSkeletonLaw_degree (n:=codingN M) D (cornerTest_parameters hM).2.2.2.1 (cornerTest_parameters hM).2.2.2.2.1 (paperCornerAlpha M (by omega)) (paperCornerBeta M (by omega)) {x:ℕ|(codingK 100000 M:ℝ)/4 < |(x:ℝ)-c|}
  change ((paperSkeletonLaw D _ _ _ _).toMeasure {s|s.d∈{x:ℕ|(codingK 100000 M:ℝ)/4 < |(x:ℝ)-c|}}).toReal≤_
  rw [HE]
  exact ht.trans (cornerTest_parameters hM).2.2.2.2.2
end PaperGenerator
end R587
