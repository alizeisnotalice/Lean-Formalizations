module

public import R543.ActualGridCoupling
public import R543.ActualGaussianFrequency

@[expose] public section

namespace R543.Actual

open R339.Actual R339.CSWZ MeasureTheory Set Metric Finset
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def gridExpKernel {d:ℕ}(δ:ℝ)(p q:Param d):ℝ := Real.exp (-(dist p q/δ))

def gridRowSeries (d:ℕ)(n:ℕ):ℝ :=
  ((2*(n+1)+3:ℕ):ℝ)^d*Real.exp (-(n:ℝ))

theorem gridRowSeries_summable (d:ℕ) : Summable (gridRowSeries d) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d (by norm_num : 0 < (1:ℝ)))
  let C := (5:ℝ)^d*Real.exp 1
  have H : Summable (fun n:ℕ=>C*((n+1:ℕ):ℝ)^d*Real.exp (-1*((n+1:ℕ):ℝ))) := by
    convert hs.mul_left C using 1
    funext n
    ring
  refine H.of_nonneg_of_le (fun n=>by unfold gridRowSeries;positivity) ?_
  intro n
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ ((2*(n+1)+3:ℕ):ℝ))
    (show ((2*(n+1)+3:ℕ):ℝ) ≤ 5*((n+1:ℕ):ℝ) by push_cast;linarith) d
  unfold gridRowSeries C
  rw [mul_pow] at h
  calc
    _  ≤  (5:ℝ)^d*(((n+1:ℕ):ℝ)^d)*Real.exp (-(n:ℝ)) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by
      have he : Real.exp (-(n:ℝ))=Real.exp 1*Real.exp (-1*((n+1:ℕ):ℝ)) := by
        rw [←Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring

def gridRowConstant (d:ℕ):ℝ := ∑'n,gridRowSeries d n

theorem gridRowConstant_pos (d:ℕ) : 0 < gridRowConstant d := by
  have h : gridRowSeries d 0 ≤ gridRowConstant d :=
    (gridRowSeries_summable d).le_tsum 0 (fun n _=>by unfold gridRowSeries;positivity)
  exact (show 0 < gridRowSeries d 0 by unfold gridRowSeries;positivity).trans_le h

/-- Uniform row estimate for the actual grid, via genuine annuli and
the checked overlap cardinal, even when the finite carrier is sparse. -/
theorem gridExpKernel_row {d:ℕ}{δ:ℝ}(hδ:0 < δ)(P:Finset (Param d))
    (hP:GridPoints δ P)(p:Param d) : ∑q∈P,gridExpKernel δ p q ≤ gridRowConstant d := by
  let N (q:Param d):ℕ := ⌊dist p q/δ⌋₊
  let I := P.image N
  have hN0 (q:Param d): 0 ≤ dist p q/δ := by positivity
  have hmap : ∀q∈P,N q∈I := fun q hq=>Finset.mem_image_of_mem _ hq
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  refine (Finset.sum_le_sum (fun n hn=>?_)).trans (Summable.sum_le_tsum I
    (fun n _=>by unfold gridRowSeries;positivity) (gridRowSeries_summable d))
  let A := P.filter (fun q=>N q=n)
  have hCard : A.card ≤ (2*(n+1)+3)^d := by
    have hSub : A ⊆ P.filter (fun q=>p∈ball q (((n+1:ℕ):ℝ)*δ)) := by
      intro q hq
      obtain ⟨hqP,hqn⟩:=Finset.mem_filter.mp hq
      have hlt := Nat.lt_floor_add_one (dist p q/δ)
      dsimp [N] at hqn
      rw [hqn] at hlt
      exact Finset.mem_filter.mpr ⟨hqP,by
        change dist p q < _
        exact (div_lt_iff₀ hδ).mp (by push_cast;exact hlt)⟩
    exact (Finset.card_le_card hSub).trans (gridBall_point_overlap hδ P hP (n+1) p)
  have hPoint : ∀q∈A,gridExpKernel δ p q ≤ Real.exp (-(n:ℝ)) := by
    intro q hq
    have hqN := (Finset.mem_filter.mp hq).2
    have hf := Nat.floor_le (hN0 q)
    change N q=n at hqN
    change (N q:ℝ) ≤ dist p q/δ at hf
    rw [hqN] at hf
    exact Real.exp_le_exp.mpr (neg_le_neg hf)
  change ∑q∈A,gridExpKernel δ p q ≤ gridRowSeries d n
  calc
    _  ≤  ∑q∈A,Real.exp (-(n:ℝ)) := Finset.sum_le_sum hPoint
    _ = (A.card:ℝ)*Real.exp (-(n:ℝ)) := by simp
    _  ≤  _ := by
      unfold gridRowSeries
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (Real.exp_nonneg _)

theorem gridExpKernel_symmetric {d:ℕ}(δ:ℝ)(p q:Param d) :
    gridExpKernel δ p q=gridExpKernel δ q p := by rw [gridExpKernel,gridExpKernel,dist_comm]

/-- Positive grid quadratic form bounded by the true ℓ² energy. -/
theorem gridExpKernel_quadratic {d:ℕ}{δ:ℝ}(hδ:0 < δ)(P:Finset (Param d))
    (hP:GridPoints δ P)(w:Param d → ℝ) :
    (∑p∈P,∑q∈P,w p*w q*gridExpKernel δ p q)  ≤  gridRowConstant d*finiteL2Square P w := by
  let K : Param d → Param d → ℝ := gridExpKernel δ
  have hs : ∀p q, K p q=K q p := gridExpKernel_symmetric δ
  have hp : ∀p q,0 ≤ K p q := fun p q=>Real.exp_nonneg _
  let V (p q:Param d):ℝ := (w p^2+w q^2)/2*K p q
  have hM:∀p∈P,∀q∈P,w p*w q*K p q ≤ V p q := by
    intro p hp' q hq'
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w p-w q)]) (hp p q)
  refine (Finset.sum_le_sum (fun p hp'=>Finset.sum_le_sum (hM p hp'))).trans ?_
  have he : (∑p∈P,∑q∈P,V p q) = ∑p∈P,∑q∈P,w p^2*K p q := by
    have hS : (∑p∈P,∑q∈P,w q^2*K p q)=(∑p∈P,∑q∈P,w p^2*K p q) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [hs q p]
    unfold V
    simp only [add_div,add_mul,div_mul_eq_mul_div,Finset.sum_add_distrib]
    simp_rw [←Finset.sum_div]
    rw [hS]
    ring
  rw [he]
  simp_rw [←Finset.mul_sum]
  calc
    _  ≤  ∑p∈P,w p^2*gridRowConstant d := Finset.sum_le_sum
      (fun p _=>mul_le_mul_of_nonneg_left (gridExpKernel_row hδ P hP p) (sq_nonneg _))
    _ = _ := by rw [finiteL2Square,←Finset.sum_mul,mul_comm]

/-- The joint displacement inequality with the true Euclidean Gaussian. -/
theorem Gaussian_rounding_point_bound {d:ℕ}{δ:ℝ}(hδ:0 < δ)(m:ℕ)
    (x y p q:Param d)(hx:dist x p ≤ (m:ℝ)*δ)(hy:dist y q ≤ (m:ℝ)*δ) :
    Real.exp (-((δ⁻¹)^2*(2*Real.pi)^2*‖(WithLp.toLp 2 (x-y):EVec d)‖^2)/2)
       ≤  Real.exp (2*(m:ℝ)+1)*gridExpKernel δ p q := by
  let D := ‖(WithLp.toLp 2 (x-y):EVec d)‖
  have hD : dist x y ≤ D := by
    exact (dist_eq_norm _ _).trans_le (coordLift_norm_ge (x-y))
  have hTri : dist p q ≤ 2*(m:ℝ)*δ+D := by
    have h1 := dist_triangle p x q
    have h2 := dist_triangle x y q
    rw [dist_comm p x] at h1
    linarith
  have hDiv : dist p q/δ ≤ 2*(m:ℝ)+δ⁻¹*D := by
    apply (div_le_iff₀ hδ).mpr
    convert hTri using 1
    field_simp [hδ.ne'] <;> ring
  unfold gridExpKernel
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hPi : 1 ≤ (2*Real.pi)^2/2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hsq : (δ⁻¹*D)^2 ≤ ((δ⁻¹)^2*(2*Real.pi)^2*D^2)/2 := by
    calc
      _  ≤  ((δ⁻¹*D)^2)*((2*Real.pi)^2/2) := by nlinarith only [mul_le_mul_of_nonneg_left hPi (sq_nonneg (δ⁻¹*D))]
      _ = _ := by ring
  change -((δ⁻¹)^2*(2*Real.pi)^2*D^2)/2  ≤  _
  nlinarith [sq_nonneg (δ⁻¹*D-1/2)]

end
end R543.Actual
