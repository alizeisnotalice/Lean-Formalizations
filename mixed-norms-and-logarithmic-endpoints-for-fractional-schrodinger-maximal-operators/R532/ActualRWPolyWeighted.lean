module
public import R532.ActualRWPolyScale
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTone_norm (n:ℤ)(x:ℝ):‖rwTone n x‖=1:=Complex.norm_exp_ofReal_mul_I _

theorem rwPoly_norm_bound (S:Finset ℤ)(c:ℤ→ℂ)(x:ℝ):‖rwPoly S c x‖≤∑ n∈S,‖c n‖:=by
  unfold rwPoly
  exact (norm_sum_le _ _).trans_eq (by simp [norm_mul,rwTone_norm])

theorem rwPoly_series_weight_summable:Summable (fun n:ℤ=>1/(1+|(n:ℝ)|)^2):=by
  have H:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2):=
    (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · convert H using 1
    funext n
    simp [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),add_comm (1:ℝ)]
  · convert H using 1
    funext n
    simp [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),add_comm (1:ℝ)]

theorem rwSchwartz_weight_bound (f:SchwartzMap ℝ ℂ):
    ∃A:ℝ,0<A∧∀x:ℝ,(1+|x|)*‖f x‖≤A:=by
  let A:=1+(SchwartzMap.seminorm ℝ 0 0) f+(SchwartzMap.seminorm ℝ 1 0) f
  refine ⟨A,by positivity,?_⟩
  intro x
  have h₀:=SchwartzMap.norm_le_seminorm ℝ f x
  have h₁:=SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 x
  rw [pow_one,Real.norm_eq_abs] at h₁
  unfold A
  nlinarith only [h₀,h₁]

/-- For every actual Schwartz weight, periodic polynomial energy
can be integrated on the entire frequency line with a constant
independent of the number and choice of integer intercepts. -/
theorem rwPoly_weighted_schwartz (f:SchwartzMap ℝ ℂ):
    ∃A:ℝ,0<A∧∀S:Finset ℤ,∀c:ℤ→ℂ,
      Integrable (fun x=>‖f x‖^2*‖rwPoly S c x‖^2)∧
      (∫x,‖f x‖^2*‖rwPoly S c x‖^2)≤A*∑ n∈S,‖c n‖^2:=by
  obtain ⟨B,hB,hBd⟩:=rwSchwartz_weight_bound f
  let A:=1+4*B^2*(∑' n:ℤ,1/(1+|(n:ℝ)|)^2)
  have hSer:0≤∑' n:ℤ,1/(1+|(n:ℝ)|)^2:=tsum_nonneg (fun _=>by positivity)
  have hA:0<A:=by unfold A;positivity
  refine ⟨A,hA,?_⟩
  intro S c
  let E:ℝ:=∑ n∈S,‖c n‖^2
  let M:ℝ:=∑ n∈S,‖c n‖
  have hM:0≤M:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hE:0≤E:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let G:ℝ→ℝ:=fun x=>‖f x‖^2*‖rwPoly S c x‖^2
  have hG:Continuous G:=(f.continuous.norm.pow 2).mul ((rwPoly_continuous S c).norm.pow 2)
  have hInt:Integrable G:=by
    apply (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f*M^2)).mono' hG.aestronglyMeasurable
    apply ae_of_all
    intro x
    have H₁:‖f x‖^2≤(SchwartzMap.seminorm ℝ 0 0) f*‖f x‖:=by
      rw [sq];exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg _)
    have H₂:‖rwPoly S c x‖^2≤M^2:=pow_le_pow_left₀ (norm_nonneg _) (rwPoly_norm_bound S c x) _
    change ‖G x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    change _≤(SchwartzMap.seminorm ℝ 0 0) f*M^2*‖f x‖
    exact (mul_le_mul H₁ H₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨hInt,?_⟩
  have hUnit(n:ℤ):(∫ x in (n:ℝ)..(n:ℝ)+1,G x)≤4*B^2/(1+|(n:ℝ)|)^2*E:=by
    have hW(x:ℝ)(hx:x∈Icc (n:ℝ) ((n:ℝ)+1)):
        ‖f x‖^2≤4*B^2/(1+|(n:ℝ)|)^2:=by
      have hxN:|(n:ℝ)-x|≤1:=abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have hN:|(n:ℝ)|≤1+|x|:=by
        have H:=abs_add_le ((n:ℝ)-x) x
        rw [sub_add_cancel] at H
        exact H.trans (add_le_add hxN le_rfl)
      have H:(1+|(n:ℝ)|)*‖f x‖≤2*B:=by
        have H₁:1+|(n:ℝ)|≤2*(1+|x|):=by linarith [abs_nonneg x]
        nlinarith only [mul_le_mul_of_nonneg_right H₁ (norm_nonneg (f x)),hBd x]
      have hPos:0<1+|(n:ℝ)|:=by positivity
      have H':‖f x‖≤(2*B)/(1+|(n:ℝ)|):=(le_div_iff₀ hPos).2 (by simpa only [mul_comm] using H)
      exact (pow_le_pow_left₀ (norm_nonneg _) H' 2).trans_eq (by rw [div_pow];ring)
    have hC:Continuous (fun x=> (4*B^2/(1+|(n:ℝ)|)^2)*‖rwPoly S c x‖^2):=
      continuous_const.mul ((rwPoly_continuous S c).norm.pow 2)
    calc
      _≤∫x in (n:ℝ)..(n:ℝ)+1, (4*B^2/(1+|(n:ℝ)|)^2)*‖rwPoly S c x‖^2:=
        intervalIntegral.integral_mono_on (by linarith) (hG.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
          (fun x hx=>mul_le_mul_of_nonneg_right (hW x hx) (sq_nonneg _))
      _=_:=by rw [intervalIntegral.integral_const_mul,rwPoly_integral_unit]
  have hSum:=hInt.hasSum_intervalIntegral 0
  simp only [zero_add] at hSum
  change (∫x,G x)≤A*E
  rw [←hSum.tsum_eq]
  have hBound:Summable (fun n:ℤ=>4*B^2/(1+|(n:ℝ)|)^2*E):=by
    convert (rwPoly_series_weight_summable.mul_left (4*B^2)).mul_right E using 1
    funext n
    ring
  apply (Summable.tsum_le_tsum hUnit hSum.summable hBound).trans
  have hEq:(∑' n:ℤ,4*B^2/(1+|(n:ℝ)|)^2*E)=(4*B^2*(∑' n:ℤ,1/(1+|(n:ℝ)|)^2))*E:=by
    simp_rw [div_eq_mul_inv,one_mul]
    rw [tsum_mul_right,tsum_mul_left]
  rw [hEq]
  unfold A
  nlinarith only [hE]

end
end R532
