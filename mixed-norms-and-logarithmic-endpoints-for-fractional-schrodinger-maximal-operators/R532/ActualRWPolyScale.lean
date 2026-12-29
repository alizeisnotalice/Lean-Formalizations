module
public import R532.ActualRWTone

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem rwPoly_integral_nat (S:Finset ℤ)(c:ℤ→ℂ)(u:ℝ)(N:ℕ):
    (∫x in u..u+(N:ℝ),‖rwPoly S c x‖^2)=(N:ℝ)*∑ n∈S,‖c n‖^2:=by
  have hc:Continuous (fun x:ℝ=>‖rwPoly S c x‖^2):=(rwPoly_continuous S c).norm.pow 2
  induction N with
  | zero=>simp
  | succ N ih=>
    push_cast
    rw [←add_assoc,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable u (u+N))
      (hc.intervalIntegrable (u+N) (u+N+1)),ih,rwPoly_integral_unit]
    ring

theorem rwPoly_integral_interval (S:Finset ℤ)(c:ℤ→ℂ){u v:ℝ}(huv:u≤v):
    (∫x in u..v,‖rwPoly S c x‖^2)≤(v-u+1)*∑ n∈S,‖c n‖^2:=by
  let N:=⌈v-u⌉₊
  have hZ:0≤v-u:=sub_nonneg.mpr huv
  have hD:v≤u+(N:ℝ):=by linarith [Nat.le_ceil (v-u)]
  have hN:(N:ℝ)≤v-u+1:=(Nat.ceil_lt_add_one hZ).le
  have hc:Continuous (fun x:ℝ=>‖rwPoly S c x‖^2):=(rwPoly_continuous S c).norm.pow 2
  have hInt: (∫x in u..v,‖rwPoly S c x‖^2)≤∫x in u..u+(N:ℝ),‖rwPoly S c x‖^2:=by
    rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le (huv.trans hD)]
    apply setIntegral_mono_set
      ((hc.intervalIntegrable u (u+(N:ℝ))).1)
      (ae_of_all _ (fun _=>sq_nonneg _))
    exact (ae_of_all _ (fun x hx=>⟨hx.1,hx.2.trans hD⟩))
  have hE:0≤∑ n∈S,‖c n‖^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  exact hInt.trans (by rw [rwPoly_integral_nat];exact mul_le_mul_of_nonneg_right hN hE)

theorem rwPoly_scaled_01 (S:Finset ℤ)(c:ℤ→ℂ){θ:ℝ}(hθ:θ≠0):
    (∫x in (0:ℝ)..1,‖rwPoly S c (θ*x)‖^2)≤(1+1/|θ|)*∑ n∈S,‖c n‖^2:=by
  let f:ℝ→ℝ:=fun x=>‖rwPoly S c x‖^2
  change (∫x in (0:ℝ)..1,f (θ*x))≤_
  rw [intervalIntegral.integral_comp_mul_left f hθ,mul_zero,mul_one,smul_eq_mul]
  rcases lt_or_gt_of_ne hθ with h|h
  · rw [intervalIntegral.integral_symm,show θ⁻¹ * -(∫x in θ..0,f x)=(-θ)⁻¹*(∫x in θ..0,f x) by rw [inv_neg];ring,abs_of_neg h]
    have H:=rwPoly_integral_interval S c (u:=θ) (v:=0) h.le
    have hA:0< -θ:=neg_pos.mpr h
    calc
      _≤(-θ)⁻¹*((0-θ+1)*∑ n∈S,‖c n‖^2):=
        mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hA.le)
      _=_:=by field_simp [hθ] <;> ring
  · rw [abs_of_pos h]
    calc
      _≤θ⁻¹*((θ-0+1)*∑ n∈S,‖c n‖^2):=
        mul_le_mul_of_nonneg_left (rwPoly_integral_interval S c h.le) (inv_nonneg.mpr h.le)
      _=_:=by field_simp [hθ] <;> ring

end
end R532
