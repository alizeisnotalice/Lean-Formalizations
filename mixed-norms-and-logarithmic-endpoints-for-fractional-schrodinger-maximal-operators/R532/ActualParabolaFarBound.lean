module
public import R532.ActualParabolaIteration

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- The cardinality loss of dividing both separated coarse intervals
into depth b is at most 16^b. -/
theorem grouping_loss_le (b h:ℕ):
    (2:ℝ)^(b-h)*((2:ℝ)^(b-h))^3 ≤ (16:ℝ)^b:=by
  rw [← pow_mul,← pow_add,show b-h+(b-h)*3=4*(b-h) by omega,
    pow_mul,show (2:ℝ)^4=16 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

theorem grouping_loss_absorb {q:ℝ}(hq:1 ≤ q){m b n:ℕ}(hm:1 ≤ m)
    (hmb:m*b ≤ n)(hp:16 ≤ q^(m-1)):
    (16:ℝ)^b*q^(3*n-m*b) ≤ q^(3*n-b):=by
  have hq0:0 ≤ q:=by linarith
  have hmb':(m-1)*b+b=m*b:=by
    calc
      _ = (m-1+1)*b:=by ring
      _ = _:=by rw [show m-1+1=m by omega]
  have h₁:=pow_le_pow_left₀ (show 0 ≤ (16:ℝ) by norm_num) hp b
  rw [← pow_mul] at h₁
  calc
    _  ≤  q^((m-1)*b)*q^(3*n-m*b):=mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _:=by
      rw [←pow_add]
      congr 1
      omega

/-- Actual separated coarse mixed moment. The finite doubling iteration
absorbs the entire crude grouping loss, leaving a positive scale saving. -/
theorem grid_far_mixed {C A q a H τ:ℝ}(hC:0 ≤ C)(hA:0 ≤ A)(hq:1 ≤ q)
    (h:GridBound C A q)(hH:0 < H)(hτ:0 < τ){B:ℕ}
    (hB:10*(3*C+1) ≤ 2*τ*(B:ℝ)) {n h₀ b m i j:ℕ}
    (hhb:h₀ ≤ b)(hstep:2^m*b ≤ n)(hm:1 ≤ m)(hp:16 ≤ q^(m-1))
    (hi:i < 2^h₀)(hj:j < 2^h₀){f:ℕ→Packet}(hf:gridSupport C a H n f)
    (hsep:gridSeparated a H τ h₀ i h₀ j):
    mixed24 (gridSum f n h₀ i) (gridSum f n h₀ j)  ≤ 
      (((B+1:ℕ):ℝ)^m)*A^3*q^(3*n-b)*gridMass f n h₀ i*gridMass f n h₀ j^2:=by
  let P:ℝ:=(B+1:ℕ)
  let I:=gridBlock b h₀ i
  let J:=gridBlock b h₀ j
  let X:=fun u=>gridMass f n b u
  let Y:=fun v=>gridMass f n b v
  let K:=P^m*A^3*q^(3*n-m*b)
  have hq0:0 ≤ q:=by linarith
  have hK:0 ≤ K:=by unfold K P; positivity
  have hbn:b ≤ n:=(Nat.le_mul_of_pos_left _ (by positivity:0 < (2:ℕ)^m)).trans hstep
  have hmemb:m*b ≤ n:=(Nat.mul_le_mul_right _ (nat_le_two_pow m)).trans hstep
  have hb₂:b ≤ 2*b:=by omega
  have hgroup:mixed24 (gridSum f n h₀ i) (gridSum f n h₀ j)  ≤ 
      ((I.card:ℝ)*(J.card:ℝ)^3)*∑u  ∈  I,∑v  ∈  J,mixed24 (gridSum f n b u) (gridSum f n b v):=by
    have hh:=mixed24_grouping I J (fun u=>gridSum f n b u) (fun v=>gridSum f n b v)
    unfold I J at hh
    rw [gridSum_partition f hhb hbn,gridSum_partition f hhb hbn] at hh
    exact hh
  have hlocal:∀u ∈ I,∀v ∈ J,mixed24 (gridSum f n b u) (gridSum f n b v)  ≤  K*X u*Y v^2:=by
    intro u hu v hv
    have hu':=Finset.mem_range.mp (gridBlock_subset hhb hi hu)
    have hv':=Finset.mem_range.mp (gridBlock_subset hhb hj hv)
    have hsep':=gridSeparated_refine_right hH hhb hv
      (gridSeparated_refine_left hH hhb hu hsep)
    exact grid_mixed_iteration hC hA hq h hH hτ hB hf m hbn hb₂ hstep hu' hv' hsep'
  have hsum: (∑u ∈ I,∑v ∈ J,mixed24 (gridSum f n b u) (gridSum f n b v))  ≤ 
      K*gridMass f n h₀ i*gridMass f n h₀ j^2:=by
    calc
      _  ≤  ∑u ∈ I,∑v ∈ J,K*X u*Y v^2:=Finset.sum_le_sum (fun u hu=>Finset.sum_le_sum (hlocal u hu))
      _ = K*(∑u ∈ I,X u)*(∑v ∈ J,Y v^2):=by
        simp only [←Finset.mul_sum,←Finset.sum_mul]
      _  ≤  K*(∑u ∈ I,X u)*(∑v ∈ J,Y v)^2:=by
        apply mul_le_mul_of_nonneg_left
          (Finset.sum_sq_le_sq_sum_of_nonneg fun v hv=>gridMass_nonneg _ _ _ _) (by
            exact mul_nonneg hK (Finset.sum_nonneg fun u hu=>gridMass_nonneg _ _ _ _))
      _ = _:=by
        unfold X Y I J
        rw [gridMass_partition f hhb hbn,gridMass_partition f hhb hbn]
  have hcard:(I.card:ℝ)*(J.card:ℝ)^3 ≤ (16:ℝ)^b:=by
    unfold I J
    rw [gridBlock_card,gridBlock_card]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact grouping_loss_le b h₀
  calc
    _  ≤  _:=hgroup
    _  ≤  (16:ℝ)^b*(K*gridMass f n h₀ i*gridMass f n h₀ j^2):=
      mul_le_mul hcard hsum (by unfold mixed24; positivity) (by positivity)
    _  ≤  _:=by
      unfold K
      have hh:=grouping_loss_absorb hq hm hmemb hp
      have he:(16:ℝ)^b*(P^m*A^3*q^(3*n-m*b)*gridMass f n h₀ i*gridMass f n h₀ j^2)=
          ((16:ℝ)^b*q^(3*n-m*b))*(P^m*A^3*gridMass f n h₀ i*gridMass f n h₀ j^2):=by ring
      rw [he]
      have hnon:0 ≤ P^m*A^3*gridMass f n h₀ i*gridMass f n h₀ j^2:=by
        exact mul_nonneg (mul_nonneg (by unfold P; positivity) (gridMass_nonneg _ _ _ _)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hh hnon).trans_eq (by unfold P; ring)

-- The proof below is purely numerical: compare both sixth powers.
theorem L3_from_far_moments {f g:Packet}{P A q X Y:ℝ}{n m b d:ℕ}
    (hP:1 ≤ P)(hA:0 ≤ A)(hq:1 ≤ q)(hX:0 ≤ X)(hY:0 ≤ Y)
    (hb:b=3*d)(hbn:b ≤ n)
    (h₁:mixed24 f g ≤ P^m*A^3*q^(3*n-b)*X*Y^2)
    (h₂:mixed24 g f ≤ P^m*A^3*q^(3*n-b)*Y*X^2):
    packetNorm 3 (packetMul f g)  ≤  P^m*A*q^(n-d)*Real.sqrt (X*Y):=by
  have hP0:0 ≤ P:=by linarith
  have hq0:0 ≤ q:=by linarith
  have hxy:=mul_nonneg hX hY
  have hPm:1 ≤ P^m:=one_le_pow₀ hP
  have hPm6:(P^m)^2 ≤ (P^m)^6:=pow_le_pow_right₀ hPm (by norm_num)
  have hcoeff:3*n-b=3*(n-d):=by omega
  have h₀:=product_L3_six f g
  have hm:=mul_le_mul h₁ h₂ (mixed24_nonneg _ _) (by positivity)
  have hpow:packetNorm 3 (packetMul f g)^6 ≤ (P^m*A*q^(n-d)*Real.sqrt (X*Y))^6:=by
    apply h₀.trans (hm.trans _)
    rw [hcoeff,pow_mul]
    calc
      _ = (P^m)^2*A^6*(q^(n-d))^6*(X*Y)^3:=by ring
      _  ≤  (P^m)^6*A^6*(q^(n-d))^6*(X*Y)^3:=by gcongr
      _ = _:=by
        rw [mul_pow,mul_pow,mul_pow,show (Real.sqrt (X*Y))^6=(X*Y)^3 by
          rw [show (6:ℕ)=2*3 by norm_num,pow_mul,Real.sq_sqrt hxy]]
        ring
  by_contra! hn
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ (n:=6) hn (by positivity) (by norm_num))

theorem grid_far_product {C A q a H τ:ℝ}(hC:0 ≤ C)(hA:0 ≤ A)(hq:1 ≤ q)
    (h:GridBound C A q)(hH:0 < H)(hτ:0 < τ){B:ℕ}
    (hB:10*(3*C+1) ≤ 2*τ*(B:ℝ)) {n h₀ b m d i j:ℕ}
    (hhb:h₀ ≤ b)(hstep:2^m*b ≤ n)(hm:1 ≤ m)(hp:16 ≤ q^(m-1))(hb:b=3*d)
    (hi:i < 2^h₀)(hj:j < 2^h₀){f:ℕ→Packet}(hf:gridSupport C a H n f)
    (hsep:gridSeparated a H τ h₀ i h₀ j):
    packetNorm 3 (packetMul (gridSum f n h₀ i) (gridSum f n h₀ j)) ≤ 
      (((B+1:ℕ):ℝ)^m)*A*q^(n-d)*((gridMass f n h₀ i+gridMass f n h₀ j)/2):=by
  have hbn:b ≤ n:=(Nat.le_mul_of_pos_left _ (by positivity:0 < (2:ℕ)^m)).trans hstep
  have hP:1 ≤ ((B+1:ℕ):ℝ):=by exact_mod_cast (show 1 ≤ B+1 by omega)
  have h₁:=grid_far_mixed hC hA hq h hH hτ hB hhb hstep hm hp hi hj hf hsep
  have h₂:=grid_far_mixed hC hA hq h hH hτ hB hhb hstep hm hp hj hi hf (gridSeparated_symm hsep)
  have hx:=gridMass_nonneg f n h₀ i
  have hy:=gridMass_nonneg f n h₀ j
  have hh:=L3_from_far_moments hP hA hq hx hy hb hbn h₁ h₂
  exact hh.trans (mul_le_mul_of_nonneg_left (sqrt_mul_le_average hx hy) (by positivity))

end
end R532.Decoupling
