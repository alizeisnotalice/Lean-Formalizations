module
public import R532.ActualParabolaGrouping

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- A quantitative global L6-square decoupling bound on every interval.
A fixed aperture is permitted, and no affine change of measure is needed. -/
def GridBound (C A q:ℝ):Prop:=
  ∀ (a H:ℝ),0 < H → ∀n (f:ℕ→Packet),gridSupport C a H n f →
    mass6 (∑i  ∈  Finset.range (2^n),f i)  ≤ 
      A*q^n*∑i  ∈  Finset.range (2^n),mass6 (f i)

theorem gridBound_trivial (C:ℝ):GridBound C 1 2:=by
  intro a H hH n f hf
  have h:=mass6_trivial (Finset.range (2^n)) f
  simpa using h

theorem gridBound_block {C A q a H:ℝ}(h:GridBound C A q)(hH:0 < H)
    {n k j:ℕ}(hk:k  ≤  n)(hj:j < 2^k){f:ℕ→Packet}(hf:gridSupport C a H n f):
    mass6 (gridSum f n k j)  ≤  A*q^(n-k)*gridMass f n k j:=by
  unfold gridSum gridMass
  rw [gridBlock_shift,gridBlock_shift]
  exact h (a+(j:ℝ)*gridWidth H k) (gridWidth H k) (gridWidth_pos hH k) (n-k)
    (fun i=>f (j*2^(n-k)+i)) (gridSupport_restrict hk hj hf)

theorem energy6_grid_bound {C A q a H:ℝ}(hA:0  ≤  A)(hq:0  ≤  q)
    (h:GridBound C A q)(hH:0 < H){n k j:ℕ}(hk:k  ≤  n)(hj:j < 2^k)
    {f:ℕ→Packet}(hf:gridSupport C a H n f):
    energy6 (gridSum f n k j)  ≤  A^3*q^(3*(n-k))*gridMass f n k j^3:=by
  rw [← mass6_cube]
  have hh:=pow_le_pow_left₀ (mass6_nonneg _) (gridBound_block h hH hk hj hf) 3
  rw [mul_pow,mul_pow,← pow_mul] at hh
  convert hh using 1 <;> rw [Nat.mul_comm 3 (n-k)]

theorem nat_le_two_pow (m:ℕ):m  ≤  2^m:=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h:0 < (2:ℕ)^m:=by positivity
    omega

theorem grid_mixed_base {C A q a H:ℝ}(hA:0  ≤  A)(hq:1  ≤  q)(h:GridBound C A q)
    (hH:0 < H){n k b i j:ℕ}(hk:k  ≤  n)(hb:b  ≤  n)
    (hi:i < 2^k)(hj:j < 2^b){f:ℕ→Packet}(hf:gridSupport C a H n f):
    mixed24 (gridSum f n k i) (gridSum f n b j)  ≤ 
      A^3*q^(3*n)*gridMass f n k i*gridMass f n b j^2:=by
  let X:=gridMass f n k i
  let Y:=gridMass f n b j
  have hX:0  ≤  X:=gridMass_nonneg _ _ _ _
  have hY:0  ≤  Y:=gridMass_nonneg _ _ _ _
  have hq0:0  ≤  q:=by linarith
  have h₁:=gridBound_block h hH hk hi hf
  have h₂:=gridBound_block h hH hb hj hf
  apply (mixed24_basic _ _).trans
  have hh:(mass6 (gridSum f n k i))*(mass6 (gridSum f n b j))^2  ≤ 
      (A*q^(n-k)*X)*(A*q^(n-b)*Y)^2:=
    mul_le_mul h₁ (pow_le_pow_left₀ (mass6_nonneg _) h₂ 2)
      (sq_nonneg _) (by positivity)
  apply hh.trans
  calc
    _ = A^3*q^((n-k)+2*(n-b))*X*Y^2:=by
      rw [mul_pow,mul_pow,← pow_mul,← mul_assoc,show 2*(n-b)=(n-b)*2 by omega]
      rw [pow_add]
      ring
    _  ≤  _:=by
      have hh:=pow_le_pow_right₀ hq (show (n-k)+2*(n-b)  ≤  3*n by omega)
      gcongr

/-- The elementary numerical square-root step for the asymmetric
iteration. We save one factor q^b at each step (the exact saving is larger). -/
theorem mixed_step_numeric {P A q X Y M:ℝ}(hP:1  ≤  P)(hA:0  ≤  A)
    (hq:1  ≤  q)(hX:0  ≤  X)(hY:0  ≤  Y)(hM:0  ≤  M)
    {n b m:ℕ}(hb:b  ≤  n)(hmb:m*(2*b)  ≤  n)(hmb':(m+1)*b  ≤  n)
    (h:M^2  ≤  (P^m*A^3*q^(3*n-m*(2*b))*Y*X^2)*
          (A^3*q^(3*(n-b))*Y^3)):
    M  ≤  P^m*A^3*q^(3*n-(m+1)*b)*X*Y^2:=by
  have hq0:0  ≤  q:=by linarith
  have hP0:0  ≤  P:=by linarith
  have hPm:1  ≤  P^m:=one_le_pow₀ hP
  have hpow:q^((3*n-m*(2*b))+3*(n-b))  ≤  q^(2*(3*n-(m+1)*b)):=by
    apply pow_le_pow_right₀ hq
    have e₁:m*(2*b)=2*(m*b):=by ring
    have e₂:(m+1)*b=m*b+b:=by ring
    omega
  have hs:M^2  ≤  (P^m*A^3*q^(3*n-(m+1)*b)*X*Y^2)^2:=by
    apply h.trans
    calc
      _ = P^m*A^6*q^((3*n-m*(2*b))+3*(n-b))*X^2*Y^4:=by rw [pow_add]; ring
      _  ≤  (P^m)^2*A^6*q^(2*(3*n-(m+1)*b))*X^2*Y^4:=by
        have hPmm:P^m  ≤  (P^m)^2:=by nlinarith
        gcongr
      _ = _:=by
        rw [show 2*(3*n-(m+1)*b)=(3*n-(m+1)*b)*2 by omega,pow_mul]
        ring
  by_contra! hh
  exact (not_lt_of_ge hs) (pow_lt_pow_left₀ (n:=2) hh (by positivity) (by norm_num))

/-- Actual k=2 efficient scale-doubling iteration, with all original
dyadic Fourier support and separation conditions. This is the heart of
the all-scale parabola decoupling proof. -/
theorem grid_mixed_iteration {C A q a H τ:ℝ}(hC:0  ≤  C)(hA:0  ≤  A)(hq:1  ≤  q)
    (h:GridBound C A q)(hH:0 < H)(hτ:0 < τ){B:ℕ}
    (hB:10*(3*C+1)  ≤  2*τ*(B:ℝ)) {n:ℕ}{f:ℕ→Packet}(hf:gridSupport C a H n f)
    (m:ℕ):
    ∀ {k b i j:ℕ},k ≤ n → k ≤ 2*b → 2^m*b ≤ n → i<2^k → j<2^b →
      gridSeparated a H τ k i b j →
      mixed24 (gridSum f n k i) (gridSum f n b j)  ≤ 
        (((B+1:ℕ):ℝ)^m)*A^3*q^(3*n-m*b)*gridMass f n k i*gridMass f n b j^2:=by
  induction m with
  | zero =>
    intro k b i j hk hkb hbn hi hj hsep
    simp only [pow_zero,one_mul,Nat.zero_mul,Nat.sub_zero] at *
    exact grid_mixed_base hA hq h hH hk (by simpa using hbn) hi hj hf
  | succ m ih =>
    intro k b i j hk hkb hstep hi hj hsep
    let P:ℝ:=(B+1:ℕ)
    have hP:1  ≤  P:=by unfold P; exact_mod_cast (show 1 ≤ B+1 by omega)
    have hnew:2^m*(2*b)  ≤  n:=by
      rw [pow_succ] at hstep
      convert hstep using 1 <;> ring
    have hbb:2*b  ≤  n:=(Nat.le_mul_of_pos_left _ (by positivity:0<2^m)).trans hnew
    have hbn:b  ≤  n:=by omega
    have hmmb:m*(2*b)  ≤  n:=(Nat.mul_le_mul_right _ (nat_le_two_pow m)).trans hnew
    have hmmb':(m+1)*b  ≤  n:=(Nat.mul_le_mul_right _ (nat_le_two_pow (m+1))).trans hstep
    have hR:=grid_mixed_refine hC hH hτ hkb hbb hi hj hf hsep hB
    apply hR.trans
    have hlocal:∀u  ∈  gridBlock (2*b) k i,
      mixed24 (gridSum f n (2*b) u) (gridSum f n b j)  ≤ 
        P^m*A^3*q^(3*n-(m+1)*b)*gridMass f n (2*b) u*gridMass f n b j^2:=by
      intro u hu
      let X:=gridMass f n (2*b) u
      let Y:=gridMass f n b j
      let F:=gridSum f n (2*b) u
      let G:=gridSum f n b j
      have hu':=Finset.mem_range.mp (gridBlock_subset hkb hi hu)
      have hsep':=gridSeparated_symm (gridSeparated_refine_left hH hkb hu hsep)
      have h₁:=ih hbn (show b ≤ 2*(2*b) by omega) hnew hj hu' hsep'
      have h₂:=energy6_grid_bound hA (by linarith) h hH hbn hj hf
      have hx:0  ≤  X:=gridMass_nonneg _ _ _ _
      have hy:0  ≤  Y:=gridMass_nonneg _ _ _ _
      have hm:0  ≤  mixed24 F G:=mixed24_nonneg _ _
      have hs:mixed24 F G^2 ≤ 
          (P^m*A^3*q^(3*n-m*(2*b))*Y*X^2)*
          (A^3*q^(3*(n-b))*Y^3):=
        (mixed24_swap F G).trans
          (mul_le_mul h₁ h₂ (energy6_nonneg G) (by positivity))
      exact mixed_step_numeric hP hA hq hx hy hm hbn hmmb hmmb' hs
    have hsum:=Finset.sum_le_sum hlocal
    calc
      _  ≤  P*∑u  ∈  gridBlock (2*b) k i,
          P^m*A^3*q^(3*n-(m+1)*b)*gridMass f n (2*b) u*gridMass f n b j^2:=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = _:=by
        rw [← Finset.sum_mul]
        rw [← Finset.mul_sum,gridMass_partition f hkb hbb]
        unfold P
        rw [pow_succ]
        ring

end
end R532.Decoupling
