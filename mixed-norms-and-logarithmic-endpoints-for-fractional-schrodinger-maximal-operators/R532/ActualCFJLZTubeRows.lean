module
public import R532.ActualCFJLZLeafEnergy
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem lineDecay_int_summable {N:ℕ}(hN:1 < N):
    Summable (fun l:ℤ=>lineDecay N (l:ℝ)):=by
  have hp:Summable (fun l:ℤ=>1/|(l:ℝ)+(1/2)|^(N:ℝ)):=by
    apply (Real.summable_one_div_int_add_rpow _ _).2
    exact_mod_cast hN
  apply hp.of_nonneg_of_le (fun l=>lineDecay_nonneg _ _)
  intro l
  unfold lineDecay
  rw [Real.rpow_natCast]
  have hne:0 < |(l:ℝ)+1/2|:=by
    rw [abs_pos]
    intro h
    have hl:(2*l+1:ℤ)=0:=by exact_mod_cast (show (2:ℝ)*(l:ℝ)+1=0 by linarith)
    omega
  apply one_div_le_one_div_of_le (pow_pos hne _)
  apply pow_le_pow_left₀ hne.le
  exact (abs_add_le _ _).trans (by norm_num; linarith)

def tubeRowBound (N:ℕ):ℝ:=(2:ℝ)^N*∑' l:ℤ,lineDecay N (l:ℝ)

theorem tubeRowBound_nonneg (N:ℕ):0 ≤ tubeRowBound N:=
  mul_nonneg (by positivity) (tsum_nonneg fun l=>lineDecay_nonneg _ _)

theorem lineDecay_shift_le (N:ℕ)(u:ℝ)(l:ℤ):
    lineDecay N (u-(l:ℝ)) ≤ (2:ℝ)^N*lineDecay N ((l-⌊u⌋:ℤ):ℝ):=by
  have hb:0 ≤ u-(⌊u⌋:ℝ):=sub_nonneg.mpr (Int.floor_le u)
  have hb':u-(⌊u⌋:ℝ) < 1:=by linarith [Int.lt_floor_add_one u]
  have hh:|(l:ℝ)-(⌊u⌋:ℝ)| ≤ |(l:ℝ)-u|+1:=by
    calc
      _ = |((l:ℝ)-u)+(u-(⌊u⌋:ℝ))|:=by congr 1; ring
      _ ≤ _:= (abs_add_le _ _).trans (by rw [abs_of_nonneg hb]; linarith)
  have hbase:1+|(l:ℝ)-(⌊u⌋:ℝ)| ≤ 2*(1+|u-(l:ℝ)|):=by
    rw [abs_sub_comm (l:ℝ) u] at hh
    linarith [abs_nonneg (u-(l:ℝ))]
  have hpow:=pow_le_pow_left₀ (show 0 ≤ 1+|(l:ℝ)-(⌊u⌋:ℝ)| by positivity) hbase N
  unfold lineDecay
  push_cast
  rw [mul_pow] at hpow
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa using hpow

/-- Exact real uniform bound over any finite subset of integer
intercepts, independent of slope, z or the grid origin. -/
theorem lineDecay_row_bound {N:ℕ}(hN:1 < N)(T:Finset ℤ)(u:ℝ):
    ∑l∈T,lineDecay N (u-(l:ℝ)) ≤ tubeRowBound N:=by
  let f:=fun l:ℤ=>lineDecay N (l:ℝ)
  let e : Function.Embedding ℤ ℤ := ⟨fun l => l-⌊u⌋, by intro a b h; change a-⌊u⌋=b-⌊u⌋ at h; omega⟩
  let U:=T.map e
  calc
    _ ≤ ∑l∈T,(2:ℝ)^N*f (e l):=Finset.sum_le_sum fun l hl=>lineDecay_shift_le N u l
    _ = (2:ℝ)^N*∑l∈U,f l:=by rw [Finset.mul_sum,Finset.sum_map]
    _ ≤ _:=mul_le_mul_of_nonneg_left ((lineDecay_int_summable hN).sum_le_tsum U (fun l hl=>lineDecay_nonneg _ _)) (by positivity)

theorem tubeWeight_grid_eq {W:ℝ}(hW:0 < W)(v:ℝ)(l:ℤ)(N:ℕ)(x:Plane):
    tubeWeight W v ((l:ℝ)*W) N x=lineDecay N ((x 0+v*x 1)/W-(l:ℝ)):=by
  unfold tubeWeight lineDecay
  rw [show (x 0+v*x 1)/W-(l:ℝ)=(x 0+v*x 1-(l:ℝ)*W)/W by field_simp [hW.ne'],abs_div,abs_of_pos hW]

/-- Distinct tube intercepts per frequency and at most B frequencies
imply the real bounded row appearing at every original leaf. -/
theorem tubeWeight_leaf_row {ι:Type*}(T:Finset ι)(ν:ι→ℝ)(l:ι→ℤ)(slope:ℝ→ℝ)
    {W:ℝ}(hW:0 < W){N B:ℕ}(hN:1 < N)(hcard:(T.image ν).card ≤ B)
    (hinj:∀i∈T,∀j∈T,ν i=ν j→l i=l j→i=j)(x:Plane):
    ∑i∈T,tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x ≤ (B:ℝ)*tubeRowBound N:=by
  let F (a:ℝ):Finset ι:=T.filter (fun i=>ν i=a)
  have hF(a:ℝ):∑i∈F a,tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x ≤ tubeRowBound N:=by
    let g:=fun j:ℤ=>lineDecay N ((x 0+slope a*x 1)/W-(j:ℝ))
    have he:∑i∈F a,tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x=∑i∈F a,g (l i):=by
      apply Finset.sum_congr rfl
      intro i hi
      have hν:ν i=a:=(Finset.mem_filter.mp hi).2
      rw [hν,tubeWeight_grid_eq hW]
    rw [he,←Finset.sum_image]
    · exact lineDecay_row_bound hN _ _
    · intro i hi j hj hij
      have hi':=Finset.mem_filter.mp hi
      have hj':=Finset.mem_filter.mp hj
      exact hinj i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) hij
  rw [←Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem ν hi)]
  calc
    _ ≤ ∑a∈T.image ν,tubeRowBound N:=Finset.sum_le_sum fun a ha=>hF a
    _ = ((T.image ν).card:ℝ)*tubeRowBound N:=by simp [nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (tubeRowBound_nonneg _)

theorem weighted_sqrt_cauchy {ι:Type*}(S:Finset ι)(p w:ι→ℝ)
    (hp:∀i∈S,0 ≤ p i)(hw:∀i∈S,0 ≤ w i):
    (∑i∈S,Real.sqrt (p i)*w i)^2 ≤ (∑i∈S,p i*w i)*(∑i∈S,w i):=by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
  · exact fun i hi=>mul_nonneg (hp i hi) (hw i hi)
  · exact hw
  · intro i hi
    rw [mul_pow,Real.sq_sqrt (hp i hi)]
    ring_nf
    exact le_rfl

end
end R532.Decoupling
