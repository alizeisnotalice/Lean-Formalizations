module
public import R532.ActualCFJLZTubeRows

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual weighted Cauchy step, for the true frequency/intercept-indexed
packets and the localized time envelopes. -/
theorem leaf_synthesis_bound {ι:Type*}(T:Finset ι)(F:ι→Packet)(p ν:ι→ℝ)(l:ι→ℤ)(slope:ℝ→ℝ)
    {W H K C:ℝ}{N B:ℕ}(hW:0 < W)(hH:0 < H)(hC:0 ≤ C)(hN:1 < N)
    (hp:∀i∈T,0 ≤ p i)(hcard:(T.image ν).card ≤ B)
    (hinj:∀i∈T,∀j∈T,ν i=ν j→l i=l j→i=j)
    (hF:∀i∈T,∀x,‖F i x‖ ≤ C*Real.sqrt (W*p i)/H*leafTimeDecay K x*
      tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x)(x:Plane):
    ‖(∑i∈T,F i) x‖^2 ≤
      (C^2*(B:ℝ)*tubeRowBound N)*(W/H^2)*(leafTimeDecay K x)^2*
        (∑i∈T,p i*tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x):=by
  let w:=fun i=>tubeWeight W (slope (ν i)) ((l i:ℝ)*W) N x
  let D:=C*Real.sqrt W/H*leafTimeDecay K x
  have hD:0 ≤ D:=by
    unfold D; exact mul_nonneg (div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hH.le) (leafTimeDecay_nonneg _ _)
  have hw:∀i∈T,0 ≤ w i:=fun i hi=>(tubeWeight_pos hW _ _ _ _).le
  have hbound:‖(∑i∈T,F i) x‖ ≤ D*∑i∈T,Real.sqrt (p i)*w i:=by
    rw [SchwartzMap.sum_apply]
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh:=hF i hi x
    rw [Real.sqrt_mul hW.le] at hh
    convert hh using 1 <;> unfold D w <;> ring
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow] at hs
  have hcc:=weighted_sqrt_cauchy T p w hp hw
  have hrow:=tubeWeight_leaf_row T ν l slope hW hN hcard hinj x
  have hsum:0 ≤ ∑i∈T,p i*w i:=Finset.sum_nonneg fun i hi=>mul_nonneg (hp i hi) (hw i hi)
  calc
    _ ≤ D^2*((∑i∈T,p i*w i)*(∑i∈T,w i)):=hs.trans (mul_le_mul_of_nonneg_left hcc (sq_nonneg D))
    _ ≤ D^2*((∑i∈T,p i*w i)*((B:ℝ)*tubeRowBound N)):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrow hsum) (sq_nonneg D)
    _ = _:=by
      unfold D
      rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hW.le]
      ring

end
end R532.Decoupling
