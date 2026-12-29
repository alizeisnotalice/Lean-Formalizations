module
public import R532.CubicStoppingHLWeak
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
namespace R532
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 6500000

def cubicHLKernel (s x y:ℝ):ℝ:=1/(s*(1+dist x y/s)^2)
def cubicHLWeight (s:ℝ)(k:ℕ):ℝ:=4/(s*4^k)

theorem cubicHLKernel_dyadic {s:ℝ}(hs:0<s)(x y:ℝ):
    ENNReal.ofReal (cubicHLKernel s x y) ≤
      ∑'k:ℕ,(ball x (s*2^k)).indicator (fun _=>ENNReal.ofReal (cubicHLWeight s k)) y:=by
  have hEx:∃k:ℕ,dist x y<s*2^k:=by
    obtain ⟨k,hk⟩:=exists_nat_gt (dist x y/s)
    have H: (k:ℝ) < (2:ℝ)^k:=by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
    exact ⟨k,(div_lt_iff₀ hs).mp (hk.trans H) |>.trans_eq (by ring)⟩
  let k:=Nat.find hEx
  have hk:dist x y<s*2^k:=Nat.find_spec hEx
  have hY:y ∈ ball x (s*2^k):=by rw [mem_ball,dist_comm];exact hk
  have hK:cubicHLKernel s x y ≤ cubicHLWeight s k:=by
    have hDist:0 ≤ dist x y/s:=by positivity
    have H: (2:ℝ)^k ≤ 2*(1+dist x y/s):=by
      by_cases h:k=0
      · rw [h,pow_zero];linarith
      · have hPrev:¬dist x y<s*2^(k-1):=Nat.find_min hEx (by omega)
        have HH: (2:ℝ)^(k-1) ≤ dist x y/s:=(le_div_iff₀ hs).mpr (by linarith [le_of_not_gt hPrev])
        rw [show k=k-1+1 by omega,pow_succ]
        linarith
    have hSQ:(4:ℝ)^k ≤ 4*(1+dist x y/s)^2:=by
      have h1:=pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^k by positivity) H 2
      have he:(4:ℝ)^k=((2:ℝ)^k)^2:=by rw [←pow_mul,mul_comm k 2,pow_mul];norm_num
      rw [he]
      nlinarith only [h1,show (2*(1+dist x y/s))^2=4*(1+dist x y/s)^2 by ring]
    unfold cubicHLKernel cubicHLWeight
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSQ hs.le]
  refine (ENNReal.ofReal_le_ofReal hK).trans ?_
  have H:=ENNReal.le_tsum (f:=fun k:ℕ=>(ball x (s*2^k)).indicator (fun _=>ENNReal.ofReal (cubicHLWeight s k)) y) k
  rwa [Set.indicator_of_mem hY] at H

theorem cubicHLKernel_majorization (f:ℝ→ℝ≥0∞)(hf:Measurable f){s A:ℝ}(hs:0<s)(hA:0<A)(x:ℝ)
    (hx:x ∉ cubicHLBad f A):
    (∫⁻y,ENNReal.ofReal (cubicHLKernel s x y)*f y) ≤ ENNReal.ofReal (16*A):=by
  let G(k:ℕ)(y:ℝ):ℝ≥0∞:=(ball x (s*2^k)).indicator (fun _=>ENNReal.ofReal (cubicHLWeight s k)) y*f y
  have hMeas:∀k,Measurable (G k):=fun k=>(measurable_const.indicator measurableSet_ball).mul hf
  have hBad:∀r:ℝ,0<r → (∫⁻y in ball x r,f y) ≤ ENNReal.ofReal A*volume (ball x r):=by
    intro r hr
    by_contra! h
    exact hx ⟨r,hr,h⟩
  have hG:∀k,∫⁻y,G k y ≤ ENNReal.ofReal (8*A)*(2⁻¹:ℝ≥0∞)^k:=by
    intro k
    have hWeight:0 ≤ cubicHLWeight s k:=by unfold cubicHLWeight;positivity
    have hR:0<s*2^k:=by positivity
    have hE:G k=(ball x (s*2^k)).indicator (fun y=>ENNReal.ofReal (cubicHLWeight s k)*f y):=by
      funext y;by_cases h:y ∈ ball x (s*2^k) <;> simp [G,h]
    rw [hE,lintegral_indicator measurableSet_ball,lintegral_const_mul _ hf]
    have hB:=hBad _ hR
    calc
      _ ≤ ENNReal.ofReal (cubicHLWeight s k)*(ENNReal.ofReal A*volume (ball x (s*2^k))):=by gcongr
      _ = ENNReal.ofReal (8*A)*(2⁻¹:ℝ≥0∞)^k:=by
        rw [Real.volume_ball,←ENNReal.ofReal_mul hA.le,←ENNReal.ofReal_mul hWeight]
        have HE:ENNReal.ofReal ((2:ℝ)⁻¹)= (2⁻¹:ℝ≥0∞):=by rw [ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ))];norm_num
        rw [←HE,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity:0≤8*A)]
        congr 1
        unfold cubicHLWeight
        rw [inv_pow,show (4:ℝ)^k=(2^k)^2 by rw [←pow_mul,mul_comm k 2,pow_mul];norm_num]
        field_simp [hs.ne'];ring
  calc
    _ ≤ ∫⁻y,∑'k,G k y:=lintegral_mono (fun y=>by unfold G;rw [ENNReal.tsum_mul_right];exact mul_le_mul_left (cubicHLKernel_dyadic hs x y) _)
    _ = ∑'k,∫⁻y,G k y:=lintegral_tsum (fun k=>(hMeas k).aemeasurable)
    _ ≤ ∑'k:ℕ,ENNReal.ofReal (8*A)*(2⁻¹:ℝ≥0∞)^k:=ENNReal.tsum_le_tsum hG
    _=ENNReal.ofReal (16*A):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,←show ENNReal.ofReal (2:ℝ)=2 by norm_num,←ENNReal.ofReal_mul (by positivity:0 ≤ 8*A)]
      congr 1;ring

end
end R532
