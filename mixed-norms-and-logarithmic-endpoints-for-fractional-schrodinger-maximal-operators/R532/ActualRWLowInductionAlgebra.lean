module
public import R532.ActualRWCoarseCard

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwLowLevels (S:ℕ):ℕ:=Nat.log 2 (7*S)+1

def rwLowThreshold (S:ℕ)(B a:ℝ)(j:ℕ):ℕ:=⌊(S:ℝ)*a/(16*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j)⌋₊

theorem rwLowLevels_bounds {S:ℕ}(hS:0<S):
    0<rwLowLevels S ∧ (∀j<rwLowLevels S,(2:ℝ)^j≤7*(S:ℝ)) ∧
      (∑j∈Finset.range (rwLowLevels S),(2:ℝ)^j)≤14*(S:ℝ):=by
  have hL:0<rwLowLevels S:=by unfold rwLowLevels;omega
  have hU:2^(Nat.log 2 (7*S))≤7*S:=Nat.pow_log_le_self 2 (by omega)
  have hUr:(2:ℝ)^(Nat.log 2 (7*S))≤7*(S:ℝ):=by exact_mod_cast hU
  refine ⟨hL,fun j hj=>?_,?_⟩
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (by unfold rwLowLevels at hj;omega)).trans hUr
  · have hE:(∑j∈Finset.range (rwLowLevels S),(2:ℝ)^j)=(2:ℝ)^(rwLowLevels S)-1:=by
      induction rwLowLevels S with
      |zero=>simp
      |succ n ih=>rw [Finset.sum_range_succ,ih,pow_succ];ring
    rw [hE,rwLowLevels,pow_succ]
    linarith only [hUr]

theorem rwLowThreshold_bounds {S:ℕ}(hS:0<S){B a:ℝ}(hB:0≤B)
    (ha:448*(B+1)*(rwLowLevels S:ℝ)≤a)
    {j:ℕ}(hj:j<rwLowLevels S):
    2≤rwLowThreshold S B a j ∧
    (S:ℝ)*a/(32*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j)≤(rwLowThreshold S B a j:ℝ) ∧
    (rwLowThreshold S B a j:ℝ)≤(S:ℝ)*a/(16*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j):=by
  let X:ℝ:=(S:ℝ)*a/(16*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j)
  have hL:0<(rwLowLevels S:ℝ):=by exact_mod_cast (rwLowLevels_bounds hS).1
  have hD:0<16*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j:=by positivity
  have hP:0<16*(B+1)*(rwLowLevels S:ℝ):=by positivity
  have hA:4≤X:=by
    apply (le_div_iff₀ hD).2
    have hK: (2:ℝ)^j≤7*(S:ℝ):=(rwLowLevels_bounds hS).2.1 j hj
    have H:=mul_le_mul_of_nonneg_left hK hP.le
    have H':=(mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg S))
    nlinarith only [H,H']
  have hLo:=Nat.floor_le (zero_le_four.trans hA)
  have hHi:=Nat.lt_floor_add_one X
  have hX:rwLowThreshold S B a j=⌊X⌋₊:=rfl
  rw [hX]
  refine ⟨?_,?_,hLo⟩
  · have H:(2:ℝ)≤(⌊X⌋₊:ℝ):=by linarith only [hA,hHi]
    exact_mod_cast H
  · have he:(S:ℝ)*a/(32*(B+1)*(rwLowLevels S:ℝ)*(2:ℝ)^j)=X/2:=by
      dsimp[X];field_simp [(show B+1≠0 by linarith),hL.ne'] <;> ring
    rw [he]
    linarith only [hA,hHi]

/-- Genuine low-frequency induction algebra: use the actual inverse-cubic
tail at every higher richness threshold, instead of an unjustified
large subset above the mean. No loss depending on the fine scale. -/
theorem rwTubeletLow_induction_sum {S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ))(N:ℕ→(ℤ×ℤ)→ℕ)
    {B a C:ℝ}(hB:0≤B)(hC:0≤C)(ha:448*(B+1)*(rwLowLevels S:ℝ)≤a)
    (hTail:∀j<rwLowLevels S,∀r:ℕ,rwLowThreshold S B a j≤r→
      (((T.image (rwParent S)).filter (fun t=>r≤N j t)).card:ℝ)≤
        (C/((2:ℝ)^j)^2)/(r:ℝ)^3):
    (∑j∈Finset.range (rwLowLevels S),(2:ℝ)^j*∑t∈T,(N j (rwParent S t):ℝ))≤
      (S:ℝ)*a*T.card/(16*(B+1))+
      57344*(B+1)^2*(rwLowLevels S:ℝ)^2*(S:ℝ)*C/a^2:=by
  let L:=rwLowLevels S
  let M:ℝ:=(S:ℝ)*a*T.card/(16*(B+1)*(L:ℝ))
  let K:ℝ:=4096*(B+1)^2*(L:ℝ)^2*C/a^2
  have hL:0<(L:ℝ):=by exact_mod_cast (rwLowLevels_bounds hS).1
  have hB':0<B+1:=by linarith
  have hA:0<a:=(by positivity : 0<448*(B+1)*(L:ℝ)).trans_le ha
  have hK:0≤K:=by dsimp[K];positivity
  have hS':0<(S:ℝ):=by exact_mod_cast hS
  have hJ(j:ℕ)(hj:j∈Finset.range L):
      (2:ℝ)^j*∑t∈T,(N j (rwParent S t):ℝ)≤ M+K*(2:ℝ)^j:=by
    let k:=rwLowThreshold S B a j
    let p:ℝ:=(2:ℝ)^j
    let X:ℝ:=(S:ℝ)*a/(32*(B+1)*(L:ℝ)*p)
    have hp:0<p:=by dsimp[p];positivity
    have hX:0<X:=by dsimp[X];positivity
    obtain ⟨hk,hkL,hkU⟩:=rwLowThreshold_bounds hS hB ha (Finset.mem_range.mp hj)
    have hk':0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have H:=rwTubelet_coarse_tail_sum hS T (N j) (show 0<k by omega) (show 0≤C/p^2 by positivity)
      (hTail j (Finset.mem_range.mp hj))
    have hK₁:p*((k:ℝ)*T.card)≤M:=by
      calc
        _≤p*(((S:ℝ)*a/(16*(B+1)*(L:ℝ)*p))*T.card):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkU (Nat.cast_nonneg _)) hp.le
        _=_:=by dsimp[M];field_simp [hp.ne',hB'.ne',hL.ne'] <;> ring
    have hK₂:p*(4*((S:ℝ)^2*(C/p^2))/(k:ℝ)^2)≤K*p:=by
      have hd:0<(k:ℝ)^2:=sq_pos_of_pos hk'
      have hd':0<X^2:=sq_pos_of_pos hX
      calc
        _≤p*(4*((S:ℝ)^2*(C/p^2))/X^2):=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hd' (pow_le_pow_left₀ hX.le hkL 2)) hp.le
        _=_:=by dsimp[X,K];field_simp [hp.ne',hA.ne',hS'.ne',hB'.ne',hL.ne'];ring
    change p*(∑t∈T,(N j (rwParent S t):ℝ))≤_
    exact (mul_le_mul_of_nonneg_left H hp.le).trans (by rw [mul_add];exact add_le_add hK₁ hK₂)
  calc
    _≤∑j∈Finset.range L,(M+K*(2:ℝ)^j):=Finset.sum_le_sum hJ
    _=(L:ℝ)*M+K*(∑j∈Finset.range L,(2:ℝ)^j):=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp [nsmul_eq_mul]
    _≤(L:ℝ)*M+K*(14*(S:ℝ)):=add_le_add le_rfl (mul_le_mul_of_nonneg_left (rwLowLevels_bounds hS).2.2 hK)
    _=_:=by dsimp[M,K];field_simp [hB'.ne',hL.ne',hA.ne'];ring

end
end R532
