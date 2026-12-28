module
public import R529.WalshLevels
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section
namespace R529
open Finset Real
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

lemma tail_count (N K l:ℕ)(hl:l≤N):
    (∑j∈range N,if K+j < l then (1:ℝ) else 0)=(l-K:ℕ):=by
  have h:{j∈range N|K+j < l}=range (l-K):=by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,h,sum_const,nsmul_eq_mul,mul_one,card_range]

lemma level_excess_mean {α:Type*}[Fintype α]{N K:ℕ}(l:α→ℕ)(p:α→ℝ)
    (hl:∀a,l a≤N)(hp:∀a,0≤p a)
    (hTail:∀j:ℕ,(∑a:α,if K+j < l a then p a else 0)≤4*(1/2:ℝ)^j):
    ∑a:α,p a*((l a-K:ℕ):ℝ)≤8:=by
  have he:∀a j,p a*(if K+j < l a then (1:ℝ) else 0)=if K+j < l a then p a else 0:=by
    intro a j;split_ifs <;> ring
  calc
    _=∑a:α,∑j∈range N,if K+j < l a then p a else 0:=by
      apply sum_congr rfl
      intro a ha
      rw [←tail_count N K (l a) (hl a),mul_sum]
      simp_rw [he]
    _≤∑j∈range N,4*(1/2:ℝ)^j:=by rw [Finset.sum_comm];exact sum_le_sum (fun j _=>hTail j)
    _≤8:=by rw [←mul_sum];linarith [geometric_half_sum_le N]

lemma axis_expected_log {α:Type*}[Fintype α]{N K:ℕ}(a:α→AxisBits N)(p:α→ℝ)
    (hp:∀i,0≤p i)(hP:∑i,p i=1)
    (hTail:∀j:ℕ,(∑i:α,if K+j < bitLevel (a i) then p i else 0)≤4*(1/2:ℝ)^j):
    (∑i:α,p i*(-log (axisPrior K (a i))))≤((K:ℝ)+17)*log 2:=by
  have h:=level_excess_mean (fun i=>bitLevel (a i)) p (fun i=>bitLevel_max _) hp hTail
  calc
    _=(((K:ℝ)+1)*(∑i,p i)+2*∑i,p i*((bitLevel (a i)-K:ℕ):ℝ))*log 2:=by
      simp_rw [axisPrior_log]
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    _≤_:=by
      rw [hP,mul_one]
      apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num:1<(2:ℝ))).le
      linarith

/-- Actual finite product entropy consequence of dyadic marginal tails.
It uses a summable, strictly positive prior, so no quotient by a zero
probability is ever needed. -/
theorem tensor_entropy_rank {n N:ℕ}(p:(Fin n→AxisBits N)→ℝ)
    (hp:∀a,0≤p a)(hP:∑a,p a=1)(K:Fin n→ℕ)
    (hTail:∀i:Fin n,∀j:ℕ,(∑a:Fin n→AxisBits N,if K i+j < bitLevel (a i) then p a else 0)≤4*(1/2:ℝ)^j)
    {B:ℝ}(hB:0<B)(hmax:∀a,p a≤B⁻¹):
    B≤∏i:Fin n,(2:ℝ)^(K i+17):=by
  have h:=finite_tensor_entropy p (fun i=>axisPrior (K i)) hp hP
    (fun i a=>axisPrior_pos (K i) a) (fun i=>axisPrior_total (K i)) hB hmax
  have H:log B≤∑i:Fin n,((K i:ℝ)+17)*log 2:=
    h.trans (sum_le_sum fun i _=>axis_expected_log (fun a:Fin n→AxisBits N=>a i) p hp hP (hTail i))
  have hpos:0<∏i:Fin n,(2:ℝ)^(K i+17):=prod_pos (fun _ _=>by positivity)
  apply (log_le_log_iff hB hpos).mp
  rw [log_prod (fun i _=>by positivity)]
  simp_rw [log_pow,Nat.cast_add,Nat.cast_ofNat]
  exact H

end
end R529
