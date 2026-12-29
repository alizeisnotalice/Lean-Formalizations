module
public import R532.OS29.Basic

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def shellScale (n j:ℕ):ℝ:=delta n*(2:ℝ)^j

theorem shellScale_pos (n j:ℕ):0<shellScale n j:=mul_pos (delta_pos n) (by positivity)
theorem shellScale_ge_delta (n j:ℕ):delta n≤shellScale n j:=
    le_mul_of_one_le_right (delta_pos n).le (one_le_pow₀ (by norm_num))
theorem shellScale_top (n:ℕ):shellScale n n=1:=delta_mul_pow n
theorem shellScale_le_one (n:ℕ){j:ℕ}(hj:j≤n):shellScale n j≤1:=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (delta_pos n).le).trans_eq (shellScale_top n)

theorem shellScale_succ (n j:ℕ):shellScale n (j+1)=2*shellScale n j:=by
  unfold shellScale; rw [pow_succ]; ring

/-- Every distance in the unit box is assigned to a true first dyadic
shell; no missing diagonal. -/
theorem regularized_energy_shell (n:ℕ){s x:ℝ}(hs:0≤s)(hx:x≤1):
    positiveWeight (delta n) s x≤
      ∑j∈Finset.range (n+1),if x≤shellScale n j then (shellScale n j/2)^(-s) else 0:=by
  have hex:∃j:ℕ,x≤shellScale n j:=⟨n,(shellScale_top n).symm ▸ hx⟩
  let j:=Nat.find hex
  have hj:j≤n:=Nat.find_min' hex (by rw [shellScale_top]; exact hx)
  have hjm:x≤shellScale n j:=Nat.find_spec hex
  have hscale:shellScale n j/2≤max (delta n) x:=by
    cases hjeq:j with
    |zero=>unfold shellScale; simp only [pow_zero,mul_one]; exact (by linarith [delta_pos n] : delta n/2≤delta n).trans (le_max_left _ _)
    |succ k=>
      rw [shellScale_succ,show 2*shellScale n k/2=shellScale n k by ring]
      have hk:k<Nat.find hex:=by change k<j; rw [hjeq]; omega
      exact (le_of_lt (lt_of_not_ge (Nat.find_min hex hk))).trans (le_max_right _ _)
  have hh:positiveWeight (delta n) s x≤(shellScale n j/2)^(-s):=
    Real.rpow_le_rpow_of_nonpos (div_pos (shellScale_pos n j) (by norm_num)) hscale (by linarith)
  apply hh.trans
  have hselect : (if x≤shellScale n j then (shellScale n j/2)^(-s) else 0) = (shellScale n j/2)^(-s):=if_pos hjm
  rw [←hselect]
  exact Finset.single_le_sum (f:=fun k:ℕ=>if x≤shellScale n k then (shellScale n k/2)^(-s) else 0)
    (fun k hk=>by split_ifs; exact Real.rpow_nonneg (by positivity [shellScale_pos n k]) _; exact le_rfl)
    (Finset.mem_range.mpr (by omega))

/-- The actual critical s-energy row bound from t-growth, including
s=t and the correct logarithmic number of shells. -/
theorem actual_dyadic_energy_row {α:Type*}(P:Finset α)(d:α→ℝ)(n:ℕ){s t A:ℝ}
    (hs:0≤s)(hst:s≤t)(hA:0≤A)(hd:∀q∈P,d q≤1)
    (hg:∀r:ℝ,delta n≤r→((P.filter fun q=>d q≤r).card:ℝ)≤A*r^t*P.card):
    ∑q∈P,positiveWeight (delta n) s (d q)≤(n+1:ℝ)*A*(2:ℝ)^s*P.card:=by
  calc
    _ ≤ ∑q∈P,∑j∈Finset.range (n+1),if d q≤shellScale n j then (shellScale n j/2)^(-s) else 0:=
      Finset.sum_le_sum fun q hq=>regularized_energy_shell n hs (hd q hq)
    _ = ∑j∈Finset.range (n+1),((P.filter fun q=>d q≤shellScale n j).card:ℝ)*(shellScale n j/2)^(-s):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑j∈Finset.range (n+1),A*(2:ℝ)^s*P.card:=by
      apply Finset.sum_le_sum
      intro j hj
      let R:=shellScale n j
      have hR:0<R:=shellScale_pos n j
      have hR1:R≤1:=shellScale_le_one n (by have:=Finset.mem_range.mp hj; omega)
      have hh:=hg R (shellScale_ge_delta n j)
      calc
        _ ≤ (A*R^t*P.card)*(R/2)^(-s):=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (by positivity) _)
        _ = A*(2:ℝ)^s*P.card*R^(t-s):=by
          rw [Real.div_rpow hR.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,
            show -s= -(s) by rfl]
          rw [show A*R^t*(P.card:ℝ)*(R^(-s)*2^s)=A*2^s*P.card*(R^t*R^(-s)) by ring,←Real.rpow_add hR]
          ring_nf
        _ ≤ _:=mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hR.le hR1 (by linarith))
    _ = _:=by simp [nsmul_eq_mul]; ring

/-- Energy pruning: at least half the points have controlled potential;
the retained set has genuine local growth at every radius. -/
theorem energy_prune {α:Type*}(P:Finset α)(hP:P.Nonempty)(dist:α→α→ℝ){d s E:ℝ}
    (hd:0<d)(hs:0≤s)(hE:0≤E)
    (hEnergy:∑p∈P,∑q∈P,positiveWeight d s (dist p q)≤E*P.card):
    ∃Q⊆P,(P.card:ℝ)/2≤Q.card ∧
      ∀p∈Q,∀r:ℝ,d≤r→((Q.filter fun q=>dist p q≤r).card:ℝ)≤(2*E)*r^s:=by
  let U:=fun p=>∑q∈P,positiveWeight d s (dist p q)
  let Q:=P.filter (fun p=>U p≤2*E)
  refine ⟨Q,Finset.filter_subset _ _,?_,?_⟩
  · let B:=P.filter (fun p=>¬U p≤2*E)
    have hU:∀p,0≤U p:=fun p=>Finset.sum_nonneg (fun q hq=>positiveWeight_nonneg hd s _)
    have hsum:∑p∈B,U p≤E*P.card:=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _=>hU p)).trans hEnergy
    have hB:(B.card:ℝ)≤P.card/2:=by
      by_cases hb:B.Nonempty
      · have hh:∑p∈B,2*E<∑p∈B,U p:=Finset.sum_lt_sum_of_nonempty hb (fun p hp=>lt_of_not_ge (Finset.mem_filter.mp hp).2)
        simp only [Finset.sum_const,nsmul_eq_mul] at hh
        nlinarith [hh.trans_le hsum]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hb]; positivity
    have he:Q.card+B.card=P.card:=Finset.card_filter_add_card_filter_not (s:=P) (fun p=>U p≤2*E)
    have he':(Q.card:ℝ)+B.card=P.card:=by exact_mod_cast he
    linarith
  · intro p hp r hr
    have hpU:U p≤2*E:=(Finset.mem_filter.mp hp).2
    have hrp:0<r:=hd.trans_le hr
    have hterm:∀q∈Q.filter (fun q=>dist p q≤r),r^(-s)≤positiveWeight d s (dist p q):=by
      intro q hq
      unfold positiveWeight
      exact Real.rpow_le_rpow_of_nonpos (hd.trans_le (le_max_left _ _)) (max_le hr (Finset.mem_filter.mp hq).2) (by linarith)
    have hh:(∑q∈Q.filter (fun q=>dist p q≤r),r^(-s))≤U p:=
      (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun q hq _=>positiveWeight_nonneg hd s _))
    have ht:=hh.trans hpU
    simp only [Finset.sum_const,nsmul_eq_mul,Real.rpow_neg hrp.le] at ht
    rw [←div_eq_mul_inv] at ht
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hrp _)).1 ht

end
end R532.OS29
