module
public import R532.ActualCFJLZSelectedDyadic

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem commonDyadicDepth_bound (K:ℝ)(hK:Real.exp 1 ≤ K):
    ∃N:ℕ,0<N ∧ (N:ℝ) ≤ (1+(Real.log 12+100)/Real.log 2)*Real.log K ∧
      ∀A:ℝ,1 ≤ A → ∀n:ℕ,K^(-100:ℝ) ≤ 12/(A*(2:ℝ)^n) → n<N:=by
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hK1:1 ≤ K:=(Real.one_le_exp (by norm_num)).trans hK
  have hLog:1 ≤ Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  let X:=12*K^(100:ℕ)
  have hX:2 ≤ X:=by unfold X; nlinarith [show 1≤K^(100:ℕ) from one_le_pow₀ hK1]
  obtain ⟨N,hN,hNX,hNlog⟩:=exists_dyadic_depth_log X hX
  refine ⟨N,hN,?_,?_⟩
  · unfold X at hNlog
    rw [Real.log_mul (by norm_num) (pow_pos hK0 100).ne',Real.log_pow] at hNlog
    have hp:0<Real.log 2:=Real.log_pos (by norm_num)
    have hc:0 ≤ 1+Real.log 12/Real.log 2:=by positivity [Real.log_nonneg (by norm_num:1≤(12:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hLog hc
    apply hNlog.trans
    rw [add_div]
    calc
      _=1+Real.log 12/Real.log 2+100/Real.log 2*Real.log K:=by ring
      _ ≤ (1+Real.log 12/Real.log 2)*Real.log K+100/Real.log 2*Real.log K:=by linarith only [H]
      _=_:=by ring
  · intro A hA n hn
    have hA0:0<A:=by linarith
    have H:K^(-100:ℝ) ≤ 12/(2:ℝ)^n:=hn.trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ (2:ℝ)^n by positivity)]))
    rw [Real.rpow_neg hK0.le,show K^(100:ℝ)=K^(100:ℕ) by norm_num] at H
    have H':(2:ℝ)^n ≤ X:=by
      unfold X
      rw [inv_eq_one_div,div_le_div_iff₀ (by positivity:0<K^(100:ℕ)) (by positivity:0<(2:ℝ)^n)] at H
      simpa using H
    by_contra! HH
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) HH).trans H')) hNX

/-- The point-dependent selected intervals with a fixed common length
are an actual measurable finite pair roster, not an abstract mass
identity hypothesis. -/
def selectedPairSets (B:Set Plane)(G:Plane → Finset FrequencyNode)(code:FrequencyNode → Plane → ℕ)
    (n:ℕ)(p:FrequencyNode×ℕ):Set Plane:=
  B∩{z|p.1∈G z∧code p.1 z=Nat.pair n p.2}

theorem selectedPairSets_measurable (B:Set Plane)(hB:MeasurableSet B)
    (G:Plane → Finset FrequencyNode)(hG:∀I,MeasurableSet {z|I∈G z})
    (code:FrequencyNode → Plane → ℕ)(hc:∀I,Measurable (code I))(n:ℕ)(p:FrequencyNode×ℕ):
    MeasurableSet (selectedPairSets B G code n p):=
  hB.inter ((hG _).inter (measurableSet_eq_fun (hc _) measurable_const))

def selectedPairRoster (F:Finset FrequencyNode)(n:ℕ):Finset (FrequencyNode×ℕ):=
  F×ˢFinset.range (2^n)

theorem selectedPair_fixedNode_disjoint (B:Set Plane)(G:Plane → Finset FrequencyNode)(code:FrequencyNode → Plane → ℕ)
    (I:FrequencyNode):
    Pairwise (fun p q:ℕ×ℕ=>Disjoint (selectedPairSets B G code p.1 (I,p.2))
      (selectedPairSets B G code q.1 (I,q.2))):=by
  intro p q hne
  exact Set.disjoint_left.mpr (fun z hz hz' =>hne (by have H:=congrArg Nat.unpair (hz.2.2.symm.trans hz'.2.2); simpa using H))

theorem selectedPair_sum_indicator (F:Finset FrequencyNode)(B:Set Plane)(G:Plane → Finset FrequencyNode)
    (code:FrequencyNode → Plane → ℕ)(hG:∀z∈B,G z⊆F)(N:ℕ)
    (hCode:∀z∈B,∀I∈G z,(Nat.unpair (code I z)).1<N∧
      (Nat.unpair (code I z)).2<2^(Nat.unpair (code I z)).1):
    ∀z,(∑n∈Finset.range N,∑p∈selectedPairRoster F n,if z∈selectedPairSets B G code n p then (1:ℝ) else 0)
      =if z∈B then ((G z).card:ℝ) else 0:=by
  intro z
  by_cases hz:z∈B
  · rw [if_pos hz]
    simp only [selectedPairRoster,Finset.sum_product]
    rw [Finset.sum_comm]
    have H (I:FrequencyNode)(hI:I∈F):
        (∑n∈Finset.range N,∑k∈Finset.range (2^n),
            if z∈selectedPairSets B G code n (I,k) then (1:ℝ) else 0)=if I∈G z then 1 else 0:=by
      by_cases h:I∈G z
      · let n₀:=(Nat.unpair (code I z)).1
        let k₀:=(Nat.unpair (code I z)).2
        have hNk:=hCode z hz I h
        have hn₀:n₀∈Finset.range N:=Finset.mem_range.mpr hNk.1
        have hk₀:k₀∈Finset.range (2^n₀):=Finset.mem_range.mpr hNk.2
        have hEq (n k:ℕ): z∈selectedPairSets B G code n (I,k) ↔ n=n₀∧k=k₀:=by
          simp only [selectedPairSets,Set.mem_inter_iff,Set.mem_setOf_eq,hz,h,true_and]
          constructor
          · intro hh
            have H:=congrArg Nat.unpair hh
            simp only [Nat.unpair_pair] at H
            exact ⟨(congrArg Prod.fst H).symm,(congrArg Prod.snd H).symm⟩
          · rintro ⟨rfl,rfl⟩
            exact (Nat.pair_unpair _).symm
        simp only [hEq,if_pos h]
        have hSum:∀n, (∑k∈Finset.range (2^n),if n=n₀∧k=k₀ then (1:ℝ) else 0)=if n=n₀ then 1 else 0:=by
          intro n
          by_cases hn:n=n₀
          · subst n
            simp [hk₀,eq_comm]
          · simp [hn]
        simp_rw [hSum]
        simp [hn₀,eq_comm]
      · simp [selectedPairSets,h]
    calc
      _=∑I∈F,if I∈G z then (1:ℝ) else 0:=Finset.sum_congr rfl H
      _=_:=by
        rw [←Finset.sum_filter]
        have he:F.filter (fun I=>I∈G z)=G z:=by
          ext I
          exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨hG z hz h,h⟩⟩
        rw [he]
        simp
  · simp [selectedPairSets,hz]

end R532.CFJLZSelection
