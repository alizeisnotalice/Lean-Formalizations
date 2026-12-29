module
public import R532.ActualRWSemiWellScaleChoice

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwFour_closed_six {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}(h:rwFourIncidence δ p t):
    rwClosedSixIncidence δ δ p t:=h.trans (Metric.cthickening_mono (by linarith) _)

theorem rwFourRich_sub_six {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p)(V:ℕ)(b:ℝ)(t:ℤ×ℤ):
    rwFourRichParents P v δ V b t⊆rwRichCoarseCells P v δ V b t:=by
  intro q hq
  obtain ⟨hqP,hqM⟩:=Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hqP,hqM.trans ?_⟩
  unfold rwFourCoarseMass rwTubeCoarseMass rwWeightedParentMass
  let F:=P.filter (fun p=>rwParent V p=q ∧ rwFourIncidence δ p t)
  let G:=P.filter (fun p=>rwParent V p=q)
  have hF:F⊆G:=fun p hp=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  change (∑p∈F,v p)≤∑p∈G,rwTubePointWeight v δ t p
  calc
    _=∑p∈F,rwTubePointWeight v δ t p:=Finset.sum_congr rfl (fun p hp=>by
      rw [rwTubePointWeight,if_pos (rwFour_closed_six hδ (Finset.mem_filter.mp hp).2.2)])
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hF (fun p hp _=>by
      unfold rwTubePointWeight
      split_ifs
      · exact hv p (Finset.mem_filter.mp hp).1
      · exact le_rfl)

theorem RWSemiWellPoints.weak_rich_bound {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hA:1≤A)(T:Finset (ℤ×ℤ))
    (hT:∀t∈T,D.goodTube t){a b:ℝ}(ha:2≤a)(hb:0<b)
    (hR:∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card):
    (T.card:ℝ)≤8000000*A*(2:ℝ)^(2*H)*(M+1)*(rwWeightTotal D.P D.v/(a*b))^2:=by
  have hW:=D.total_pos
  have hA':0<A:=zero_lt_one.trans_le hA
  have ha':0<a:=by linarith
  by_cases hT':T.Nonempty
  · obtain ⟨t,ht⟩:=hT'
    have hRt:(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).Nonempty:=by
      apply Finset.card_pos.mp
      exact_mod_cast (ha'.trans_le (hR t ht))
    let K:=A*(2:ℝ)^(2*H)
    have hK:0≤K:=by dsimp[K];positivity
    have hDen:∀k ≤ M,∀q,rwWeightedParentMass D.P D.v (2^(N-M)*2^k) q≤
        K*((2:ℝ)^k*rwScale 2 M)*rwWeightTotal D.P D.v:=by
      intro k hk q
      have hD:=D.rich_weak_density hA hb (hT t ht) hRt (show M-k≤M by omega) q
      unfold rwSemiMass at hD
      have hP:(2:ℕ)^(N-(M-k))=2^(N-M)*2^k:=by rw [←pow_add];congr 1;have h:=D.fine;omega
      have hSc:(2:ℝ)^k*rwScale 2 M=rwScale 2 (M-k):=by
        have H:=rwScale_two_coarse_factor (show M-k≤M by omega)
        rw [show M-(M-k)=k by omega] at H
        exact_mod_cast H
      rw [hP] at hD
      rw [hSc]
      exact hD
    let cnt(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells D.P D.v (rwScale 2 N) (2^(N-M)) b t).card
    have hRich:∀s∈T,a≤(cnt s:ℝ):=fun s hs=>(hR s hs).trans (by
      exact_mod_cast Finset.card_le_card (rwFourRich_sub_six (rwScale_pos (by norm_num) N) D.P D.v D.nonnegative _ b s))
    have hE:=rw_actual_lemma52 D.fine D.P T D.v D.nonnegative hK hb D.box (fun s hs=>(hT s hs).1) D.separated hDen
    change ((∑s∈T.filter (fun s=>2≤cnt s),(cnt s)^2:ℕ):ℝ)≤_ at hE
    have he:T.filter (fun s=>2≤cnt s)=T:=Finset.filter_true_of_mem (fun s hs=>by exact_mod_cast (ha.trans (hRich s hs)))
    rw [he,Nat.cast_sum] at hE
    simp only [Nat.cast_pow] at hE
    have hLow:(T.card:ℝ)*a^2≤∑s∈T,(cnt s:ℝ)^2:=by
      calc
        _=∑s∈T,a^2:=by simp [nsmul_eq_mul]
        _≤_:=Finset.sum_le_sum (fun s hs=>pow_le_pow_left₀ ha'.le (hRich s hs) 2)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha')
    exact (hLow.trans hE).trans_eq (by dsimp[K];field_simp [hb.ne',ha'.ne'] <;> ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT',Finset.card_empty,Nat.cast_zero]
    positivity

theorem RWSemiWellPoints.rich_product_bound {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hA:1≤A){t:ℤ×ℤ}(ht:D.goodTube t)
    {a b:ℝ}(ha:0<a)(hb:0<b)
    (hR:a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card):
    a*b≤A*(2:ℝ)^H*rwScale 2 M*rwWeightTotal D.P D.v:=by
  have hR':(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).Nonempty:=by
    apply Finset.card_pos.mp
    exact_mod_cast (ha.trans_le hR)
  obtain ⟨q,hq⟩:=hR'
  obtain ⟨hqQ,hqM⟩:=Finset.mem_filter.mp hq
  let n:=((rwSemiParents N M D.P).card:ℝ)
  have hn:0<n:=by dsimp[n];exact_mod_cast Finset.card_pos.mpr (D.parents_nonempty M)
  have hUpper:=D.uniformUpper E.L le_rfl
  rw [E.d_last] at hUpper
  have hMass:rwFourCoarseMass D.P D.v (rwScale 2 N) (2^(N-M)) t q≤rwSemiMass N M D.P D.v q:=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩)
      (fun p hp _=>D.nonnegative p (Finset.mem_filter.mp hp).1)
  -- Actual four-incidence mass is a sub-sum of the complete parent.
  have hb':b≤A*rwWeightTotal D.P D.v/n:=hqM.trans (hMass.trans (hUpper q hqQ))
  have ha':a≤(2:ℝ)^H*rwScale 2 M*n:=hR.trans (D.rich_count_upper hb ht)
  have hN:0≤A*rwWeightTotal D.P D.v/n:=by have H:=D.total_pos;positivity
  calc
    _≤((2:ℝ)^H*rwScale 2 M*n)*(A*rwWeightTotal D.P D.v/n):=mul_le_mul ha' hb' hb.le (ha.le.trans ha')
    _=_:=by field_simp [hn.ne'] <;> ring

end
end R532
