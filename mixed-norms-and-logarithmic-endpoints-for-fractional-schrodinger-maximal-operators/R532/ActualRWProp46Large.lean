module
public import R532.ActualRWProp46Central

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The actual large separated-scale alternative. Local low-dimensional
physical energy deletes bad assigned incidences at a fixed threshold;
the total count of remaining parent squares is at most Delta^{-2}. -/
theorem rw_actual_prop46_large (N M:ℕ)(hMN:M≤ N){s C K:ℝ}
    (hs0:0≤ s)(hs1:s≤1)(hK:1≤ K)
    (D:RWNiceData (rwScale 2 N) s 0 C)
    (hLocal:rwLocalKatzTaoCount D.P (rwScale 2 N) (rwScale 2 M) s K)
    (hTG:∀p∈D.P,rwBallDensity (rwTubeRow D.R p) (rwScale 2 N) s K):
    (D.P.card:ℝ)*D.M/(2400*K^2*(N+1)*2^(2*M))≤(D.R.image Prod.snd).card:= by
  let V:=2^(N-M)
  let δ:= rwScale 2 N
  let Δ:= rwScale 2 M
  let H:=1200*K^2*(N+1)
  have hV:0< V:= by dsimp[V];positivity
  have hScale:(V:ℝ)*δ=Δ:= rwScale_two_coarse_factor hMN
  have hH:0< H:= by dsimp[H];positivity
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hLocal':rwLocalKatzTaoCount D.P δ ((V:ℝ)*δ) s K:= by rwa [hScale]
  have hBad:= rwLocalAssigned_bad_bound N hV hs0 hs1 hK (show 0≤(D.M:ℝ) by positivity)
    hH D.P D.R D.points_unit D.incidence D.slope hLocal' hTG (fun p hp=> by rw [rwTubeRow_card,D.degree p hp])
  have hBad':((D.R.filter (fun x=> H<(rwTubeDegree (rwLocalAssigned D.R V (rwParent V x.1)) x.2:ℝ))).card:ℝ)≤ D.R.card/2:= by
    refine hBad.trans_eq ?_
    rw [rwNice_R_card D,Nat.cast_mul]
    dsimp[H]
    field_simp [show K≠0 by linarith] <;> ring
  obtain ⟨R,hR,hCount,hCap⟩:= rwLocalAssigned_prune V D.R D.R (fun _ h=> h) H hH.le
  have hHalf:(D.R.card:ℝ)≤2*R.card:= by linarith only [hCount,hBad']
  let Q:= rwSemiParents N M D.P
  have hQ:(Q.card:ℝ)≤(2:ℝ)^(2*M):= rwSemiParents_unit_bound hMN D.P D.points_unit
  let T:= R.image Prod.snd
  have hTube(t:ℤ×ℤ)(ht:t∈T):((R.filter (fun x=> x.2= t)).card:ℝ)≤ H*Q.card:= by
    let X:= R.filter (fun x=> x.2= t)
    have hMap:(↑X:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo (fun x=> rwParent V x.1) Q:= by
      intro x hx
      exact Finset.mem_image_of_mem _ (D.incidence x (hR (Finset.mem_filter.mp hx).1)).1
    change (X.card:ℝ)≤ _
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    calc
      _≤∑q∈Q,H:= Finset.sum_le_sum (fun q _=> by
        have he:X.filter (fun x=> rwParent V x.1= q)= R.filter (fun x=> x.2= t∧ rwParent V x.1= q):= by
          ext x;simp only [X,Finset.mem_filter,and_assoc]
        rw [he];exact hCap t q)
      _= _:= by simp [nsmul_eq_mul,mul_comm]
  have hRcount:(R.card:ℝ)≤(T.card:ℝ)*(H*Q.card):= by
    rw [Finset.card_eq_sum_card_image Prod.snd R,Nat.cast_sum]
    exact (Finset.sum_le_sum hTube).trans_eq (by simp [nsmul_eq_mul])
  have hT:(T.card:ℝ)≤(D.R.image Prod.snd).card:= by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hR)
  have H₁:= mul_le_mul hT (mul_le_mul_of_nonneg_left hQ hH.le) (by positivity) (Nat.cast_nonneg _)
  have H₂:= hHalf.trans (mul_le_mul_of_nonneg_left (hRcount.trans H₁) (by norm_num : (0:ℝ)≤2))
  rw [rwNice_R_card D,Nat.cast_mul] at H₂
  apply (div_le_iff₀ (by positivity)).2
  exact H₂.trans_eq (by dsimp[H];ring)

end
end R532
