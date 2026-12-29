module
public import R532.OS29.QuantileNC

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem weighted_image_count {α β:Type*}(P:Finset α)(f:α→β)(R:β→Prop):
    ∑b∈(P.image f).filter R,((P.filter fun a=>f a=b).card:ℝ)
      =((P.filter fun a=>R (f a)).card:ℝ):=by
  let Q:=P.filter fun a=>R (f a)
  have hImage:Q.image f=(P.image f).filter R:=by
    ext b; simp only [Q,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨ha,hR⟩,rfl⟩; exact ⟨⟨a,ha,rfl⟩,hR⟩
    · rintro ⟨⟨a,ha,rfl⟩,hR⟩; exact ⟨a,⟨ha,hR⟩,rfl⟩
  rw [←hImage]
  have hCard:=Finset.card_eq_sum_card_image f Q
  have hCast:(Q.card:ℝ)=∑b∈Q.image f,((Q.filter fun a=>f a=b).card:ℝ):=by exact_mod_cast hCard
  rw [hCast]
  apply Finset.sum_congr rfl
  intro b hb
  have hb':R b:=by rw [hImage] at hb; exact (Finset.mem_filter.mp hb).2
  have he:(P.filter fun a=>f a=b)=(Q.filter fun a=>f a=b):=by
    ext a; simp only [Finset.mem_filter,Q]
    exact ⟨fun h=>⟨⟨h.1,h.2.symm ▸ hb'⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  rw [he]

/-- Energy pruning, bounded coordinate rounding, and actual quantile
selection of the projected set. This is the all-subsets part of A.6. -/
theorem project_energy_thin {d s E:ℝ}(hd:0<d)(hd1:d≤1)(hs:0≤s)(hE:0≤E)
    (P:Finset GridPoint)(hP:P.Nonempty)(a:ℝ)(f:GridPoint→ℝ)
    (hf:∀p∈P,|f p-project d a p|≤d)
    (hEnergy:∑p∈P,∑q∈P,positiveWeight d s (projectedDist d a p q)≤E*P.card):
    ∃X⊆P.image f, (d^(-s))/(2*max 1 (4*E*4^s/P.card))≤X.card ∧
      (X.card:ℝ)≤d^(-s) ∧ lineNC d s (4*max 1 (4*E*4^s/P.card)) X:=by
  obtain ⟨Q,hQP,hQcard,hQ⟩:=energy_prune P hP (projectedDist d a) hd hs hE hEnergy
  have hPp:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hQp:0<(Q.card:ℝ):=by linarith
  have hQ0:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hQp)
  let S:=Q.image f
  let w:=fun x=>((Q.filter fun p=>f p=x).card:ℝ)
  have hMass:∑x∈S,w x=Q.card:=by
    dsimp only [S,w]
    exact_mod_cast (Finset.card_eq_sum_card_image f Q).symm
  let A:=max 1 (4*E*4^s/P.card)
  have hA:1≤A:=le_max_left _ _
  have hNC:weightedLineNC d s A S w:=by
    intro u r hr
    let R:=Q.filter fun p=>|f p-u|≤r
    have he:∑x∈S.filter (fun x=>|x-u|≤r),w x=R.card:=weighted_image_count Q f _
    rw [he,hMass]
    by_cases hR:R.Nonempty
    · obtain ⟨p,hp⟩:=hR
      have hpQ:=Finset.mem_filter.mp hp
      have hsub:R⊆Q.filter (fun q=>projectedDist d a p q≤4*r):=by
        intro q hq
        have hqQ:=Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqQ.1,?_⟩
        have h1:=hf p (hQP hpQ.1)
        have h2:=hf q (hQP hqQ.1)
        have h3:=abs_sub_le (f p) u (f q)
        rw [abs_sub_comm u (f q)] at h3
        have h4:=abs_sub_le (project d a p) (f p) (project d a q)
        have h5:=abs_sub_le (f p) (f q) (project d a q)
        rw [abs_sub_comm (project d a p) (f p)] at h4
        unfold projectedDist
        linarith [hpQ.2,hqQ.2]
      have hbound:=hQ p hpQ.1 (4*r) (by linarith)
      have hcard:(R.card:ℝ)≤((Q.filter fun q=>projectedDist d a p q≤4*r).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      have hRpow:0≤r^s:=Real.rpow_nonneg (hd.trans_le hr).le _
      have hprod:2*E*4^s≤A*Q.card:=by
        have hh:4*E*4^s≤A*P.card:=(div_le_iff₀ hPp).1 (le_max_right _ _)
        have hx:=mul_le_mul_of_nonneg_left hQcard (show 0≤A by linarith)
        nlinarith
      calc
        _ ≤ (2*E)*(4*r)^s:=hcard.trans hbound
        _ = (2*E*4^s)*r^s:=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (hd.trans_le hr).le]; ring
        _ ≤ (A*(Q.card:ℝ))*r^s:=mul_le_mul_of_nonneg_right hprod hRpow
        _ = _:=by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hd.trans_le hr).le _)) hQp.le
  obtain ⟨X,hXS,hXl,hXu,hXnc⟩:=weighted_line_thin hd hd1 hs hA S w (fun _ _=>by dsimp [w]; positivity)
    (by rw [hMass]; exact hQp) hNC
  exact ⟨X,hXS.trans (Finset.image_subset_image hQP),hXl,hXu,hXnc⟩

end
end R532.OS29
