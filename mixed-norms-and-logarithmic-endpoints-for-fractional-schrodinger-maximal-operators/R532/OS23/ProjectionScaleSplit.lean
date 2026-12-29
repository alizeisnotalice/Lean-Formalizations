module
public import R532.OS23.ProjectionStripRegular

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def coarseTubeDepth (n d:ℕ)(θ W:ℝ)(P:Finset GridPoint)(p:GridPoint):Finset GridPoint:=
    (P.image (coarseLabel (n-d))).filter (fun q=>|regularProjection d θ q-regularProjection n θ p|≤W*delta d)

def coarseTubeHigh (n d:ℕ)(θ W M:ℝ)(P:Finset GridPoint):Finset GridPoint:=
    P.filter (fun p=>M ≤ (coarseTubeDepth n d θ W P p).card)

def localTubeHigh (n:ℕ)(θ W R M:ℝ)(P:Finset GridPoint):Finset GridPoint:=
    P.filter (fun p=>M ≤ (localTubeNear n θ W R P p).card)

theorem projection_coarse_general {n d:ℕ}(hd:d ≤ n){θ:ℝ}(hθ:|θ|≤1)(p:GridPoint):
    |regularProjection n θ p-regularProjection d θ (coarseLabel (n-d) p)|≤2*delta d:=by
  have h:=offsets_general d (n-d) p
  rw [show d+(n-d)=n by omega] at h
  have hx:|gridX (delta n) p-gridX (delta d) (coarseLabel (n-d) p)|≤delta d:=by rw [abs_of_nonneg h.1];exact h.2.1.le
  have hy:|gridY (delta n) p-gridY (delta d) (coarseLabel (n-d) p)|≤delta d:=by rw [abs_of_nonneg h.2.2.1];exact h.2.2.2.le
  unfold regularProjection
  rw [show θ*gridX (delta n) p+gridY (delta n) p-(θ*gridX (delta d) (coarseLabel (n-d) p)+gridY (delta d) (coarseLabel (n-d) p))=
      θ*(gridX (delta n) p-gridX (delta d) (coarseLabel (n-d) p))+
      (gridY (delta n) p-gridY (delta d) (coarseLabel (n-d) p)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul hθ hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]

theorem fine_keys_near_projection {n:ℕ}{θ R:ℝ}{p q:GridPoint}
    (h:|(projectionKey n θ q:ℝ)-(projectionKey n θ p:ℝ)|≤R):
    |regularProjection n θ q-regularProjection n θ p|≤(R+1)*delta n:=by
  have hp:=R532.spFloor_error (delta_pos n) (regularProjection n θ p)
  have hq:=R532.spFloor_error (delta_pos n) (regularProjection n θ q)
  change delta n*(projectionKey n θ p:ℝ) ≤ regularProjection n θ p∧
      regularProjection n θ p < delta n*((projectionKey n θ p:ℝ)+1) at hp
  change delta n*(projectionKey n θ q:ℝ) ≤ regularProjection n θ q∧
      regularProjection n θ q < delta n*((projectionKey n θ q:ℝ)+1) at hq
  obtain ⟨h1,h2⟩:=abs_le.mp h
  have h3:=mul_le_mul_of_nonneg_left h1 (delta_pos n).le
  have h4:=mul_le_mul_of_nonneg_left h2 (delta_pos n).le
  exact abs_le.mpr ⟨by nlinarith only [hp.1,hp.2,hq.1,hq.2,h3],by nlinarith only [hp.1,hp.2,hq.1,hq.2,h4]⟩

theorem same_coarse_grid_dist {n d:ℕ}(hd:d ≤ n){p q:GridPoint}(h:coarseLabel (n-d) p=coarseLabel (n-d) q):
    gridDist (delta n) p q ≤ delta d:=by
  have hp:=offsets_general d (n-d) p
  have hq:=offsets_general d (n-d) q
  rw [show d+(n-d)=n by omega,h] at hp
  rw [show d+(n-d)=n by omega] at hq
  exact max_le
    (abs_le.mpr ⟨by linarith [hp.1,hp.2.1,hq.1,hq.2.1],by linarith [hp.1,hp.2.1,hq.1,hq.2.1]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.2.1,hp.2.2.2,hq.2.2.1,hq.2.2.2],by linarith [hp.2.2.1,hp.2.2.2,hq.2.2.1,hq.2.2.2]⟩)

theorem projection_expanded_coarse_capture {n d:ℕ}(hd:d ≤ n){θ W:ℝ}(hθ:|θ|≤1)(hW:0 ≤ W)
    {P:Finset GridPoint}{p q:GridPoint}(hq:q∈projectionExpanded θ (W+1) n P (projectionKey n θ p)):
    coarseLabel (n-d) q∈coarseTubeDepth n d θ (W+4) P p:=by
  obtain ⟨hqP,hqK⟩:=Finset.mem_filter.mp hq
  have hA:=fine_keys_near_projection (n:=n) (θ:=θ) (p:=p) (q:=q) hqK
  have hD:delta n ≤ delta d:=by rw [←show d+(n-d)=n by omega];exact delta_add_le_left d (n-d)
  have hB:=projection_coarse_general hd hθ q
  have hh:=abs_sub_le (regularProjection d θ (coarseLabel (n-d) q)) (regularProjection n θ q) (regularProjection n θ p)
  rw [abs_sub_comm (regularProjection d θ (coarseLabel (n-d) q)) (regularProjection n θ q)] at hh
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqP,?_⟩
  have hC:(W+1+1)*delta n ≤ (W+2)*delta d:=by nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ W+2 by linarith)]
  linarith only [hA,hB,hh,hC]

theorem expanded_fiber_dense {n d:ℕ}(hd:d ≤ n){θ W N M:ℝ}(hW:0 ≤ W)(hN:0 < N)(hM:0 < M)
    (P:Finset GridPoint)(a:ℤ)
    (hMass:N ≤ (projectionExpanded θ (W+1) n P a).card)
    (hCoarse:(((projectionExpanded θ (W+1) n P a).image (coarseLabel (n-d))).card:ℝ) ≤ M):
    ((projectionExpanded θ (W+1) n P a).card:ℝ)≤
      2*((projectionExpanded θ (W+1) n P a∩localTubeHigh n θ (2*W+3) (delta d) (N/(2*M)) P).card:ℝ):=by
  let Q:=projectionExpanded θ (W+1) n P a
  let S:=Q.image (coarseLabel (n-d))
  let L:=S.filter (fun q=>¬N/(2*M) ≤ ((pointFiber (n-d) Q q).card:ℝ))
  let H:=S.filter (fun q=>N/(2*M) ≤ ((pointFiber (n-d) Q q).card:ℝ))
  let V:=Q.filter (fun p=>coarseLabel (n-d) p∈H)
  have hL:∑q∈L,((pointFiber (n-d) Q q).card:ℝ) ≤ N/2:=by
    calc
      _ ≤ ∑q∈L,N/(2*M):=Finset.sum_le_sum fun q hq=>(lt_of_not_ge (Finset.mem_filter.mp hq).2).le
      _ = (L.card:ℝ)*(N/(2*M)):=by simp [nsmul_eq_mul]
      _ ≤ M*(N/(2*M)):=mul_le_mul_of_nonneg_right
        ((by exact_mod_cast Finset.card_filter_le _ _ : (L.card:ℝ) ≤ S.card).trans hCoarse) (by positivity)
      _ = _:=by field_simp [hM.ne'] <;> ring
  have hH:∑q∈H,((pointFiber (n-d) Q q).card:ℝ)=(V.card:ℝ):=by
    have hMap:∀p∈V,coarseLabel (n-d) p∈H:=fun p hp=>(Finset.mem_filter.mp hp).2
    have he:=Finset.card_eq_sum_card_fiberwise (f:=coarseLabel (n-d)) (s:=V) (t:=H) hMap
    rw [he,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q hq
    apply congrArg (fun T:Finset GridPoint=>(T.card:ℝ))
    ext p
    simp only [V,pointFiber,Finset.mem_filter]
    exact ⟨fun h=>⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  have hQV:(Q.card:ℝ) ≤ 2*V.card:=by
    have hh:=pointFiber_card_sum (n-d) Q
    change ∑q∈S,((pointFiber (n-d) Q q).card:ℝ)=(Q.card:ℝ) at hh
    have hp:=Finset.sum_filter_add_sum_filter_not S (fun q=>N/(2*M) ≤ ((pointFiber (n-d) Q q).card:ℝ)) (fun q=>((pointFiber (n-d) Q q).card:ℝ))
    change (∑q∈H,_)+(∑q∈L,_)=_ at hp
    rw [hH,hh] at hp
    linarith only [hp,hMass,hL]
  have hsub:V⊆Q∩localTubeHigh n θ (2*W+3) (delta d) (N/(2*M)) P:=by
    intro p hp
    obtain ⟨hpQ,hpH⟩:=Finset.mem_filter.mp hp
    have hf: N/(2*M) ≤ ((pointFiber (n-d) Q (coarseLabel (n-d) p)).card:ℝ):=(Finset.mem_filter.mp hpH).2
    have hfsub:pointFiber (n-d) Q (coarseLabel (n-d) p)⊆localTubeNear n θ (2*W+3) (delta d) P p:=by
      intro q hq
      obtain ⟨hqQ,hqK⟩:=Finset.mem_filter.mp hq
      obtain ⟨hpP,hpa⟩:=Finset.mem_filter.mp hpQ
      obtain ⟨hqP,hqa⟩:=Finset.mem_filter.mp hqQ
      have h1:|(projectionKey n θ q:ℝ)-(projectionKey n θ p:ℝ)|≤2*(W+1):=by
        have hh:=abs_sub_le (projectionKey n θ q:ℝ) a (projectionKey n θ p:ℝ)
        rw [abs_sub_comm (a:ℝ) (projectionKey n θ p:ℝ)] at hh
        linarith
      exact Finset.mem_filter.mpr ⟨hqP,
        (fine_keys_near_projection h1).trans_eq (by ring),
        same_coarse_grid_dist hd hqK.symm⟩
    exact Finset.mem_inter.mpr ⟨hpQ,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpQ).1,
      hf.trans (by exact_mod_cast Finset.card_le_card hfsub)⟩⟩
  exact hQV.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by norm_num))

/-- Discrete counterpart of OS23 Proposition 4.38. Genuine coarse
and local multiplicities are taken from the same point support.
No independence, no scale-density or averaging premise. -/
theorem actual_projection_scale_split {n d:ℕ}(hd:d ≤ n){θ W N M:ℝ}
    (hθ:|θ|≤1)(hW:0 ≤ W)(hN:0 < N)(hM:0 < M)(P:Finset GridPoint):
    ((projectionHigh n θ W N P\coarseTubeHigh n d θ (W+4) M P).card:ℝ)≤
      2*(2*W+3)*(localTubeHigh n θ (2*W+3) (delta d) (N/(2*M)) P).card:=by
  let G:=projectionHigh n θ W N P\coarseTubeHigh n d θ (W+4) M P
  let B:=projectionCells n θ G
  let F:=localTubeHigh n θ (2*W+3) (delta d) (N/(2*M)) P
  have hEach:∀a∈B,((projectionFiber n θ G a).card:ℝ) ≤ 2*((projectionExpanded θ (W+1) n F a).card:ℝ):=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    let Q:=projectionExpanded θ (W+1) n P (projectionKey n θ p)
    have hpG:=Finset.mem_sdiff.mp hp
    have hpP: p∈P:=(Finset.mem_filter.mp hpG.1).1
    have hMass:N ≤ Q.card:=by
      have hh:projectionNear n θ W P p⊆Q:=by
        intro q hq
        obtain ⟨hqP,hqNear⟩:=Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqP,projection_floor_near hqNear⟩
      exact (Finset.mem_filter.mp hpG.1).2.trans (by exact_mod_cast Finset.card_le_card hh)
    have hCoarse:((Q.image (coarseLabel (n-d))).card:ℝ) ≤ M:=by
      have hsub:Q.image (coarseLabel (n-d))⊆coarseTubeDepth n d θ (W+4) P p:=by
        intro q hq
        obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
        exact projection_expanded_coarse_capture hd hθ hW hr
      have hSmall:((coarseTubeDepth n d θ (W+4) P p).card:ℝ) < M:=by
        have h:=hpG.2
        simp only [coarseTubeHigh,Finset.mem_filter,hpP,true_and,not_le] at h
        exact h
      exact (by exact_mod_cast Finset.card_le_card hsub : ((Q.image (coarseLabel (n-d))).card:ℝ)≤
        (coarseTubeDepth n d θ (W+4) P p).card).trans hSmall.le
    have hDense:=expanded_fiber_dense (θ:=θ) hd hW hN hM P (projectionKey n θ p) hMass hCoarse
    have he:Q∩F=projectionExpanded θ (W+1) n F (projectionKey n θ p):=by
      ext q
      simp only [Q,projectionExpanded,Finset.mem_filter,Finset.mem_inter]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨(Finset.mem_filter.mp h.1).1,h.2⟩,h.1⟩⟩
    have hsub:projectionFiber n θ G (projectionKey n θ p)⊆Q:=by
      intro q hq
      obtain ⟨hqG,hqeq⟩:=Finset.mem_filter.mp hq
      have hqP: q∈P:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hqG).1).1
      exact Finset.mem_filter.mpr ⟨hqP,by rw [hqeq];simp;linarith⟩
    exact (by exact_mod_cast Finset.card_le_card hsub :
      ((projectionFiber n θ G (projectionKey n θ p)).card:ℝ) ≤ Q.card).trans (hDense.trans_eq (by rw [he]))
  have hFsum:∑a∈B,((projectionExpanded θ (W+1) n F a).card:ℝ) ≤ (2*W+3)*F.card:=by
    have he:(∑a∈B,((projectionExpanded θ (W+1) n F a).card:ℝ))=
      ∑q∈F,((B.filter (fun a:ℤ=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1)).card:ℝ):=by
      simp only [projectionExpanded,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      exact Finset.sum_comm
    rw [he]
    calc
      _ ≤ ∑q∈F,(2*W+3):=Finset.sum_le_sum fun q hq=>by
        have h:=integer_interval_count 1 (by norm_num) (projectionKey n θ q:ℝ) (W+1) (by linarith)
          (B.filter (fun a:ℤ=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1)) (by
            intro a ha
            simpa [abs_sub_comm] using (Finset.mem_filter.mp ha).2)
        exact h.trans_eq (by ring)
      _ = _:=by simp [nsmul_eq_mul];ring
  change (G.card:ℝ) ≤ _
  rw [projection_partition n θ G,Nat.cast_sum]
  calc
    _ ≤ ∑a∈B,2*((projectionExpanded θ (W+1) n F a).card:ℝ):=Finset.sum_le_sum hEach
    _ = 2*(∑a∈B,((projectionExpanded θ (W+1) n F a).card:ℝ)):=by rw [Finset.mul_sum]
    _ ≤ _:= (mul_le_mul_of_nonneg_left hFsum (by norm_num)).trans_eq (by ring)

end
end R532.OS23
