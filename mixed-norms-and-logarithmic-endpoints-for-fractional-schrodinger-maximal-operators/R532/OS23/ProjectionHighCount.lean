module
public import R532.OS23.RegularCover

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem projection_floor_near {n:ℕ}{θ W:ℝ}{p q:GridPoint}
    (h:|regularProjection n θ q-regularProjection n θ p|≤W*delta n):
    |(projectionKey n θ q:ℝ)-(projectionKey n θ p:ℝ)|≤W+1:=by
  have hd:0 < delta n:=delta_pos n
  have hp:=R532.spFloor_error hd (regularProjection n θ p)
  have hq:=R532.spFloor_error hd (regularProjection n θ q)
  change delta n*(projectionKey n θ p:ℝ)≤regularProjection n θ p ∧
      regularProjection n θ p<delta n*((projectionKey n θ p:ℝ)+1) at hp
  change delta n*(projectionKey n θ q:ℝ)≤regularProjection n θ q ∧
      regularProjection n θ q<delta n*((projectionKey n θ q:ℝ)+1) at hq
  obtain ⟨hp1,hp2⟩:=hp
  obtain ⟨hq1,hq2⟩:=hq
  obtain ⟨h1,h2⟩:=abs_le.mp h
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hp1,hp2,hq1,hq2,h1]
  · apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hp1,hp2,hq1,hq2,h2]

def projectionExpanded (θ R:ℝ)(n:ℕ)(P:Finset GridPoint)(a:ℤ):Finset GridPoint:=
    P.filter (fun q=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤R)

theorem high_projection_count {n:ℕ}{θ W M:ℝ}(hW:0 ≤ W)(hM:0 < M)(P:Finset GridPoint):
    (projectionCells n θ (projectionHigh n θ W M P)).card*M≤(2*W+3)*P.card:=by
  let H:=projectionCells n θ (projectionHigh n θ W M P)
  have hBig:∀a∈H,M≤(projectionExpanded θ (W+1) n P a).card:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    have h:= (Finset.mem_filter.mp hp).2
    apply h.trans
    exact_mod_cast Finset.card_le_card (show projectionNear n θ W P p⊆projectionExpanded θ (W+1) n P (projectionKey n θ p) by
      intro q hq
      obtain ⟨hqP,hqnear⟩:=Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqP,projection_floor_near hqnear⟩)
  have hFew:∀q∈P,((H.filter (fun a:ℤ=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1)).card:ℝ)≤2*W+3:=by
    intro q hq
    let A:=H.filter (fun a:ℤ=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1)
    have hh:=integer_interval_count 1 (by norm_num) (projectionKey n θ q:ℝ) (W+1) (by linarith) A (by
      intro a ha
      have h:|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1:=(Finset.mem_filter.mp ha).2
      simpa only [one_mul,abs_sub_comm] using h)
    simpa [A] using (hh.trans_eq (by ring : 2*(W+1)/1+1=2*W+3))
  have he:(∑a∈H,((projectionExpanded θ (W+1) n P a).card:ℝ))=
      ∑q∈P,((H.filter (fun a:ℤ=>|(projectionKey n θ q:ℝ)-(a:ℝ)|≤W+1)).card:ℝ):=by
    simp only [projectionExpanded,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact Finset.sum_comm
  calc
    _ = ∑a∈H,M:=by simp [H,nsmul_eq_mul]
    _ ≤ _:=Finset.sum_le_sum hBig
    _ = _:=he
    _ ≤ ∑q∈P,(2*W+3):=Finset.sum_le_sum hFew
    _ = _:=by simp [nsmul_eq_mul];ring

theorem high_projection_upper {n:ℕ}{θ W M:ℝ}(hW:0 ≤ W)(hM:0 < M)(P:Finset GridPoint):
    ((projectionCells n θ (projectionHigh n θ W M P)).card:ℝ)≤(2*W+3)*P.card/M:=
  (le_div_iff₀ hM).2 (high_projection_count hW hM P)

theorem two_projection_keys_coordinate_bound {n:ℕ}{θ φ a:ℝ}{p q:GridPoint}(ha:0 < a)(ha1:a ≤ 1)
    (hθ:|θ|≤1)(hSep:a ≤ |θ-φ|)
    (h1:projectionKey n θ p=projectionKey n θ q)
    (h2:projectionKey n φ p=projectionKey n φ q):
    |gridX (delta n) p-gridX (delta n) q|≤2*delta n/a ∧
    |gridY (delta n) p-gridY (delta n) q|≤3*delta n/a:=by
  let d:=delta n
  let X:=gridX d p-gridX d q
  let Y:=gridY d p-gridY d q
  have hθ':|θ*X+Y|≤d:=by
    convert projection_key_dist h1 using 2
    dsimp [X,Y,regularProjection,d];ring
  have hφ':|φ*X+Y|≤d:=by
    convert projection_key_dist h2 using 2
    dsimp [X,Y,regularProjection,d];ring
  have hxy:|(θ-φ)*X|≤2*d:=by
    rw [show (θ-φ)*X=(θ*X+Y)-(φ*X+Y) by ring]
    have hh:|(θ*X+Y)-(φ*X+Y)|≤|θ*X+Y|+|φ*X+Y|:=by simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (θ*X+Y) 0 (φ*X+Y))
    exact hh.trans (by linarith)
  rw [abs_mul] at hxy
  have hX:|X|≤2*d/a:=(le_div_iff₀ ha).2 (by
    have h:=mul_le_mul_of_nonneg_right hSep (abs_nonneg X)
    linarith [mul_comm |X| a])
  have hY:|Y|≤3*d/a:=by
    have hh:|Y|≤d+|X|:=by
      rw [show Y=(θ*X+Y)-θ*X by ring]
      apply (show |(θ*X+Y)-θ*X|≤|θ*X+Y|+|θ*X| by simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (θ*X+Y) 0 (θ*X))).trans
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_right hθ (abs_nonneg X)]
    apply hh.trans
    apply (le_div_iff₀ ha).2
    have hxx:|X| * a≤2*d:=(le_div_iff₀ ha).mp hX
    nlinarith only [hxx,mul_le_mul_of_nonneg_right ha1 (delta_pos n).le]
  exact ⟨hX,hY⟩

def doubleProjectionFiber (n:ℕ)(θ φ:ℝ)(Q:Finset GridPoint)(k:ℤ×ℤ):Finset GridPoint:=
    Q.filter (fun p=>projectionKey n θ p=k.1∧projectionKey n φ p=k.2)

theorem double_projection_fiber_count {n:ℕ}{θ φ a:ℝ}(ha:0 < a)(ha1:a ≤ 1)(hθ:|θ|≤1)(hSep:a≤|θ-φ|)
    (Q:Finset GridPoint)(k:ℤ×ℤ):
    ((doubleProjectionFiber n θ φ Q k).card:ℝ)≤49/a^2:=by
  let F:=doubleProjectionFiber n θ φ Q k
  by_cases hF:F.Nonempty
  · obtain ⟨p,hp⟩:=hF
    have hKeys:∀q∈F,projectionKey n θ q=projectionKey n θ p∧projectionKey n φ q=projectionKey n φ p:=by
      intro q hq
      have h1:=(Finset.mem_filter.mp hp).2
      have h2:=(Finset.mem_filter.mp hq).2
      exact ⟨h2.1.trans h1.1.symm,h2.2.trans h1.2.symm⟩
    have hCoords:∀q∈F,|gridX (delta n) q-gridX (delta n) p|≤2*delta n/a∧
        |gridY (delta n) q-gridY (delta n) p|≤3*delta n/a:=fun q hq=>
      two_projection_keys_coordinate_bound ha ha1 hθ hSep (hKeys q hq).1 (hKeys q hq).2
    let X:=F.image Prod.fst
    let Y:=F.image Prod.snd
    have hX:(X.card:ℝ)≤7/a:=by
      have hh:=integer_interval_count (delta n) (delta_pos n) (gridX (delta n) p) (2*delta n/a) (by positivity [delta_pos n]) X (by
        intro x hx; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx; exact (hCoords q hq).1)
      apply hh.trans
      apply (le_div_iff₀ ha).2
      have he:(2*(2*delta n/a)/delta n+1)*a=4+a:=by field_simp [(delta_pos n).ne',ha.ne'];ring
      rw [he];linarith
    have hY:(Y.card:ℝ)≤7/a:=by
      have hh:=integer_interval_count (delta n) (delta_pos n) (gridY (delta n) p) (3*delta n/a) (by positivity [delta_pos n]) Y (by
        intro y hy; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy; exact (hCoords q hq).2)
      apply hh.trans
      apply (le_div_iff₀ ha).2
      have he:(2*(3*delta n/a)/delta n+1)*a=6+a:=by field_simp [(delta_pos n).ne',ha.ne'];ring
      rw [he];linarith
    have hsub:F⊆X.product Y:=fun q hq=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
    change (F.card:ℝ) ≤ _
    calc
      _ ≤ ((X.product Y).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      _ = (X.card:ℝ)*Y.card:=by simp
      _ ≤ (7/a)*(7/a):=mul_le_mul hX hY (by positivity) (by positivity)
      _ = _:=by ring
  · change (F.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity

theorem two_projection_count {n:ℕ}{θ φ a:ℝ}(ha:0 < a)(ha1:a ≤ 1)(hθ:|θ|≤1)(hSep:a≤|θ-φ|)
    (Q:Finset GridPoint):
    (Q.card:ℝ)≤(49/a^2)*(projectionCells n θ Q).card*(projectionCells n φ Q).card:=by
  let f:=fun p:GridPoint=>(projectionKey n θ p,projectionKey n φ p)
  let S:=Q.image f
  have hsub:S⊆(projectionCells n θ Q).product (projectionCells n φ Q):=by
    intro k hk
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have hCard:Q.card=∑k∈S,(doubleProjectionFiber n θ φ Q k).card:=by
    rw [Finset.card_eq_sum_card_image f Q]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
  rw [hCard,Nat.cast_sum]
  calc
    _ ≤ ∑k∈S,(49/a^2):=Finset.sum_le_sum fun k _=>double_projection_fiber_count ha ha1 hθ hSep Q k
    _ = (S.card:ℝ)*(49/a^2):=by simp [nsmul_eq_mul]
    _ ≤ (((projectionCells n θ Q).product (projectionCells n φ Q)).card:ℝ)*(49/a^2):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ = _:=by change ((#((projectionCells n θ Q) ×ˢ (projectionCells n φ Q))):ℝ)*(49/a^2)=_;rw [Finset.card_product,Nat.cast_mul];ring

end
end R532.OS23
