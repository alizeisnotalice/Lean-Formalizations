module
public import R532.OS29.CommonTube

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem rich_points {α:Type*}(P:Finset α)(hP:P.Nonempty)(w:α→ℝ){l u:ℝ}
    (hl:0<l)(hu:0<u)(hw:∀p∈P,0≤w p∧w p≤u)(hMass:l*P.card≤∑p∈P,w p):
    ∃Q⊆P,Q.Nonempty ∧ l*P.card/(2*u)≤Q.card ∧ ∀p∈Q,l/2≤w p:=by
  let Q:=P.filter fun p=>l/2≤w p
  let R:=P.filter fun p=>¬l/2≤w p
  have hpart:∑p∈Q,w p+∑p∈R,w p=∑p∈P,w p:=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hR:∑p∈R,w p≤(P.card:ℝ)*(l/2):=by
    calc
      _ ≤ ∑p∈R,l/2:=Finset.sum_le_sum fun p hp=>(lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ = (R.card:ℝ)*(l/2):=by simp [nsmul_eq_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  have hQmass:l*P.card/2≤∑p∈Q,w p:=by linarith
  have hQup:∑p∈Q,w p≤(Q.card:ℝ)*u:=by
    calc
      _ ≤ ∑p∈Q,u:=Finset.sum_le_sum fun p hp=>(hw p (Finset.mem_filter.mp hp).1).2
      _ = _:=by simp [nsmul_eq_mul]
  have hQcard:l*P.card/(2*u)≤Q.card:=by apply (div_le_iff₀ (by positivity)).2; linarith [hQmass.trans hQup]
  have hQp:0<(Q.card:ℝ):=(show 0<l*P.card/(2*u) by positivity [show 0<(P.card:ℝ) by exact_mod_cast hP.card_pos]).trans_le hQcard
  exact ⟨Q,Finset.filter_subset _ _,Finset.card_pos.mp (by exact_mod_cast hQp),hQcard,
    fun p hp=>(Finset.mem_filter.mp hp).2⟩

/-- A.23–A.24, actual selections of rich fine points with heavy fine
rows inside a single chosen coarse tube. -/
theorem actual_rich_fine_points (n:ℕ){s A m M B:ℝ}(hs:0≤s)(hA:1≤A)(hm:0<m)(hM:0<M)(hB:0<B)
    (P:Finset GridPoint)(Q:GridPoint)(hQ:Q∈P.image (coarseLabel n))
    (rows:GridPoint→Finset TubeLabel)(T:TubeLabel)
    (hNC:∀p∈P,slopeNC (delta (2*n)) s A (rows p))
    (hMrow:∀p∈P,(rows p).card≤M)
    (hW:m*(pointFiber n P Q).card≤B*(coarseWeight n P Q rows T)):
    ∃P'⊆pointFiber n P Q,P'.Nonempty ∧
      (m/B)*(pointFiber n P Q).card/(2*(A*(delta n)^s*M))≤P'.card ∧
      ∀p∈P',m/(2*B)≤(((rows p).filter fun t=>coarseLabel n t=T).card:ℝ) ∧
        (((rows p).filter fun t=>coarseLabel n t=T).card:ℝ)≤A*(delta n)^s*M:=by
  let W:=fun p=>(((rows p).filter fun t=>coarseLabel n t=T).card:ℝ)
  have hW':(m/B)*(pointFiber n P Q).card≤∑p∈pointFiber n P Q,W p:=by
    rw [show (∑p∈pointFiber n P Q,W p)=(coarseWeight n P Q rows T:ℝ) by dsimp [W,coarseWeight]; push_cast; rfl]
    have h: (m/B)*(pointFiber n P Q).card=m*(pointFiber n P Q).card/B:=by ring
    rw [h]
    apply (div_le_iff₀ hB).2
    linarith
  have hU:∀p∈pointFiber n P Q,0≤W p∧W p≤A*(delta n)^s*M:=by
    intro p hp
    have hpP: p∈P:=(Finset.mem_filter.mp hp).1
    exact ⟨by dsimp [W]; positivity,(fine_row_coarse_fiber_bound n hs (by linarith) _ (hNC p hpP) T).trans
      (mul_le_mul_of_nonneg_left (hMrow p hpP) (by positivity [delta_pos n]))⟩
  obtain ⟨P',hP',hP'0,hcard,hrich⟩:=rich_points _ (pointFiber_nonempty n hQ) W
    (show 0<m/B by positivity) (show 0<A*(delta n)^s*M by positivity [delta_pos n]) hU hW'
  refine ⟨P',hP',hP'0,hcard,?_⟩
  intro p hp
  exact ⟨by have hh:=hrich p hp; change m/B/2≤_ at hh; convert hh using 1 <;> ring, (hU p (hP' hp)).2⟩

/-- True weighted pushforward to vertical coordinates of the pruned
coarse fiber; extract actual τ-row labels by quantile thinning. -/
theorem coarse_vertical_thin {d τ A C:ℝ}(hd:0<d)(hd1:d≤1)(hτ:0≤τ)(hA:1≤A)(hC:1≤C)
    (Q:Finset GridPoint)(hQ:Q.Nonempty)(T:TubeLabel)
    (hNC:pointNC d τ A Q)(hInc:∀p∈Q,incidence d C p T)(hSlope:|gridX d T|≤1):
    ∃Y⊆Q.image (gridY d),d^(-τ)/(2*(A*(2+2*C)^τ))≤Y.card ∧
      (Y.card:ℝ)≤d^(-τ)∧lineNC d τ (4*(A*(2+2*C)^τ)) Y:=by
  let S:=Q.image (gridY d)
  let w:=fun x=>((Q.filter fun p=>gridY d p=x).card:ℝ)
  have hMass:∑x∈S,w x=Q.card:=by dsimp [S,w]; exact_mod_cast (Finset.card_eq_sum_card_image (gridY d) Q).symm
  have hA':1≤A*(2+2*C)^τ:=one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow (by linarith) hτ)
  have hNC':weightedLineNC d τ (A*(2+2*C)^τ) S w:=by
    intro u r hr
    let R:=Q.filter fun p=>|gridY d p-u|≤r
    have he:∑x∈S.filter (fun x=>|x-u|≤r),w x=R.card:=weighted_image_count Q (gridY d) _
    rw [he,hMass]
    by_cases hR:R.Nonempty
    · obtain ⟨p,hp⟩:=hR
      have hp':=Finset.mem_filter.mp hp
      have hsub:R⊆Q.filter (fun q=>gridDist d p q≤(2+2*C)*r):=by
        intro q hq
        have hq':=Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hq'.1,?_⟩
        have hh:=incidence_horizontal (hInc p hp'.1) (hInc q hq'.1) hSlope
        have h:=abs_sub_le (gridY d p) u (gridY d q)
        rw [abs_sub_comm u (gridY d q)] at h
        have hdif:|gridY d p-gridY d q|≤2*r:=by linarith [hp'.2,hq'.2]
        unfold gridDist
        exact max_le (by nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤2*C by positivity)]) (by nlinarith [mul_nonneg (show 0≤2*C by positivity) (hd.trans_le hr).le])
      have hrad:d≤(2+2*C)*r:=by nlinarith [mul_nonneg (show 0≤1+2*C by positivity) (hd.trans_le hr).le]
      have hc:(R.card:ℝ)≤((Q.filter fun q=>gridDist d p q≤(2+2*C)*r).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      have hh:=hc.trans (hNC p _ hrad)
      rw [Real.mul_rpow (by positivity : 0≤2+2*C) (hd.trans_le hr).le] at hh
      simpa [mul_assoc] using hh
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR,Finset.card_empty,Nat.cast_zero]
      positivity [hd.trans_le hr]
  exact weighted_line_thin hd hd1 hτ hA' S w (fun _ _=>by dsimp [w]; positivity)
    (by rw [hMass]; exact_mod_cast hQ.card_pos) hNC'

end
end R532.OS29
