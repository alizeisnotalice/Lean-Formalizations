module
public import R532.OS29.Coarsen

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

def pointFiber (n:ℕ)(P:Finset GridPoint)(Q:GridPoint):Finset GridPoint:=
    P.filter (fun p=>coarseLabel n p=Q)

def localPoints (n:ℕ)(P:Finset GridPoint)(Q:GridPoint):Finset GridPoint:=
    (pointFiber n P Q).image (localLabel n)

theorem pointFiber_nonempty (n:ℕ){P:Finset GridPoint}{Q:GridPoint}(hQ:Q∈P.image (coarseLabel n)):
    (pointFiber n P Q).Nonempty:=by
  obtain ⟨p,hp,h⟩:=Finset.mem_image.mp hQ
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩

theorem pointFiber_local_card (n:ℕ)(P:Finset GridPoint)(Q:GridPoint):
    (localPoints n P Q).card=(pointFiber n P Q).card:=by
  unfold localPoints
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  exact localLabel_injective ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he

theorem pointFiber_card_sum (n:ℕ)(P:Finset GridPoint):
    ∑Q∈P.image (coarseLabel n),((pointFiber n P Q).card:ℝ)=P.card:=by
  unfold pointFiber
  exact_mod_cast (Finset.card_eq_sum_card_image (coarseLabel n) P).symm

theorem pointFiber_upper (n:ℕ){t A:ℝ}(hP:pointNC (delta (2*n)) t A P)
    {Q:GridPoint}(hQ:Q∈P.image (coarseLabel n)):
    ((pointFiber n P Q).card:ℝ)≤A*(delta n)^t*P.card:=by
  obtain ⟨p,hp⟩:=pointFiber_nonempty n hQ
  have hsub:pointFiber n P Q⊆P.filter (fun q=>gridDist (delta (2*n)) p q≤delta n):=by
    intro q hq
    obtain ⟨hqP,hqQ⟩:=Finset.mem_filter.mp hq
    have hpQ:coarseLabel n p=Q:=(Finset.mem_filter.mp hp).2
    have hdist: gridDist (delta n) (coarseLabel n p) (coarseLabel n q)=0:=by rw [hpQ,hqQ,gridDist_self]
    refine Finset.mem_filter.mpr ⟨hqP,?_⟩
    have h:=(coarse_gridDist n p q).2
    linarith
  have hd:delta (2*n)≤delta n:=by rw [delta_double]; nlinarith [delta_pos n,delta_le_one n]
  exact (by exact_mod_cast Finset.card_le_card hsub : ((pointFiber n P Q).card:ℝ)≤_).trans (hP p (delta n) hd)

theorem pointFiber_union_count (n:ℕ)(P:Finset GridPoint)(Q:Finset GridPoint):
    ∑T∈Q,((pointFiber n P T).card:ℝ)=((P.filter fun p=>coarseLabel n p∈Q).card:ℝ):=by
  let R:=P.filter fun p=>coarseLabel n p∈Q
  have hmap:∀p∈R,coarseLabel n p∈Q:=fun p hp=>(Finset.mem_filter.mp hp).2
  have h:=Finset.sum_fiberwise_of_maps_to hmap (fun _=> (1:ℝ))
  have hE:∀T∈Q,R.filter (fun p=>coarseLabel n p=T)=pointFiber n P T:=by
    intro T hT; ext p; simp only [R,pointFiber,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hT⟩,h.2⟩⟩
  calc
    _ = ∑T∈Q,∑p∈R.filter (fun p=>coarseLabel n p=T),(1:ℝ):=by
      apply Finset.sum_congr rfl; intro T hT; rw [hE T hT]; simp
    _ = _:=by rw [h]; simp [R]

/-- The actual heavy midpoint squares in (A.7)–(A.8). No global
absolute-cardinality normalization of P is needed. -/
theorem actual_coarse_heavy_points (n:ℕ){t A:ℝ}(ht:0≤t)(hA:1≤A)
    (P:Finset GridPoint)(hP0:P.Nonempty)(hP:pointNC (delta (2*n)) t A P)
    (hbox:∀p∈P,inBox (2*n) p)
    (hCover:((P.image (coarseLabel n)).card:ℝ)≤A*(delta n)^(-t)):
    ∃Q⊆P.image (coarseLabel n), Q.Nonempty ∧
      (delta n)^(-t)/(2*A)≤Q.card ∧
      pointNC (delta n) t (4*A^3*3^t) Q ∧
      ∀q∈Q,(delta n)^t*P.card/(2*A)≤(pointFiber n P q).card ∧
        ((pointFiber n P q).card:ℝ)≤A*(delta n)^t*P.card ∧
        pointNC (delta n) t (2*A^2*2^t) (localPoints n P q):=by
  let D:=delta n
  let C:=P.image (coarseLabel n)
  have hC:C.Nonempty:=hP0.image _
  have hCp:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
  have hPp:0<(P.card:ℝ):=by exact_mod_cast hP0.card_pos
  have hAp:0<A:=by linarith
  have hDp:0<D:=delta_pos n
  have hDt:0<D^t:=Real.rpow_pos_of_pos hDp _
  let Q:=C.filter (fun q=>(P.card:ℝ)/(2*C.card)≤(pointFiber n P q).card)
  let R:=C.filter (fun q=>¬(P.card:ℝ)/(2*C.card)≤(pointFiber n P q).card)
  have hpartition:∑q∈Q,((pointFiber n P q).card:ℝ)+∑q∈R,((pointFiber n P q).card:ℝ)=P.card:=by
    rw [show (∑q∈Q,((pointFiber n P q).card:ℝ))+(∑q∈R,((pointFiber n P q).card:ℝ))=∑q∈C,((pointFiber n P q).card:ℝ) by
      exact Finset.sum_filter_add_sum_filter_not C (fun q=>(P.card:ℝ)/(2*C.card)≤(pointFiber n P q).card) _]
    exact pointFiber_card_sum n P
  have hR:∑q∈R,((pointFiber n P q).card:ℝ)≤(P.card:ℝ)/2:=by
    calc
      _ ≤ ∑q∈R,(P.card:ℝ)/(2*C.card):=Finset.sum_le_sum fun q hq=>(lt_of_not_ge (Finset.mem_filter.mp hq).2).le
      _ = (R.card:ℝ)*((P.card:ℝ)/(2*C.card)):=by simp [nsmul_eq_mul]
      _ ≤ (C.card:ℝ)*((P.card:ℝ)/(2*C.card)):=mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = _:=by field_simp
  have hQmass:(P.card:ℝ)/2≤∑q∈Q,((pointFiber n P q).card:ℝ):=by linarith
  have hQup:∑q∈Q,((pointFiber n P q).card:ℝ)≤(Q.card:ℝ)*(A*D^t*P.card):=by
    calc
      _ ≤ ∑q∈Q,A*D^t*P.card:=Finset.sum_le_sum fun q hq=>pointFiber_upper n hP (Finset.mem_filter.mp hq).1
      _ = _:=by simp [nsmul_eq_mul]
  have hQlb:D^(-t)/(2*A)≤Q.card:=by
    rw [Real.rpow_neg hDp.le,inv_eq_one_div,div_div]
    -- explicit positive cancellation
    have hh:(1:ℝ)≤(Q.card:ℝ)*(2*A*D^t):=by
      apply (mul_le_mul_iff_right₀ hPp).mp
      nlinarith [hQmass.trans hQup]
    apply (div_le_iff₀ (by positivity : 0<D^t*(2*A))).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  have hQp:0<(Q.card:ℝ):=lt_of_lt_of_le (by positivity [hDp]) hQlb
  have hQ0:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hQp)
  have hFib:∀q∈Q,D^t*P.card/(2*A)≤(pointFiber n P q).card:=by
    intro q hq
    have hh: (P.card:ℝ)/(2*C.card)≤(pointFiber n P q).card:=(Finset.mem_filter.mp hq).2
    apply (le_trans _ hh)
    have hCpow:(C.card:ℝ)*D^t≤A:=by
      rw [Real.rpow_neg hDp.le] at hCover
      exact (le_div_iff₀ hDt).1 (by simpa [div_eq_mul_inv] using hCover)
    apply (le_div_iff₀ (by positivity : 0<2*(C.card:ℝ))).2
    -- rearrange without canceling any unknown sign
    calc
      (D^t*P.card/(2*A))*(2*C.card)=(P.card:ℝ)*((C.card:ℝ)*D^t/A):=by field_simp <;> ring
      _ ≤ (P.card:ℝ)*1:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hAp).2 (by simpa using hCpow)) hPp.le
      _ = _:=by ring
  refine ⟨Q,Finset.filter_subset _ _,hQ0,hQlb,?_,?_⟩
  · intro u r hr
    let S:=Q.filter (fun q=>gridDist D u q≤r)
    have hrp:0<r:=hDp.trans_le hr
    have hNCabs:(S.card:ℝ)≤2*A^2*3^t*D^(-t)*r^t:=by
      by_cases hS:S.Nonempty
      · obtain ⟨q0,hq0⟩:=hS
        obtain ⟨p0,hp0⟩:=pointFiber_nonempty n (Finset.mem_filter.mp (Finset.mem_filter.mp hq0).1).1
        let R':=P.filter fun p=>coarseLabel n p∈S
        have hRsub:R'⊆P.filter (fun p=>gridDist (delta (2*n)) p0 p≤3*r):=by
          intro p hp
          obtain ⟨hpP,hpC⟩:=Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpP,?_⟩
          have hcoarse:=gridDist_triangle D q0 u (coarseLabel n p)
          rw [gridDist_symm D q0 u] at hcoarse
          have hdist: gridDist D q0 (coarseLabel n p)≤2*r:=by linarith [(Finset.mem_filter.mp hq0).2,(Finset.mem_filter.mp hpC).2]
          have h:= (coarse_gridDist n p0 p).2
          rw [(Finset.mem_filter.mp hp0).2] at h
          linarith
        have hd':delta (2*n)≤3*r:=by rw [delta_double]; nlinarith [delta_le_one n,delta_pos n]
        have hc:(R'.card:ℝ)≤A*(3*r)^t*P.card:=
          (by exact_mod_cast Finset.card_le_card hRsub : (R'.card:ℝ)≤_).trans (hP p0 _ hd')
        have hsum:(S.card:ℝ)*(D^t*P.card/(2*A))≤(R'.card:ℝ):=by
          rw [←pointFiber_union_count n P S]
          simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=S)
            (f:=fun _=>D^t*P.card/(2*A)) (g:=fun q=>((pointFiber n P q).card:ℝ))
            (fun q hq=>hFib q (Finset.mem_filter.mp hq).1)
        rw [Real.rpow_neg hDp.le]
        have he:0<D^t*P.card/(2*A):=by positivity
        apply (mul_le_mul_iff_left₀ he).mp
        calc
          _ ≤ A*(3*r)^t*P.card:=hsum.trans hc
          _ = _:=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hrp.le]; field_simp <;> ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero]; positivity
    change (S.card:ℝ)≤4*A^3*3^t*r^t*Q.card
    have hh:D^(-t)≤(Q.card:ℝ)*(2*A):=(div_le_iff₀ (by positivity)).1 hQlb
    calc
      _ ≤ 2*A^2*3^t*D^(-t)*r^t:=hNCabs
      _ ≤ 2*A^2*3^t*((Q.card:ℝ)*(2*A))*r^t:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
      _ = _:=by ring
  · intro q hq
    have hqC: q∈C:=(Finset.mem_filter.mp hq).1
    refine ⟨hFib q hq,pointFiber_upper n hP hqC,?_⟩
    intro u r hr
    let S:=(localPoints n P q).filter (fun x=>gridDist D u x≤r)
    let R':=(pointFiber n P q).filter (fun p=>gridDist D u (localLabel n p)≤r)
    have hrp:0<r:=hDp.trans_le hr
    have hImage:R'.image (localLabel n)=S:=by
      ext x; simp only [Finset.mem_image,Finset.mem_filter,localPoints,R',S]
      constructor
      · rintro ⟨p,⟨hp,hh⟩,rfl⟩; exact ⟨⟨p,hp,rfl⟩,hh⟩
      · rintro ⟨⟨p,hp,rfl⟩,hh⟩; exact ⟨p,⟨hp,hh⟩,rfl⟩
    have hcard:S.card=R'.card:=by
      rw [←hImage]
      exact Finset.card_image_of_injOn (fun p hp p' hp' he=>localLabel_injective
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2.symm) he)
    change (S.card:ℝ)≤2*A^2*2^t*r^t*(localPoints n P q).card
    rw [hcard,pointFiber_local_card]
    by_cases hR:R'.Nonempty
    · obtain ⟨p,hp⟩:=hR
      have hpQ:=Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hsub:R'⊆P.filter (fun p' => gridDist (delta (2*n)) p p'≤2*D*r):=by
        intro p' hp'
        have hp'Q:=Finset.mem_filter.mp (Finset.mem_filter.mp hp').1
        refine Finset.mem_filter.mpr ⟨hp'Q.1,?_⟩
        rw [local_gridDist_same_coarse n (hpQ.2.trans hp'Q.2.symm)]
        have hh:=gridDist_triangle D (localLabel n p) u (localLabel n p')
        rw [gridDist_symm D (localLabel n p) u] at hh
        nlinarith [mul_le_mul_of_nonneg_left (show gridDist D (localLabel n p) (localLabel n p')≤2*r by linarith [(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hp').2]) hDp.le]
      have hd':delta (2*n)≤2*D*r:=by rw [delta_double]; nlinarith
      have hh:(R'.card:ℝ)≤A*(2*D*r)^t*P.card:=
        (by exact_mod_cast Finset.card_le_card hsub : (R'.card:ℝ)≤_).trans (hP p _ hd')
      have hc:D^t*P.card≤(pointFiber n P q).card*(2*A):=(div_le_iff₀ (by positivity)).1 (hFib q hq)
      rw [Real.mul_rpow (by positivity : 0≤2*D) hrp.le,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hDp.le] at hh
      calc
        _ ≤ A*2^t*r^t*(D^t*P.card):=by linarith
        _ ≤ A*2^t*r^t*((pointFiber n P q).card*(2*A)):=mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _:=by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR,Finset.card_empty,Nat.cast_zero]; positivity

end
end R532.OS29
