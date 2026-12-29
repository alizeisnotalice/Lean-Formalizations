module
public import R532.OS29.WeightedBuckets

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem coarse_slope_bound (n:ℕ){T:TubeLabel}(hT:|gridX (delta (2*n)) T|≤1):
    |gridX (delta n) (coarseLabel n T)|≤1:=by
  have hB:=gridBase_pos n
  have hD:=delta_pos n
  have hD' :=delta_pos (2*n)
  have hmul:=delta_mul_base (2*n)
  have hlo:-(gridBase (2*n))≤T.1:=by
    have hh:-(gridBase (2*n):ℝ)≤(T.1:ℝ):=by
      apply (mul_le_mul_iff_right₀ hD').mp
      have ha:-(1:ℝ)≤gridX (delta (2*n)) T:=(abs_le.mp hT).1
      unfold gridX at ha
      linarith
    exact_mod_cast hh
  have hlo':-(gridBase n)≤T.1/gridBase n:=by
    apply (Int.le_ediv_iff_mul_le hB).2
    rw [neg_mul,←gridBase_double]; exact hlo
  have hu: gridX (delta n) (coarseLabel n T)≤1:=by
    have h:=(coarse_offsets n T).1
    linarith [(abs_le.mp hT).2]
  apply abs_le.mpr
  refine ⟨?_,hu⟩
  have hc:-(gridBase n:ℝ)≤((T.1/gridBase n:ℤ):ℝ):=by exact_mod_cast hlo'
  have hm:=mul_le_mul_of_nonneg_left hc hD.le
  change -1≤delta n*((T.1/gridBase n:ℤ):ℝ)
  linarith [delta_mul_base n]

/-- A real δ-incidence always induces a coarse incidence with fixed
enlargement C+4, including both coordinate roundings. -/
theorem coarse_incidence (n:ℕ){C:ℝ}(hC:0≤C){p:GridPoint}{T:TubeLabel}
    (hp:inBox (2*n) p)(hT:|gridX (delta (2*n)) T|≤1)(hinc:incidence (delta (2*n)) C p T):
    incidence (delta n) (C+4) (coarseLabel n p) (coarseLabel n T):=by
  let d:=delta (2*n); let D:=delta n
  let x:=gridX d p; let y:=gridY d p; let a:=gridX d T; let b:=gridY d T
  let X:=gridX D (coarseLabel n p); let Y:=gridY D (coarseLabel n p)
  let A:=gridX D (coarseLabel n T); let B:=gridY D (coarseLabel n T)
  have hxy:=coarse_offsets n p
  have hab:=coarse_offsets n T
  change 0≤x-X ∧ x-X<D ∧ 0≤y-Y ∧ y-Y<D at hxy
  change 0≤a-A ∧ a-A<D ∧ 0≤b-B ∧ b-B<D at hab
  have hA:|A|≤1:=coarse_slope_bound n hT
  have hy:0≤y ∧ y≤1:=⟨(box_coordinates hp).2.2.1,(box_coordinates hp).2.2.2.le⟩
  have hdD:d≤D:=by dsimp [d,D]; rw [delta_double]; nlinarith [delta_pos n,delta_le_one n]
  have hdiff:|A*Y+B-X-(a*y+b-x)|≤4*D:=by
    rw [show A*Y+B-X-(a*y+b-x)=A*(Y-y)+(A-a)*y+(B-b)+(x-X) by ring]
    have h1:|A*(Y-y)|≤D:=by rw [abs_mul,abs_sub_comm Y y,abs_of_nonneg hxy.2.2.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hA) hxy.2.2.1]
    have h2:|(A-a)*y|≤D:=by rw [abs_mul,abs_sub_comm A a,abs_of_nonneg hab.1,abs_of_nonneg hy.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) hab.1]
    have h3:|B-b|≤D:=by rw [abs_sub_comm B b,abs_of_nonneg hab.2.2.1]; exact hab.2.2.2.le
    have h4:|x-X|≤D:=by rw [abs_of_nonneg hxy.1]; exact hxy.2.1.le
    linarith [abs_add_le (A*(Y-y)+(A-a)*y+(B-b)) (x-X),
      abs_add_le (A*(Y-y)+(A-a)*y) (B-b),abs_add_le (A*(Y-y)) ((A-a)*y)]
  change |A*Y+B-X|≤(C+4)*D
  change |a*y+b-x|≤C*d at hinc
  have h:=abs_sub_le (A*Y+B-X) (a*y+b-x) 0
  simp only [sub_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left hdD hC]

def coarseWeight (n:ℕ)(P:Finset GridPoint)(Q:GridPoint)(rows:GridPoint→Finset TubeLabel)(T:TubeLabel):ℕ:=
    ∑p∈pointFiber n P Q,((rows p).filter fun t=>coarseLabel n t=T).card

theorem coarseWeight_sum (n:ℕ)(P:Finset GridPoint)(Q:GridPoint)
    (U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(R:TubeLabel→Prop):
    ∑T∈(U.image (coarseLabel n)).filter R,(coarseWeight n P Q rows T:ℝ)=
      ∑p∈pointFiber n P Q,(((rows p).filter fun t=>R (coarseLabel n t)).card:ℝ):=by
  unfold coarseWeight
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  let S:=(rows p).image (coarseLabel n)
  have hs:S.filter R⊆(U.image (coarseLabel n)).filter R:=by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.image_subset_image (hsub p (Finset.mem_filter.mp hp).1)
      (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
  have hzero:∀T∈(U.image (coarseLabel n)).filter R,T∉S.filter R→
      (((rows p).filter fun t=>coarseLabel n t=T).card:ℝ)=0:=by
    intro T hT hn
    have hem:(rows p).filter (fun t=>coarseLabel n t=T)=∅:=by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨t,ht⟩
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩,
        (Finset.mem_filter.mp hT).2⟩)
    simp [hem]
  rw [←Finset.sum_subset hs hzero]
  convert weighted_image_count (rows p) (coarseLabel n) R using 1
  apply Finset.sum_congr
  · ext T; simp [S]
  · intro T hT; congr 2; ext t; simp

theorem coarseWeight_total (n:ℕ)(P:Finset GridPoint)(Q:GridPoint)
    (U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)(hsub:∀p∈P,rows p⊆U):
    ∑T∈U.image (coarseLabel n),(coarseWeight n P Q rows T:ℝ)=
      ∑p∈pointFiber n P Q,((rows p).card:ℝ):=by
  simpa using coarseWeight_sum n P Q U rows hsub (fun _=>True)

theorem coarseWeight_positive_witness (n:ℕ)(P:Finset GridPoint)(Q:GridPoint)(rows:GridPoint→Finset TubeLabel)
    {T:TubeLabel}(h:0<coarseWeight n P Q rows T):
    ∃p∈pointFiber n P Q,∃t∈rows p,coarseLabel n t=T:=by
  unfold coarseWeight at h
  obtain ⟨p,hp,hp'⟩:=Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨t,ht⟩:=Finset.card_ne_zero.mp hp'
  exact ⟨p,hp,t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩

theorem coarseWeight_slopeNC (n:ℕ){s A:ℝ}(hs:0≤s)(hA:0≤A)
    (P:Finset GridPoint)(Q:GridPoint)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta (2*n)) s A (rows p))
    {u r:ℝ}(hr:delta n≤r):
    ∑T∈(U.image (coarseLabel n)).filter (fun T=>|gridX (delta n) T-u|≤r),(coarseWeight n P Q rows T:ℝ)
      ≤ A*2^s*r^s*(∑T∈U.image (coarseLabel n),(coarseWeight n P Q rows T:ℝ)):=by
  have hrp:0<r:=(delta_pos n).trans_le hr
  rw [coarseWeight_sum n P Q U rows hsub,coarseWeight_total n P Q U rows hsub,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpP: p∈P:=(Finset.mem_filter.mp hp).1
  have hlocal:(rows p).filter (fun t=>|gridX (delta n) (coarseLabel n t)-u|≤r)
    ⊆ (rows p).filter (fun t=>|gridX (delta (2*n)) t-u|≤2*r):=by
    intro T hT
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1,?_⟩
    have h:=abs_sub_le (gridX (delta (2*n)) T) (gridX (delta n) (coarseLabel n T)) u
    rw [abs_of_nonneg (coarse_offsets n T).1] at h
    linarith [(coarse_offsets n T).2.1,(Finset.mem_filter.mp hT).2]
  have hd:delta (2*n)≤2*r:=by rw [delta_double]; nlinarith [delta_le_one n,delta_pos n]
  have hh:=hNC p hpP u (2*r) hd
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hrp.le] at hh
  have hc:((((rows p).filter fun t=>|gridX (delta n) (coarseLabel n t)-u|≤r).card:ℝ))≤
      (((rows p).filter fun t=>|gridX (delta (2*n)) t-u|≤2*r).card:ℝ):=by
    exact_mod_cast Finset.card_le_card hlocal
  exact hc.trans (by simpa [mul_assoc] using hh)

end
end R532.OS29
