module
public import R532.ActualRWBallDensity

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubeRow (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(p:ℤ×ℤ):Finset (ℤ×ℤ):=
  (R.filter (fun x=>x.1=p)).image Prod.snd

theorem rwTubeRow_card (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(p:ℤ×ℤ):
    (rwTubeRow R p).card=(R.filter (fun x=>x.1=p)).card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

theorem rwUniform_point_degree_trim (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P:Finset (ℤ×ℤ))(M B:ℕ)
    (hR:∀x∈R,x.1∈P)
    (hDegree:∀p∈P,M≤(R.filter (fun x=>x.1=p)).card∧
      (R.filter (fun x=>x.1=p)).card≤B*M):
    ∃R'⊆R,(∀p∈P,(R'.filter (fun x=>x.1=p)).card=M)∧R.card≤B*R'.card:=by
  let V(p:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=if hp:p∈P then
    (Finset.exists_subset_card_eq (hDegree p hp).1).choose else ∅
  have hV(p:ℤ×ℤ)(hp:p∈P):V p⊆R.filter (fun x=>x.1=p)∧(V p).card=M:=by
    unfold V
    rw [dif_pos hp]
    exact (Finset.exists_subset_card_eq (hDegree p hp).1).choose_spec
  let R':=P.biUnion V
  have hSub:R'⊆R:=by
    intro x hx
    obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hV p hp).1 hxp)).1
  have hF(p:ℤ×ℤ)(hp:p∈P):R'.filter (fun x=>x.1=p)=V p:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR,hxp⟩:=Finset.mem_filter.mp hx
      obtain ⟨q,hq,hxq⟩:=Finset.mem_biUnion.mp hxR
      have he:q=p:=((Finset.mem_filter.mp ((hV q hq).1 hxq)).2.symm.trans hxp)
      exact he ▸ hxq
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hx⟩,
        (Finset.mem_filter.mp ((hV p hp).1 hx)).2⟩
  have hDeg:∀p∈P,(R'.filter (fun x=>x.1=p)).card=M:=fun p hp=>hF p hp ▸ (hV p hp).2
  have hMap:(↑R:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:=hR
  have hMap':(↑R':Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:=fun x hx=>hR x (hSub hx)
  refine ⟨R',hSub,hDeg,?_⟩
  have hCard:R'.card=P.card*M:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap']
    exact Finset.sum_const_nat hDeg
  rw [Finset.card_eq_sum_card_fiberwise hMap,hCard]
  calc
    _≤∑p∈P,B*M:=Finset.sum_le_sum (fun p hp=>(hDegree p hp).2)
    _=_:=by simp [Nat.mul_assoc,Nat.mul_left_comm]

theorem rwTubeRow_parent_count_le (R R':Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR':R'⊆R)
    (p q:ℤ×ℤ)(S:ℕ):
    (R'.filter (fun x=>x.1=p∧rwParent S x.2=q)).card≤
      ((rwTubeRow R p).filter (fun z=>rwParent S z=q)).card:=by
  let V:=R'.filter (fun x=>x.1=p∧rwParent S x.2=q)
  have hCard:(V.image Prod.snd).card=V.card:=by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm) he
  have hSub:V.image Prod.snd⊆(rwTubeRow R p).filter (fun z=>rwParent S z=q):=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hxR,hxp,hxq⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hR' hxR,hxp⟩),hxq⟩
  exact hCard ▸ Finset.card_le_card hSub

/-- From the original bounded-degree nice configuration and actual
Euclidean ball-covering density, trim each incident row to the common
given lower degree M. No artificial point/tube selections are assumed.
The resulting exact configuration has constant 4BC and retains the
entire original point set and at least a 1/B fraction of its
restricted incidence relation. -/
theorem rwBallNice_to_exact {δ s t C:ℝ}(hδ:0<δ)(hs0:0 ≤ s)(hs2:s ≤ 2)
    (ht0:0 ≤ t)(ht2:t ≤ 2)(hC:1≤C)
    (P:Finset (ℤ×ℤ))(hPne:P.Nonempty)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(M B:ℕ)
    (hM:0<M)(hB:1≤B)
    (hPoints:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2)
    (hSlope:∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hDegree:∀p∈P,M≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤B*M)
    (hPG:rwBallDensity P δ t C)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) δ s C):
    ∃D:RWNiceData δ s t (4*C*B),D.P=P∧D.R⊆R∧D.M=M∧R.card≤B*D.R.card:=by
  have hB':1≤(B:ℝ):=by exact_mod_cast hB
  have hC0:0≤C:=zero_le_one.trans hC
  have hDeg(p:ℤ×ℤ)(hp:p∈P):M≤(R.filter (fun x=>x.1=p)).card∧
      (R.filter (fun x=>x.1=p)).card≤B*M:=by simpa only [rwTubeRow_card] using hDegree p hp
  obtain ⟨R',hR',hDegree',hLoss⟩:=rwUniform_point_degree_trim R P M B (fun x hx=>(hInc x hx).1) hDeg
  let D:RWNiceData δ s t (4*C*B):=
    { P:=P, R:=R', M:=M, P_nonempty:=hPne, M_pos:=hM, points_unit:=hPoints,
      incidence:=fun x hx=>hInc x (hR' hx), slope:=fun t ht=>hSlope t (Finset.image_subset_image hR' ht),
      degree:=hDegree',
      pointGrowth:=by
        intro S hS hWidth q
        have H:=rwBallDensity_to_parent hδ ht0 ht2 hC P hPG hS hWidth q
        exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by have HH:=mul_le_mul_of_nonneg_left hB' (show 0≤4*C by positivity);simpa only [mul_one] using HH)
          (Real.rpow_nonneg (by positivity) _)) (Nat.cast_nonneg _)),
      tubeGrowth:=by
        intro p hp S hS hWidth q
        have H:( (R'.filter (fun x=>x.1=p∧rwParent S x.2=q)).card:ℝ)≤
          ((rwTubeRow R p).filter (fun z=>rwParent S z=q)).card:=by
          exact_mod_cast rwTubeRow_parent_count_le R R' hR' p q S
        have H₂:=rwBallDensity_to_parent hδ hs0 hs2 hC (rwTubeRow R p) (hTG p hp) hS hWidth q
        have hM':((rwTubeRow R p).card:ℝ)≤(B:ℝ)*M:=by exact_mod_cast (hDegree p hp).2
        exact H.trans (H₂.trans ((mul_le_mul_of_nonneg_left hM' (by positivity)).trans_eq (by ring))) }
  exact ⟨D,rfl,hR',rfl,hLoss⟩

end
end R532
