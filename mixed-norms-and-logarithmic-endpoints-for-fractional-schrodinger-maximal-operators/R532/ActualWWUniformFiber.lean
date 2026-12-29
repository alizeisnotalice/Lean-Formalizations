module
public import Mathlib

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Finite weighted pigeonhole, with the actual multiplicities. -/
theorem ww_weighted_pigeonhole {X:Type*}[DecidableEq X](S:Finset X)(hS:S.Nonempty)(w:X→ℕ):
    ∃a∈S,(∑ x∈S,w x)≤S.card*w a:=by
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image S w hS
  refine ⟨a,ha,?_⟩
  calc
    _≤∑ _x∈S,w a:=Finset.sum_le_sum hmax
    _=_:=by simp

/-- Exact uniform fiber refinement. Unlike merely assuming a uniform
tree, this chooses actual elements, acts on every fiber and loses only
one logarithmic factor in the maximum local branching degree. -/
theorem ww_uniform_fiber {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (S:Finset X)(f:X→Y)(M:ℕ)
    (hM:∀y∈S.image f,(S.filter (fun x=>f x=y)).card≤M):
    ∃T⊆S,∃b:ℕ,0<b ∧
      S.card≤2*(Nat.log 2 M+1)*T.card ∧
      ∀y∈T.image f,(T.filter (fun x=>f x=y)).card=b:=by
  let U:=S.image f
  let n(y:Y):ℕ:=(S.filter (fun x=>f x=y)).card
  let K:=Nat.log 2 M+1
  let g(y:Y):ℕ:=Nat.log 2 (n y)
  have hg:∀y∈U,g y∈Finset.range K:=by
    intro y hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hM y hy)))
  let w(k:ℕ):ℕ:=∑ y∈U.filter (fun y=>g y=k),n y
  have hSum:S.card=∑ k∈Finset.range K,w k:=by
    calc
      _=∑ y∈U,n y:=Finset.card_eq_sum_card_image f S
      _=∑ k∈Finset.range K,w k:=(Finset.sum_fiberwise_of_maps_to hg n).symm
  have hK:(Finset.range K).Nonempty:=Finset.nonempty_range_iff.mpr (by unfold K;omega)
  obtain ⟨k,hk,hMass⟩:=ww_weighted_pigeonhole (Finset.range K) hK w
  let V:=U.filter (fun y=>g y=k)
  let b:=2^k
  have hb:0<b:=by unfold b;positivity
  have hRange(y:Y)(hy:y∈V):b≤n y∧n y<2*b:=by
    obtain ⟨hyU,hyG⟩:=Finset.mem_filter.mp hy
    obtain ⟨x,hx,hfx⟩:=Finset.mem_image.mp hyU
    have hn:0<n y:=Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hfx⟩⟩
    have h₁:=Nat.pow_log_le_self 2 hn.ne'
    have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (n y)
    change Nat.log 2 (n y)=k at hyG
    rw [hyG] at h₁ h₂
    exact ⟨h₁,by simpa [b,pow_succ,Nat.mul_comm] using h₂⟩
  let p(y:Y):Finset X:=if hy:y∈V then (Finset.exists_subset_card_eq (hRange y hy).1).choose else ∅
  have hp(y:Y)(hy:y∈V):p y⊆S.filter (fun x=>f x=y)∧(p y).card=b:=by
    unfold p;rw [dif_pos hy]
    exact (Finset.exists_subset_card_eq (hRange y hy).1).choose_spec
  let T:=V.biUnion p
  have hT:T⊆S:=by
    intro x hx
    obtain ⟨y,hy,hxy⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hp y hy).1 hxy)).1
  have hDisj: (↑V:Set Y).PairwiseDisjoint p:=by
    intro y hy z hz hn
    change Disjoint (p y) (p z)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hn ((Finset.mem_filter.mp ((hp y hy).1 hx)).2.symm.trans
      (Finset.mem_filter.mp ((hp z hz).1 hx')).2)
  have hCard:T.card=V.card*b:=by
    unfold T
    rw [Finset.card_biUnion hDisj]
    exact Finset.sum_const_nat (fun y hy=>(hp y hy).2)
  refine ⟨T,hT,b,hb,?_,?_⟩
  · have hW:w k≤2*T.card:=by
      change (∑ y∈V,n y)≤2*T.card
      rw [hCard]
      calc
        _≤∑ y∈V,2*b:=Finset.sum_le_sum (fun y hy=>(hRange y hy).2.le)
        _=_:=by simp [Nat.mul_assoc,Nat.mul_left_comm]
    rw [←hSum,Finset.card_range] at hMass
    exact hMass.trans (by have H:=Nat.mul_le_mul_left K hW;simpa [K,Nat.mul_assoc,Nat.mul_left_comm] using H)
  · intro y hy
    obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
    obtain ⟨y',hy',hxy'⟩:=Finset.mem_biUnion.mp hx
    have he:y'=y:=((Finset.mem_filter.mp ((hp y' hy').1 hxy')).2).symm.trans hxy
    have hyV:y∈V:=he ▸ hy'
    have hEq:T.filter (fun x=>f x=y)=p y:=by
      ext u
      constructor
      · intro hu
        obtain ⟨huT,huy⟩:=Finset.mem_filter.mp hu
        obtain ⟨z,hz,huZ⟩:=Finset.mem_biUnion.mp huT
        have he:z=y:=((Finset.mem_filter.mp ((hp z hz).1 huZ)).2).symm.trans huy
        exact he ▸ huZ
      · intro hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y,hyV,hu⟩,
          (Finset.mem_filter.mp ((hp y hyV).1 hu)).2⟩
    exact hEq ▸ (hp y hyV).2

end
end R532
