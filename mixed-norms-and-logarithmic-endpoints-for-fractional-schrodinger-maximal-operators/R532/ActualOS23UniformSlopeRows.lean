module
public import R532.OS29.ScaleProduct

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- True uniform refinement of the fibres of a single finite row. -/
theorem os23_uniform_fibres {α β:Type*} [DecidableEq α] [DecidableEq β]
    (R:Finset α)(f:α→β)(J:ℕ)(hR:R.Nonempty)(hRcard:R.card≤2^J):
    ∃ S⊆R, S.Nonempty ∧ R.card≤2*(J+1)*S.card ∧
      ∃ H:ℕ,0<H ∧ ∀ y∈S.image f,(S.filter (fun x=>f x=y)).card=H:=by
  let I:=R.image f
  let w:=fun y=>(R.filter (fun x=>f x=y)).card
  have hSum:∑y∈I,w y=R.card:=(Finset.card_eq_sum_card_image f R).symm
  obtain ⟨V,hVI,H,hH,hV,hMass,hRange⟩:=weighted_bucket I w J
    (fun _ _=>(Finset.card_filter_le _ _).trans hRcard) (hSum.symm ▸ hR.card_pos)
  have hTrim:∀y:β,∃ F:Finset α,∀hy:y∈V,F⊆R.filter (fun x=>f x=y) ∧ F.card=H:=by
    intro y
    by_cases hy:y∈V
    · obtain ⟨F,hF,hFc⟩:=Finset.exists_subset_card_eq (hRange y hy).1
      exact ⟨F,fun _=>⟨hF,hFc⟩⟩
    · exact ⟨∅,fun h=>False.elim (hy h)⟩
  choose F hF using hTrim
  let S:=V.biUnion F
  have hSub:S⊆R:=by
    intro x hx
    obtain ⟨y,hy,hx⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hF y hy).1 hx)).1
  have hFnon:∀y∈V,(F y).Nonempty:=fun y hy=>Finset.card_pos.mp (by rw [(hF y hy).2];exact hH)
  have hImage:S.image f=V:=by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨z,hz,hxz⟩:=Finset.mem_biUnion.mp hx
      rwa [(Finset.mem_filter.mp ((hF z hz).1 hxz)).2]
    · intro hy
      obtain ⟨x,hx⟩:=hFnon y hy
      exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨y,hy,hx⟩,(Finset.mem_filter.mp ((hF y hy).1 hx)).2⟩
  have hFiber:∀y∈V,S.filter (fun x=>f x=y)=F y:=by
    intro y hy; ext x
    constructor
    · intro hx
      obtain ⟨hx,hxy⟩:=Finset.mem_filter.mp hx
      obtain ⟨z,hz,hxz⟩:=Finset.mem_biUnion.mp hx
      have hz':f x=z:=(Finset.mem_filter.mp ((hF z hz).1 hxz)).2
      rwa [←hz',hxy] at hxz
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y,hy,hx⟩,(Finset.mem_filter.mp ((hF y hy).1 hx)).2⟩
  have hSc:S.card=V.card*H:=by
    rw [Finset.card_eq_sum_card_image f S,hImage]
    calc
      _ = ∑_y∈V,H:=Finset.sum_congr rfl fun y hy=>by rw [hFiber y hy,(hF y hy).2]
      _ = _:=by simp
  have hBound:∑y∈V,w y≤2*S.card:=by
    calc
      _ ≤ ∑_y∈V,2*H:=Finset.sum_le_sum fun y hy=>(hRange y hy).2.le
      _ = _:=by simp [hSc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have hMass':R.card≤(J+1)*(∑y∈V,w y):=by rw [←hSum];exact_mod_cast hMass
  refine ⟨S,hSub,Finset.card_pos.mp (by rw [hSc];exact Nat.mul_pos hV.card_pos hH),?_,H,hH,?_⟩
  · exact hMass'.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (J+1) hBound)
  · intro y hy
    rw [hImage] at hy
    rw [hFiber y hy,(hF y hy).2]

end
end R532.OS29
