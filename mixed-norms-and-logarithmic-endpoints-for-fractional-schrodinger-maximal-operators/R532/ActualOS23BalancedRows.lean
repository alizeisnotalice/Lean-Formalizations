module
public import R532.ActualOS23UniformSlopeRows

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem os23_trim_uniform {α β:Type*} [DecidableEq α] [DecidableEq β]
    (R:Finset α)(f:α→β)(H N:ℕ)(hH:0<H)(hN:N≤(R.image f).card)
    (hF:∀y∈R.image f,H≤(R.filter fun x=>f x=y).card):
    ∃ S⊆R,(S.image f).card=N ∧ S.card=H*N ∧
      ∀y∈S.image f,(S.filter fun x=>f x=y).card=H:=by
  obtain ⟨V,hV,hVN⟩:=Finset.exists_subset_card_eq hN
  have hTrim:∀y:β,∃ F:Finset α,∀hy:y∈V,F⊆R.filter (fun x=>f x=y) ∧ F.card=H:=by
    intro y
    by_cases hy:y∈V
    · obtain ⟨F,hFs,hFc⟩:=Finset.exists_subset_card_eq (hF y (hV hy))
      exact ⟨F,fun _=>⟨hFs,hFc⟩⟩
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
  have hFc:∀y∈S.image f,(S.filter fun x=>f x=y).card=H:=by
    intro y hy
    rw [hImage] at hy
    rw [hFiber y hy,(hF y hy).2]
  refine ⟨S,hSub,by rw [hImage,hVN],?_,hFc⟩
  rw [Finset.card_eq_sum_card_image f S]
  calc
    _ = ∑_y∈S.image f,H:=Finset.sum_congr rfl hFc
    _ = _:=by simp [hImage,hVN,Nat.mul_comm]

/-- Uniform point rows with common ancestor count and exact common
multiplicity. The row and point losses are each polynomial in log cardinality. -/
theorem os23_balance_rows {α β κ:Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (Q:Finset κ)(hQ:Q.Nonempty)(R:κ→Finset α)(f:α→β)(J M:ℕ)(hM:0<M)
    (hRows:∀q∈Q,(R q).card=M)(hMJ:M≤2^J):
    ∃ Q'⊆Q,Q'.Nonempty ∧ (Q.card:ℝ)≤(J+1:ℝ)^2*Q'.card ∧
    ∃ S:κ→Finset α,∃ H N:ℕ,0<H ∧ 0<N ∧
      M≤8*(J+1)*(H*N) ∧ ∀ q∈Q',S q⊆R q ∧
        (S q).card=H*N ∧ ((S q).image f).card=N ∧
        ∀y∈(S q).image f,((S q).filter fun x=>f x=y).card=H:=by
  have hRef:∀q:κ,∃U:Finset α,∃h:ℕ,∀hq:q∈Q,U⊆R q ∧ U.Nonempty ∧
      M≤2*(J+1)*U.card ∧ 0<h ∧ ∀y∈U.image f,(U.filter fun x=>f x=y).card=h:=by
    intro q; by_cases hq:q∈Q
    · obtain ⟨U,hU,hUp,hUm,h,hp,hf⟩:=os23_uniform_fibres (R q) f J
        (Finset.card_pos.mp (by rw [hRows q hq];exact hM)) (by rwa [hRows q hq])
      exact ⟨U,h,fun _=>⟨hU,hUp,by rwa [hRows q hq] at hUm,hp,hf⟩⟩
    · exact ⟨∅,0,fun h=>False.elim (hq h)⟩
  choose U h hU using hRef
  have hC:∀q∈Q,(U q).card≤M:=fun q hq=>by rw [←hRows q hq];exact Finset.card_le_card (hU q hq).1
  have hHBound:∀q∈Q,0<h q∧h q≤2^J:=by
    intro q hq
    obtain ⟨y,hy⟩:=(hU q hq).2.1.image f
    exact ⟨(hU q hq).2.2.2.1,by rw [←(hU q hq).2.2.2.2 y hy];exact (Finset.card_filter_le _ _).trans ((hC q hq).trans hMJ)⟩
  obtain ⟨Q₁,hQ₁,hQ₁p,hQ₁c,H,hHp,hHb⟩:=uniform_cardinality_bucket Q hQ h J hHBound
  obtain ⟨Q',hQ',hQ'p,hQ'c,N,hNp,hNb⟩:=uniform_cardinality_bucket Q₁ hQ₁p
    (fun q=>((U q).image f).card) J (fun q hq=>⟨((hU q (hQ₁ hq)).2.1.image f).card_pos,
      Finset.card_image_le.trans ((hC q (hQ₁ hq)).trans hMJ)⟩)
  have hSub:=hQ'.trans hQ₁
  have hTrim:∀q:κ,∃S:Finset α,∀hq:q∈Q',S⊆U q ∧ (S.image f).card=N∧S.card=H*N ∧
    ∀y∈S.image f,(S.filter fun x=>f x=y).card=H:=by
    intro q;by_cases hq:q∈Q'
    · exact Exists.imp (fun S hs _=>hs) (os23_trim_uniform (U q) f H N hHp (hNb q hq).1
        (fun y hy=>by rw [(hU q (hSub hq)).2.2.2.2 y hy];exact (hHb q (hQ' hq)).1))
    · exact ⟨∅,fun h=>False.elim (hq h)⟩
  choose S hS using hTrim
  obtain ⟨q,hq⟩:=hQ'p
  have hUS:(U q).card=((U q).image f).card*h q:=by
    rw [Finset.card_eq_sum_card_image f (U q)]
    calc
      _ = ∑_y∈(U q).image f,h q:=Finset.sum_congr rfl ((hU q (hSub hq)).2.2.2.2)
      _ = _:=by simp
  have hUN:(U q).card≤4*(H*N):=by
    rw [hUS]
    exact (Nat.mul_le_mul (hNb q hq).2.le (hHb q (hQ' hq)).2.le).trans_eq (by ac_rfl)
  refine ⟨Q',hSub,⟨q,hq⟩,?_,S,H,N,hHp,hNp,?_,?_⟩
  · calc
      _ ≤ (J+1:ℝ)*Q₁.card:=hQ₁c
      _ ≤ (J+1:ℝ)*((J+1:ℝ)*Q'.card):=by gcongr
      _ = _:=by ring
  · exact ((hU q (hSub hq)).2.2.1.trans (Nat.mul_le_mul_left _ hUN)).trans_eq (by ring)
  · intro q hq
    exact ⟨(hS q hq).1.trans (hU q (hSub hq)).1,(hS q hq).2.2.1,(hS q hq).2.1,(hS q hq).2.2.2⟩

end
end R532.OS29
