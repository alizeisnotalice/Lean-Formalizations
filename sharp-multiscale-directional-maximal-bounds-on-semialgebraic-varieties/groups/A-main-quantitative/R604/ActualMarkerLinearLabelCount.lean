module
public import R604.ActualMarkerJointChoiceProduct

@[expose] public section
namespace R604
open scoped Classical
noncomputable section

/-- One fixed finite roster for the far case and one for each
chosen actual marker function in the near case. The same marker
is used by every chain; the formula count is LINEAR, not a product
over independent choices of marker label. -/
theorem actual_marker_linear_label_count {H K:ℕ}{Near Far:Type*}
    (L:Finset Near)(F:Finset Far)(hL:L.card≤K)(hF:F.card≤K):
    ∃Q:Finset ((Fin H×Near)⊕Far),Q.card≤K*(H+1)∧
      (∀i:Fin H,∀u∈L,Sum.inl (i,u)∈Q)∧
      ∀v∈F,Sum.inr v∈Q:=by
  let N:Finset ((Fin H×Near)⊕Far):=(Finset.univ.product L).image Sum.inl
  let M:Finset ((Fin H×Near)⊕Far):=F.image Sum.inr
  refine ⟨N∪M,?_,?_,?_⟩
  · calc
      _≤N.card+M.card:=Finset.card_union_le _ _
      _≤H*L.card+F.card:=by
        apply Nat.add_le_add
        · apply Finset.card_image_le.trans
          simpa using (show (Finset.univ :Finset (Fin H)).card*L.card≤H*L.card by simp)
        · exact Finset.card_image_le
      _≤H*K+K:=Nat.add_le_add (Nat.mul_le_mul_left _ hL) hF
      _=_:=by ring
  · intro i u hu
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,u),Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩)
  · intro v hv
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

end
end R604
