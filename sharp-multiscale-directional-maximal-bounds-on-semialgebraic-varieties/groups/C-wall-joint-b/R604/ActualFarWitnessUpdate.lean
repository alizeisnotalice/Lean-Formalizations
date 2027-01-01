module
public import R604.ActualFarWitnessFiniteComplete

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000

def farWitnessInitial {n b:ℕ}(X:Fin (b+1)→Ambient n):FarWitnessSlots n b→ℝ
  | .inl (k,i)=>X k i
  | .inr (.inl ⟨k,j,i⟩)=>X k i
  | .inr (.inr _)=>0

theorem farWitnessInitial_mid {n b:ℕ}(X:Fin (b+1)→Ambient n)(k:Fin (b+1)):
    farMidRead (farWitnessInitial X) k=X k:=by ext i;rfl

theorem farWitnessInitial_basis {n b:ℕ}(X:Fin (b+1)→Ambient n)(k:Fin (b+1))(j:Fin (k.val+1)):
    farBasisRead (farWitnessInitial X) k j=X k:=by ext i;rfl

def farWitnessUpdate {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)
    (q:Fin (k.val+1)→ℝ)(W:Fin (k.val+1+1)→Ambient n):FarWitnessSlots n b→ℝ
  | .inl z=>w (.inl z)
  | .inr (.inl ⟨s,j,i⟩)=>if h:s=k.succ then W (Fin.cast (congrArg (fun s:Fin (b+1)=>s.val+1) h) j) i else w (farBasisSlot s j i)
  | .inr (.inr (.inl ⟨s,j,i⟩))=>if h:s=k then V (h ▸ j) i else w (farDualSlot s j i)
  | .inr (.inr (.inr (.inl ⟨s,j,i⟩)))=>if h:s=k then α (h ▸ j) (h ▸ i) else w (farAlphaSlot s j i)
  | .inr (.inr (.inr (.inr ⟨s,i⟩)))=>if h:s=k then q (h ▸ i) else w (farChoiceSlot s i)

theorem farWitnessUpdate_mid {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n)(s:Fin (b+1)):
    farMidRead (farWitnessUpdate w k V α q W) s=farMidRead w s:=by ext i;rfl

theorem farWitnessUpdate_basis_new {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n):
    farBasisRead (farWitnessUpdate w k V α q W) k.succ=W:=by
  funext j;ext i
  simp [farBasisRead,farWitnessUpdate,farBasisSlot]

theorem farWitnessUpdate_basis_old {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n)(s:Fin (b+1))(hs:s≠k.succ):
    farBasisRead (farWitnessUpdate w k V α q W) s=farBasisRead w s:=by
  funext j;ext i
  simp [farBasisRead,farWitnessUpdate,farBasisSlot,hs]

theorem farWitnessUpdate_dual_new {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n):
    farDualRead (farWitnessUpdate w k V α q W) k=V:=by
  funext j;ext i
  simp [farDualRead,farWitnessUpdate,farDualSlot]

theorem farWitnessUpdate_dual_old {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n)(s:Fin b)(hs:s≠k):
    farDualRead (farWitnessUpdate w k V α q W) s=farDualRead w s:=by
  funext j;ext i
  simp [farDualRead,farWitnessUpdate,farDualSlot,hs]

theorem farWitnessUpdate_alpha_new {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n):
    farAlphaRead (farWitnessUpdate w k V α q W) k=α:=by
  funext j i
  simp [farAlphaRead,farWitnessUpdate,farAlphaSlot]

theorem farWitnessUpdate_alpha_old {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n)(s:Fin b)(hs:s≠k):
    farAlphaRead (farWitnessUpdate w k V α q W) s=farAlphaRead w s:=by
  funext j i
  simp [farAlphaRead,farWitnessUpdate,farAlphaSlot,hs]

theorem farWitnessUpdate_choice_new {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n):
    farChoiceRead (farWitnessUpdate w k V α q W) k=q:=by
  funext i
  simp [farChoiceRead,farWitnessUpdate,farChoiceSlot]

theorem farWitnessUpdate_choice_old {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n)(s:Fin b)(hs:s≠k):
    farChoiceRead (farWitnessUpdate w k V α q W) s=farChoiceRead w s:=by
  funext i
  simp [farChoiceRead,farWitnessUpdate,farChoiceSlot,hs]

end
end R604
