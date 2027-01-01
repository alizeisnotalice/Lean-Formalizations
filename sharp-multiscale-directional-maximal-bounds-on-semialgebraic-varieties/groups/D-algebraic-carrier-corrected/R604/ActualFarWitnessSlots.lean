module
public import R604.ActualFarFormationFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev FarBasisSlots (n b:ℕ):=Σ k:Fin (b+1),Fin (k.val+1)×Fin n
abbrev FarDualSlots (n b:ℕ):=Σ k:Fin b,Fin (k.val+1)×Fin n
abbrev FarAlphaSlots (b:ℕ):=Σ k:Fin b,Fin (k.val+1)×Fin (k.val+1)
abbrev FarChoiceSlots (b:ℕ):=Σ k:Fin b,Fin (k.val+1)
abbrev FarWitnessSlots (n b:ℕ):=
  (Fin (b+1)×Fin n) ⊕ (FarBasisSlots n b ⊕ (FarDualSlots n b ⊕ (FarAlphaSlots b ⊕ FarChoiceSlots b)))

def farMidSlot {n b:ℕ}(k:Fin (b+1))(i:Fin n):FarWitnessSlots n b:=.inl (k,i)
def farBasisSlot {n b:ℕ}(k:Fin (b+1))(j:Fin (k.val+1))(i:Fin n):FarWitnessSlots n b:=.inr (.inl ⟨k,j,i⟩)
def farDualSlot {n b:ℕ}(k:Fin b)(j:Fin (k.val+1))(i:Fin n):FarWitnessSlots n b:=.inr (.inr (.inl ⟨k,j,i⟩))
def farAlphaSlot {n b:ℕ}(k:Fin b)(j i:Fin (k.val+1)):FarWitnessSlots n b:=.inr (.inr (.inr (.inl ⟨k,j,i⟩)))
def farChoiceSlot {n b:ℕ}(k:Fin b)(i:Fin (k.val+1)):FarWitnessSlots n b:=.inr (.inr (.inr (.inr ⟨k,i⟩)))

def farMidRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1)):Ambient n:=
  WithLp.toLp 2 (fun i=>w (farMidSlot k i))

def farBasisRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1))(j:Fin (k.val+1)):Ambient n:=
  WithLp.toLp 2 (fun i=>w (farBasisSlot k j i))

def farDualRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)(j:Fin (k.val+1)):Ambient n:=
  WithLp.toLp 2 (fun i=>w (farDualSlot k j i))

def farAlphaRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)(j i:Fin (k.val+1)):ℝ:=w (farAlphaSlot k j i)

def farChoiceRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin b)(i:Fin (k.val+1)):ℝ:=w (farChoiceSlot k i)

theorem farWitness_ext {n b:ℕ}{u v:FarWitnessSlots n b→ℝ}
    (hM:∀k,farMidRead u k=farMidRead v k)(hB:∀k j,farBasisRead u k j=farBasisRead v k j)
    (hD:∀k j,farDualRead u k j=farDualRead v k j)(hA:∀k j i,farAlphaRead u k j i=farAlphaRead v k j i)
    (hQ:∀k i,farChoiceRead u k i=farChoiceRead v k i):u=v:=by
  funext z
  rcases z with ⟨k,i⟩|⟨k,j,i⟩|⟨k,j,i⟩|⟨k,j,i⟩|⟨k,i⟩
  · exact congrArg (fun x:Ambient n=>x i) (hM k)
  · exact congrArg (fun x:Ambient n=>x i) (hB k j)
  · exact congrArg (fun x:Ambient n=>x i) (hD k j)
  · exact hA k j i
  · exact hQ k i

def farNamedMid {m n b:ℕ}(k:Fin (b+1))(i:Fin n):MvPolynomial (Fin (m+Fintype.card (FarWitnessSlots n b))) ℝ:=
  namedCoordinate (farMidSlot k i)
def farNamedBasis {m n b:ℕ}(k:Fin (b+1))(j:Fin (k.val+1))(i:Fin n):MvPolynomial (Fin (m+Fintype.card (FarWitnessSlots n b))) ℝ:=
  namedCoordinate (farBasisSlot k j i)
def farNamedDual {m n b:ℕ}(k:Fin b)(j:Fin (k.val+1))(i:Fin n):MvPolynomial (Fin (m+Fintype.card (FarWitnessSlots n b))) ℝ:=
  namedCoordinate (farDualSlot k j i)
def farNamedAlpha {m n b:ℕ}(k:Fin b)(j i:Fin (k.val+1)):MvPolynomial (Fin (m+Fintype.card (FarWitnessSlots n b))) ℝ:=
  namedCoordinate (farAlphaSlot k j i)
def farNamedChoice {m n b:ℕ}(k:Fin b)(i:Fin (k.val+1)):MvPolynomial (Fin (m+Fintype.card (FarWitnessSlots n b))) ℝ:=
  namedCoordinate (farChoiceSlot k i)

theorem farNamedMid_eval {m n b:ℕ}(y:Ambient m)(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1)):
    cadVectorEval (farNamedMid (m:=m) k) (concatAmbient y (namedPoint w))=farMidRead w k:=by
  ext i;simp [cadVectorEval,farNamedMid,namedCoordinate_eval,farMidRead]

theorem farNamedBasis_eval {m n b:ℕ}(y:Ambient m)(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1))(j:Fin (k.val+1)):
    cadVectorEval (farNamedBasis (m:=m) k j) (concatAmbient y (namedPoint w))=farBasisRead w k j:=by
  ext i;simp [cadVectorEval,farNamedBasis,namedCoordinate_eval,farBasisRead]

theorem farNamedDual_eval {m n b:ℕ}(y:Ambient m)(w:FarWitnessSlots n b→ℝ)(k:Fin b)(j:Fin (k.val+1)):
    cadVectorEval (farNamedDual (m:=m) k j) (concatAmbient y (namedPoint w))=farDualRead w k j:=by
  ext i;simp [cadVectorEval,farNamedDual,namedCoordinate_eval,farDualRead]

theorem farNamedAlpha_eval {m n b:ℕ}(y:Ambient m)(w:FarWitnessSlots n b→ℝ)(k:Fin b)(i j:Fin (k.val+1)):
    saEval (farNamedAlpha (m:=m) k i j) (concatAmbient y (namedPoint w))=farAlphaRead w k i j:=by
  simp [farNamedAlpha,namedCoordinate_eval,farAlphaRead]

theorem farNamedChoice_eval {m n b:ℕ}(y:Ambient m)(w:FarWitnessSlots n b→ℝ)(k:Fin b)(i:Fin (k.val+1)):
    saEval (farNamedChoice (m:=m) k i) (concatAmbient y (namedPoint w))=farChoiceRead w k i:=by
  simp [farNamedChoice,namedCoordinate_eval,farChoiceRead]

end
end R604
