module
public import R604.ActualLemma22Padding

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap Topology
noncomputable section

abbrev substitutionIndex {s K:ℕ}(L:Fin K→Fin s→ℕ):=Σσ:Fin K,Σi:Fin s,Fin (L σ i)

def exactSubstitutionCount {s K:ℕ}(L:Fin K→Fin s→ℕ):ℕ:=Fintype.card (substitutionIndex L)

def exactSubstitutionEquiv {s K:ℕ}(L:Fin K→Fin s→ℕ):
    Fin (exactSubstitutionCount L)≃substitutionIndex L:=
  (Fintype.equivFin (substitutionIndex L)).symm

def exactSubstitutionBlockEmbed {s K:ℕ}(L:Fin K→Fin s→ℕ)(σ:Fin K)(i:Fin s):
    Fin (L σ i)↪Fin (exactSubstitutionCount L) where
  toFun a:=(exactSubstitutionEquiv L).symm ⟨σ,i,a⟩
  inj':=by
    intro a b h
    have h1:= (exactSubstitutionEquiv L).symm.injective h
    have h2: (⟨i,a⟩:Σi:Fin s,Fin (L σ i))=⟨i,b⟩:=eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2

def exactSubstitutionI {s K:ℕ}(L:Fin K→Fin s→ℕ)(σ:Fin K)(i:Fin s):
    Finset (Fin (exactSubstitutionCount L)):=
  Finset.univ.map (exactSubstitutionBlockEmbed L σ i)

def exactSubstitutionJ {s K:ℕ}(L:Fin K→Fin s→ℕ)(j:Fin (exactSubstitutionCount L)):Fin K:=
  (exactSubstitutionEquiv L j).1

def exactSubstitutionW {n s K:ℕ}(L:Fin K→Fin s→ℕ)
    (W:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient n)(j:Fin (exactSubstitutionCount L)):Ambient n:=
  let a:=exactSubstitutionEquiv L j
  W a.1 a.2.1 a.2.2

def exactSubstitutionC {s K:ℕ}(L:Fin K→Fin s→ℕ)
    (c:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)(r:Fin s→ℝ)
    (j:Fin (exactSubstitutionCount L)):ℝ:=
  let a:=exactSubstitutionEquiv L j
  r a.2.1*c a.1 a.2.1 a.2.2

theorem exactSubstitution_partition {s K:ℕ}(L:Fin K→Fin s→ℕ)(σ:Fin K)(i:Fin s)
    (j:Fin (exactSubstitutionCount L))(hj:j∈exactSubstitutionI L σ i):
    exactSubstitutionJ L j=σ:=by
  obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hj
  simp [exactSubstitutionJ,exactSubstitutionBlockEmbed]

theorem exactSubstitution_expansion {n s K:ℕ}(L:Fin K→Fin s→ℕ)(V:Fin s→Ambient n)
    (W:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient n)
    (c:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)
    (hExp:∀σ i,V i=∑a:Fin (L σ i),c σ i a • W σ i a)(r:Fin s→ℝ)
    (σ:Fin K)(i:Fin s):
    r i • V i=∑j∈exactSubstitutionI L σ i,exactSubstitutionC L c r j • exactSubstitutionW L W j:=by
  rw [hExp σ i,Finset.smul_sum]
  unfold exactSubstitutionI
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  simp only [exactSubstitutionW,exactSubstitutionC,exactSubstitutionBlockEmbed,Function.Embedding.coeFn_mk,smul_smul]
  exact (congrArg (fun v:substitutionIndex L=>(r v.2.1*c v.1 v.2.1 v.2.2) • W v.1 v.2.1 v.2.2)
    ((exactSubstitutionEquiv L).apply_symm_apply ⟨σ,i,a⟩)).symm

theorem exactSubstitution_good {n s K:ℕ}(L:Fin K→Fin s→ℕ)(V:Fin s→Ambient n)
    (W:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient n)
    (c:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)
    (r:Fin s→ℝ)(B:ℝ)(ξ:Ambient n)
    (h:∃σ:Fin K,∀i a,|c σ i a*⟪ξ,W σ i a⟫_ℝ|≤B* |⟪ξ,V i⟫_ℝ|):
    ∃σ:Fin K,∀j:Fin (exactSubstitutionCount L),exactSubstitutionJ L j=σ→
      ∃i:Fin s,|exactSubstitutionC L c r j*⟪ξ,exactSubstitutionW L W j⟫_ℝ|≤B* |r i*⟪ξ,V i⟫_ℝ|:=by
  obtain ⟨σ,hs⟩:=h
  refine ⟨σ,fun j hj=>?_⟩
  let a:=exactSubstitutionEquiv L j
  have ha:a.1=σ:=hj
  refine ⟨a.2.1,?_⟩
  change |(r a.2.1*c a.1 a.2.1 a.2.2)*⟪ξ,W a.1 a.2.1 a.2.2⟫_ℝ|≤_
  have h0:|c a.1 a.2.1 a.2.2*⟪ξ,W a.1 a.2.1 a.2.2⟫_ℝ|≤B* |⟪ξ,V a.2.1⟫_ℝ|:=by
    have H:∀σ':Fin K,σ'=σ→∀i' a',|c σ' i' a'*⟪ξ,W σ' i' a'⟫_ℝ|≤B* |⟪ξ,V i'⟫_ℝ|:=by
      intro σ' h;subst σ';exact hs
    exact H a.1 ha _ _
  rw [mul_assoc]
  calc
    _=|r a.2.1| * |c a.1 a.2.1 a.2.2*⟪ξ,W a.1 a.2.1 a.2.2⟫_ℝ|:=abs_mul _ _
    _≤|r a.2.1| *(B* |⟪ξ,V a.2.1⟫_ℝ|):=mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    _=_:=by rw [abs_mul];ring

def exactSubstitutionSymbol {n s K:ℕ}(L:Fin K→Fin s→ℕ)(B:ℝ)(hB:1≤B)
    (W:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient n)
    (c:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)(r:Fin s→ℝ):
    BoundedFrequencySymbol n:=
  actualAlternativeOperator (exactSubstitutionI L) (exactSubstitutionJ L) B hB
    (exactSubstitutionW L W) (exactSubstitutionC L c r)

set_option maxHeartbeats 2000000 in
/-- Literal unequal-length finite expansion form of Lemma 2.2. Its
comparison group is exactly the dependent disjoint union of input
vector lists, not a padded list or any larger family. The universal
supremum includes all positive independent original radii. -/
theorem actual_lemma_2_2_exact_lengths (n s K:ℕ)(L:Fin K→Fin s→ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{ι:Type*}(E:Finset ι)
      (V:ι→Fin s→Ambient (n+1))
      (W:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient (n+1))
      (c:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)
      (B:ℝ)(hB:1≤B)
      (hExp:∀z∈E,∀σ i,V z i=∑a:Fin (L σ i),c z σ i a • W z σ i a),
      (∀z∈E,∀ξ:Ambient (n+1),
        (∃σ:Fin K,∀i a,|c z σ i a*⟪ξ,W z σ i a⟫_ℝ|≤B* |⟪ξ,V z i⟫_ℝ|)→
        ∀r:Fin s→ℝ,(exactSubstitutionSymbol L B hB (W z) (c z) r).value ξ=
          (actualSmoothGroupSymbol (V z) r).value ξ)∧
      ∀f:AmbientL2 (n+1),∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (exactSubstitutionSymbol L B hB (W z) (c z) r) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,
          (⨆z:({z // z∈E}),⨆r:Fin s→ℝ,⨆(_ : ∀i,0<r i),ENNReal.ofReal ‖R z r x‖)≤
            ENNReal.ofReal (C*B^N)*groupMaximal E (fun z=>exactSubstitutionW L (W z)) f x:=by
  obtain ⟨N,C,hC,H⟩:=actual_lemma_2_2_uniform_sup (n:=n) (s:=s) (d:=exactSubstitutionCount L) (K:=K)
  refine ⟨N,C,hC,fun E V W c B hB hExp=>⟨?_,?_⟩⟩
  · intro z hz ξ hg r
    exact actualAlternativeOperator_good _ _ B hB _ _ (V z) r ξ (exactSubstitution_partition L)
      (exactSubstitution_expansion L (V z) (W z) (c z) (hExp z hz) r)
      (exactSubstitution_good L (V z) (W z) (c z) r B ξ hg)
  · intro f
    exact H E (fun _=>exactSubstitutionI L) (fun _=>exactSubstitutionJ L) B hB
      (fun z=>exactSubstitutionW L (W z)) (fun z=>exactSubstitutionC L (c z)) f

end
end R604
