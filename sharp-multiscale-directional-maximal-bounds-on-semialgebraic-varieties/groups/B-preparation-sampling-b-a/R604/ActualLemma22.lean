module
public import R604.ActualAlternativeUniformSubstitution

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap Topology
noncomputable section

def substitutionFlatEquiv (s b K:ℕ):Fin (K*(s*b))≃(Fin K×(Fin s×Fin b)):=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def substitutionBlockEmbed {s b K:ℕ}(σ:Fin K)(i:Fin s):Fin b↪Fin (K*(s*b)) where
  toFun a:=(substitutionFlatEquiv s b K).symm (σ,i,a)
  inj':=by
    intro x y h
    have H: (σ,i,x)=(σ,i,y):=(substitutionFlatEquiv s b K).symm.injective h
    exact congrArg (fun a:Fin K×(Fin s×Fin b)=>a.2.2) H

def substitutionFlatI (s b K:ℕ)(σ:Fin K)(i:Fin s):Finset (Fin (K*(s*b))):=
  Finset.univ.map (substitutionBlockEmbed σ i)

def substitutionFlatJ (s b K:ℕ)(j:Fin (K*(s*b))):Fin K:=
  (substitutionFlatEquiv s b K j).1

def substitutionFlatW {n s b K:ℕ}(W:Fin K→Fin s→Fin b→Ambient n)
    (j:Fin (K*(s*b))):Ambient n:=
  let a:=substitutionFlatEquiv s b K j
  W a.1 a.2.1 a.2.2

def substitutionFlatC {s b K:ℕ}(c:Fin K→Fin s→Fin b→ℝ)(r:Fin s→ℝ)
    (j:Fin (K*(s*b))):ℝ:=
  let a:=substitutionFlatEquiv s b K j
  r a.2.1*c a.1 a.2.1 a.2.2

theorem substitutionFlat_partition (s b K:ℕ)(σ:Fin K)(i:Fin s)
    (j:Fin (K*(s*b)))(hj:j∈substitutionFlatI s b K σ i):
    substitutionFlatJ s b K j=σ:=by
  obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hj
  simp [substitutionFlatJ,substitutionBlockEmbed]

theorem substitutionFlat_expansion {n s b K:ℕ}(V:Fin s→Ambient n)
    (W:Fin K→Fin s→Fin b→Ambient n)(c:Fin K→Fin s→Fin b→ℝ)
    (hExp:∀σ i,V i=∑a:Fin b,c σ i a • W σ i a)(r:Fin s→ℝ)
    (σ:Fin K)(i:Fin s):
    r i • V i=∑j∈substitutionFlatI s b K σ i,substitutionFlatC c r j • substitutionFlatW W j:=by
  rw [hExp σ i,Finset.smul_sum]
  unfold substitutionFlatI
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  simp [substitutionFlatW,substitutionFlatC,substitutionBlockEmbed,smul_smul]

theorem substitutionFlat_good {n s b K:ℕ}(V:Fin s→Ambient n)
    (W:Fin K→Fin s→Fin b→Ambient n)(c:Fin K→Fin s→Fin b→ℝ)
    (r:Fin s→ℝ)(B:ℝ)(ξ:Ambient n)
    (h:∃σ:Fin K,∀i a,|c σ i a*⟪ξ,W σ i a⟫_ℝ|≤B* |⟪ξ,V i⟫_ℝ|):
    ∃σ:Fin K,∀j:Fin (K*(s*b)),substitutionFlatJ s b K j=σ→
      ∃i:Fin s,|substitutionFlatC c r j*⟪ξ,substitutionFlatW W j⟫_ℝ|≤B* |r i*⟪ξ,V i⟫_ℝ|:=by
  obtain ⟨σ,hs⟩:=h
  refine ⟨σ,fun j hj=>?_⟩
  let a:=substitutionFlatEquiv s b K j
  have ha:a.1=σ:=hj
  refine ⟨a.2.1,?_⟩
  change |(r a.2.1*c a.1 a.2.1 a.2.2)*⟪ξ,W a.1 a.2.1 a.2.2⟫_ℝ|≤_
  rw [ha,mul_assoc]
  calc
    _=|r a.2.1| * |c σ a.2.1 a.2.2*⟪ξ,W σ a.2.1 a.2.2⟫_ℝ|:=abs_mul _ _
    _≤|r a.2.1| *(B* |⟪ξ,V a.2.1⟫_ℝ|):=mul_le_mul_of_nonneg_left (hs a.2.1 a.2.2) (abs_nonneg _)
    _=_:=by rw [abs_mul];ring

def actualSubstitutionSymbol {n s b K:ℕ}(B:ℝ)(hB:1≤B)
    (W:Fin K→Fin s→Fin b→Ambient n)(c:Fin K→Fin s→Fin b→ℝ)(r:Fin s→ℝ):
    BoundedFrequencySymbol n:=
  actualAlternativeOperator (substitutionFlatI s b K) (substitutionFlatJ s b K) B hB
    (substitutionFlatW W) (substitutionFlatC c r)

theorem actualSubstitutionSymbol_good {n s b K:ℕ}(B:ℝ)(hB:1≤B)
    (V:Fin s→Ambient n)(W:Fin K→Fin s→Fin b→Ambient n)(c:Fin K→Fin s→Fin b→ℝ)(r:Fin s→ℝ)
    (hExp:∀σ i,V i=∑a:Fin b,c σ i a • W σ i a)(ξ:Ambient n)
    (hGood:∃σ:Fin K,∀i a,|c σ i a*⟪ξ,W σ i a⟫_ℝ|≤B* |⟪ξ,V i⟫_ℝ|):
    (actualSubstitutionSymbol B hB W c r).value ξ=(actualSmoothGroupSymbol V r).value ξ:=
  actualAlternativeOperator_good _ _ B hB _ _ V r ξ (substitutionFlat_partition s b K)
    (substitutionFlat_expansion V W c hExp r) (substitutionFlat_good V W c r B ξ hGood)

set_option maxHeartbeats 2000000 in
/-- Exact Lemma 2.2: arbitrary finite labels, all original expansions
of uniformly bounded length, signed or zero coefficients, and all independently
varying radii. The good condition is the paper's unscaled condition, and the
physical majorant uses the flattened vector group at the same actual label.
The single-expansion case is K=1; variable lengths are padded by zero terms.
The actual L² operator representations are obtained simultaneously by
packet-density limits, including uncountably many original radii. -/
theorem actual_lemma_2_2 (n s b K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{ι:Type*}(E:Finset ι)
      (V:ι→Fin s→Ambient (n+1))
      (W:ι→Fin K→Fin s→Fin b→Ambient (n+1))(c:ι→Fin K→Fin s→Fin b→ℝ)
      (B:ℝ)(hB:1≤B)
      (hExp:∀z∈E,∀σ i,V z i=∑a:Fin b,c z σ i a • W z σ i a),
      (∀z∈E,∀ξ:Ambient (n+1),
        (∃σ:Fin K,∀i a,|c z σ i a*⟪ξ,W z σ i a⟫_ℝ|≤B* |⟪ξ,V z i⟫_ℝ|)→
        ∀r:Fin s→ℝ,(actualSubstitutionSymbol B hB (W z) (c z) r).value ξ=
          (actualSmoothGroupSymbol (V z) r).value ξ)∧
      ∀f:AmbientL2 (n+1),∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (actualSubstitutionSymbol B hB (W z) (c z) r) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,∀(z:{z // z∈E}) r,
          ENNReal.ofReal ‖R z r x‖≤ENNReal.ofReal (C*B^N)*
            groupMaximal E (fun z=>substitutionFlatW (W z)) f x:=by
  obtain ⟨N,C,hC,H⟩:=actual_alternative_substitution_all_radii n s (K*(s*b)) K
  refine ⟨N,C,hC,fun E V W c B hB hExp=>⟨?_,?_⟩⟩
  · intro z hz ξ hg r
    exact actualSubstitutionSymbol_good B hB (V z) (W z) (c z) r (hExp z hz) ξ hg
  · intro f
    exact H E (fun _=>substitutionFlatI s b K) (fun _=>substitutionFlatJ s b K) B hB
      (fun z=>substitutionFlatW (W z)) (fun z=>substitutionFlatC (c z)) f

end
end R604
