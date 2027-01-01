module
public import Gap.Recovery.ActualPhaseCoefficientPreinputs
public import Gap.Endpoint.ActualActivationSupport

@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Recovery Moving Selection
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0<s} {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

namespace CommonOrderObstacleFamily

variable (O : CommonOrderObstacleFamily hn p pair hs ha L)

/-- Every actual fixed-order coefficient input and its full weak
first derivative vanish off one fixed positive common level. The
proof uses the actual unpruned fourth-power sum, not smooth supports. -/
theorem clipped_order_common_support {J j i l : ℕ} (hj : j∈Finset.Icc 2 J)
    (hl : i≤l) (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hq : ∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0)
    (sign : Bool) :
    let X:=(O.physicalSources J i c hc hq).pruneZero
    let θ:=(coefficientOrderParameters L j).θ
    let Z:=if sign then O.clipUp j l else O.clipUn j l
    ∀ᵐ x ∂round n,
      X.weight x<c j*θ^4→Z.g x=0 ∧ Z.dg x=0 := by
  let X:=O.physicalSources J i c hc hq
  let θ:=(coefficientOrderParameters L j).θ
  let u:=if sign then O.up j l else O.un j l
  have hθ : 0<θ:=(coefficientOrderParameters L j).θ_pos
  have hJ : 0<j := by have := (Finset.mem_Icc.mp hj).1;omega
  have hBelow : ∀ᵐ x ∂round n,X.pruneZero.weight x<c j*θ^4→weightedH2Value p u x<2*θ := by
    by_cases hN : l<O.N j
    · have hI : (j,l,sign)∈X.indices := mem_commonOrderIndices.mpr ⟨hj,Finset.mem_Ico.mpr ⟨hl,hN⟩⟩
      have hU : (X.component (j,l,sign)).u=u := by
        have ht:=O.source_signed hJ hN
        cases sign
        · exact ht.2.2.2
        · exact ht.2.2.1
      have hB : (X.component (j,l,sign)).b=θ := (O.source_shape (j,l,sign)).2.1
      have hAC:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
      filter_upwards [hAC.ae_le (X.pruneZero_weight hs.le)] with x hx hy
      by_contra! hbad
      have hh:=X.weight_ge_component hI x hθ.le (by rw [hB,hU];linarith only [hbad])
      change c j*θ^4≤X.weight x at hh
      linarith only [hx,hy,hh]
    · have hU : u=0 := by
        obtain ⟨h₁,h₂⟩:=hZero l (le_of_not_gt hN)
        cases sign <;> simp [u,h₁,h₂]
      have hAC:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
      filter_upwards [hAC.ae_le (Lp.coeFn_zero ℝ 2 (weighted ρ))] with x hx _
      rw [hU,map_zero,hx]
      exact mul_pos (by norm_num) hθ
  have h : ∀ᵐ x ∂round n,X.pruneZero.weight x<c j*θ^4→
      max (weightedH2Value p u x-2*θ) 0=0 ∧
        positivePartJetFactor (2*θ) (weightedH2Value p u x) • roundH2Gradient u x=0 := by
    filter_upwards [hBelow] with x hx hy
    have hL:=hx hy
    rw [max_eq_right (sub_nonpos.mpr hL.le)]
    refine ⟨rfl,?_⟩
    unfold positivePartJetFactor
    rw [if_pos hL,zero_smul]
  cases sign
  · exact h
  · exact h

theorem signed_order_common_support {J j i : ℕ} (hj : j∈Finset.Icc 2 J)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hq : ∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) :
    let X:=(O.physicalSources J i c hc hq).pruneZero
    let θ:=(coefficientOrderParameters L j).θ
    ∀ᵐ x ∂round n,X.weight x<c j*θ^4→(O.signedInput j i).g x=0 ∧ (O.signedInput j i).dg x=0 := by
  filter_upwards [O.clipped_order_common_support hj (le_refl i) c hc hq hZero true,
    O.clipped_order_common_support hj (le_refl i) c hc hq hZero false] with x hx hy hB
  obtain ⟨hp,hp'⟩:=hx hB
  obtain ⟨hm,hm'⟩:=hy hB
  change (O.clipUp j i).g x=0 at hp
  change (O.clipUp j i).dg x=0 at hp'
  change (O.clipUn j i).g x=0 at hm
  change (O.clipUn j i).dg x=0 at hm'
  change (O.clipUp j i).g x+ -(O.clipUn j i).g x=0 ∧
    (O.clipUp j i).dg x+ -(O.clipUn j i).dg x=0
  rw [hp,hp',hm,hm',neg_zero,neg_zero,zero_add,zero_add]
  exact ⟨rfl,rfl⟩

theorem tail_order_common_support {J j i : ℕ} (hj : j∈Finset.Icc 2 J)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hq : ∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) :
    let X:=(O.physicalSources J i c hc hq).pruneZero
    let θ:=(coefficientOrderParameters L j).θ
    ∀ᵐ x ∂round n,X.weight x<c j*θ^4→(O.tailInput j i).g x=0 ∧ (O.tailInput j i).dg x=0 := by
  let D:=Finset.Ico ((j+1)/2) (O.N j)
  let X:=(O.physicalSources J i c hc hq).pruneZero
  let θ:=(coefficientOrderParameters L j).θ
  have h (d : ℕ) (_ : d∈D) : ∀ᵐ x ∂round n,X.weight x<c j*θ^4→
      (O.pairInput j (i+d)).g x=0 ∧ (O.pairInput j (i+d)).dg x=0 := by
    filter_upwards [O.clipped_order_common_support hj (Nat.le_add_right i d) c hc hq hZero true,
      O.clipped_order_common_support hj (Nat.le_add_right i d) c hc hq hZero false] with x hx hy hB
    obtain ⟨hp,hp'⟩:=hx hB
    obtain ⟨hm,hm'⟩:=hy hB
    change (O.clipUp j (i+d)).g x=0 at hp
    change (O.clipUp j (i+d)).dg x=0 at hp'
    change (O.clipUn j (i+d)).g x=0 at hm
    change (O.clipUn j (i+d)).dg x=0 at hm'
    change (O.clipUp j (i+d)).g x+(O.clipUn j (i+d)).g x=0 ∧
      (O.clipUp j (i+d)).dg x+(O.clipUn j (i+d)).dg x=0
    rw [hp,hp',hm,hm',zero_add,zero_add]
    exact ⟨rfl,rfl⟩
  filter_upwards [D.eventually_all.mpr h] with x hx hB
  change (∑ d∈D,(O.pairInput j (i+d)).g) x=0 ∧ (∑ d∈D,(O.pairInput j (i+d)).dg) x=0
  rw [Finset.sum_apply,Finset.sum_apply]
  exact ⟨Finset.sum_eq_zero fun d hd=>(hx d hd hB).1,Finset.sum_eq_zero fun d hd=>(hx d hd hB).2⟩

end CommonOrderObstacleFamily
end YauGap.Endpoint
