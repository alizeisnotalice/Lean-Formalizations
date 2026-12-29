module
public import R532.ActualCFJLZBetaTreeMass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

theorem BetaFrequencyTree.block_quotient (T:BetaFrequencyTree)(r k i:ℕ)
    (hi:i∈T.block r k):i/T.branching^r=k:=by
  have hP:0<T.branching^r:=pow_pos (show 0<T.branching from by have:=T.branching_ge;omega) _
  have h₁:k ≤ i/T.branching^r:=(Nat.le_div_iff_mul_le hP).2 hi.1
  have h₂:i/T.branching^r<k+1:=(Nat.div_lt_iff_lt_mul hP).2 hi.2
  omega

theorem betaPathMass_succ_le {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X)(r:ℕ):
    betaPathMass T S leaf e β Λ (r+1) i z ≤ betaPathMass T S leaf e β Λ r i z := by
  have h:=betaTreeRatio_bounds T S leaf e β Λ hΛ he (r+1) (leaf i/T.branching^(r+1)) z
  change _ * _ ≤ _
  exact mul_le_of_le_one_left (betaPathMass_nonneg_le T S leaf e β Λ hΛ he i hi z r).1 h.2.1

theorem betaPathMass_antitone {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X):
    Antitone (fun r=>betaPathMass T S leaf e β Λ r i z) :=
  antitone_nat_of_succ_le (betaPathMass_succ_le T S leaf e β Λ hΛ he i hi z)

/-- At every stage the actual redistributed sum is precisely W_I. -/
theorem betaPathMass_sum {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z):
    ∀r k z, ∑i∈treeDesc T S leaf r k,betaPathMass T S leaf e β Λ r i z =
      betaTreeWeight T S leaf e β Λ r k z := by
  intro r
  induction r with
  |zero=>
    intro k z
    calc
      _=∑i∈treeDesc T S leaf 0 k,betaTreeRatio T S leaf e β Λ 0 k z*e i z:=by
        apply Finset.sum_congr rfl
        intro i hi
        have H:=T.block_quotient 0 k (leaf i) (Finset.mem_filter.mp hi).2
        simp only [pow_zero,Nat.div_one] at H
        rw [betaPathMass,H]
      _=betaTreeRatio T S leaf e β Λ 0 k z*betaTreeMass T S leaf e β Λ 0 k z:=by
        rw [betaTreeMass,Finset.mul_sum]
      _=_:=(betaTreeRatio_bounds T S leaf e β Λ hΛ he 0 k z).2.2
  |succ r ih=>
    intro k z
    calc
      _=∑i∈treeDesc T S leaf (r+1) k,betaTreeRatio T S leaf e β Λ (r+1) k z*
          betaPathMass T S leaf e β Λ r i z:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [betaPathMass,T.block_quotient _ _ _ (Finset.mem_filter.mp hi).2]
      _=betaTreeRatio T S leaf e β Λ (r+1) k z*
          (∑i∈treeDesc T S leaf (r+1) k,betaPathMass T S leaf e β Λ r i z):=by
        rw [Finset.mul_sum]
      _=betaTreeRatio T S leaf e β Λ (r+1) k z*betaTreeMass T S leaf e β Λ (r+1) k z:=by
        rw [←treeDesc_sum T S leaf r k (fun i=>betaPathMass T S leaf e β Λ r i z),betaTreeMass]
        congr 1
        exact Finset.sum_congr rfl (fun j _=>ih _ z)
      _=_:=(betaTreeRatio_bounds T S leaf e β Λ hΛ he (r+1) k z).2.2

def betaFinalMass {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ):ι→X→ℝ:=betaPathMass T S leaf e β Λ T.depth

/-- Genuine (2.10)-(2.11), with all ancestors and final point masses,
no simultaneous-distribution existence hypothesis. -/
theorem betaTree_redistribution {ι X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)(β Λ:ℝ)
    (hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)(heMeas:∀i∈S,Measurable (e i))
    (hleaf:∀i∈S,leaf i<T.branching^T.depth):
    (∀i∈S,Measurable (betaFinalMass T S leaf e β Λ i) ∧
       ∀z,0 ≤ betaFinalMass T S leaf e β Λ i z ∧ betaFinalMass T S leaf e β Λ i z ≤ e i z) ∧
    (∀z,∑i∈S,betaFinalMass T S leaf e β Λ i z=betaTreeWeight T S leaf e β Λ T.depth 0 z) ∧
    (∀r≤T.depth,∀k z,∑i∈treeDesc T S leaf r k,betaFinalMass T S leaf e β Λ i z ≤
      betaTreeWeight T S leaf e β Λ r k z ∧
      betaTreeWeight T S leaf e β Λ r k z ≤ betaTreeCap T β Λ r) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact ⟨betaPathMass_measurable T S leaf e β Λ heMeas i hi _,fun z=>
      betaPathMass_nonneg_le T S leaf e β Λ hΛ he i hi z _⟩
  · intro z
    have hroot:treeDesc T S leaf T.depth 0=S:=by
      ext i
      simp only [treeDesc,Finset.mem_filter]
      constructor
      · exact fun h=>h.1
      · intro hi
        refine ⟨hi,?_⟩
        simpa [BetaFrequencyTree.block] using hleaf i hi
    unfold betaFinalMass
    calc
      _=∑i∈treeDesc T S leaf T.depth 0,betaPathMass T S leaf e β Λ T.depth i z:=by rw [hroot]
      _=_:=betaPathMass_sum T S leaf e β Λ hΛ he _ _ _
  · intro r hr k z
    refine ⟨?_,?_⟩
    · calc
        _≤∑i∈treeDesc T S leaf r k,betaPathMass T S leaf e β Λ r i z:=
          Finset.sum_le_sum (fun i hi=>betaPathMass_antitone T S leaf e β Λ hΛ he i (Finset.mem_filter.mp hi).1 z hr)
        _=_:=betaPathMass_sum T S leaf e β Λ hΛ he _ _ _
    · rw [betaTreeWeight_min]
      exact min_le_right _ _

end R532.CFJLZSelection
