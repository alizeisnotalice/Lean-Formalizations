module
public import R532.ActualCFJLZBetaTreePartition

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

/-- General β, not the specialized d=3/2 version in the analytic branch. -/
def betaTreeCap (T:BetaFrequencyTree) (β Λ:ℝ) (r:ℕ):ℝ := Λ*(T.scale r)^(-β)

def betaTreeWeight {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ):ℕ→ℕ→X→ℝ
  | 0,k,z=> min (∑i∈treeDesc T S leaf 0 k,e i z) (betaTreeCap T β Λ 0)
  | r+1,k,z=>min (∑j∈Finset.range T.branching,betaTreeWeight T S leaf e β Λ r (T.child k j) z)
      (betaTreeCap T β Λ (r+1))

def betaTreeMass {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ):ℕ→ℕ→X→ℝ
  | 0,k,z=>∑i∈treeDesc T S leaf 0 k,e i z
  | r+1,k,z=>∑j∈Finset.range T.branching,betaTreeWeight T S leaf e β Λ r (T.child k j) z

theorem betaTreeWeight_min {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(r k:ℕ)(z:X):
    betaTreeWeight T S leaf e β Λ r k z=
      min (betaTreeMass T S leaf e β Λ r k z) (betaTreeCap T β Λ r) := by
  cases r <;> rfl

theorem betaTreeWeight_bounds {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z):
    ∀r k z,0 ≤ betaTreeWeight T S leaf e β Λ r k z ∧
      betaTreeWeight T S leaf e β Λ r k z ≤ betaTreeMass T S leaf e β Λ r k z ∧
      betaTreeMass T S leaf e β Λ r k z ≤ ∑i∈treeDesc T S leaf r k,e i z := by
  have hcap r:0 ≤ betaTreeCap T β Λ r :=mul_nonneg hΛ (Real.rpow_nonneg (T.scale_pos r).le _)
  intro r
  induction r with
  | zero =>
    intro k z
    rw [betaTreeWeight_min]
    simp only [betaTreeMass]
    refine ⟨le_min (Finset.sum_nonneg (fun i hi=>he i (Finset.mem_filter.mp hi).1 z)) (hcap _), min_le_left _ _,le_rfl⟩
  | succ r ih =>
    intro k z
    rw [betaTreeWeight_min]
    simp only [betaTreeMass]
    refine ⟨le_min (Finset.sum_nonneg (fun j _=>(ih _ z).1)) (hcap _),min_le_left _ _,?_⟩
    rw [←treeDesc_sum T S leaf r k (fun i=>e i z)]
    exact Finset.sum_le_sum (fun j _=>(ih _ z).2.1.trans (ih _ z).2.2)

theorem betaTreeMassWeight_measurable {ι X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)(β Λ:ℝ)
    (he:∀i∈S,Measurable (e i)):
    ∀r k, Measurable (betaTreeMass T S leaf e β Λ r k) ∧
      Measurable (betaTreeWeight T S leaf e β Λ r k) := by
  intro r
  induction r with
  | zero =>
    intro k
    have hm:Measurable (betaTreeMass T S leaf e β Λ 0 k):=by
      unfold betaTreeMass
      exact Finset.measurable_fun_sum _ (fun i hi=>he i (Finset.mem_filter.mp hi).1)
    refine ⟨hm,?_⟩
    convert hm.min (measurable_const (a:=betaTreeCap T β Λ 0)) using 1
    funext z
    exact betaTreeWeight_min _ _ _ _ _ _ _ _ _
  | succ r ih =>
    intro k
    have hm:Measurable (betaTreeMass T S leaf e β Λ (r+1) k):=by
      unfold betaTreeMass
      exact Finset.measurable_fun_sum _ (fun j _=>(ih _).2)
    refine ⟨hm,?_⟩
    convert hm.min (measurable_const (a:=betaTreeCap T β Λ (r+1))) using 1
    funext z
    exact betaTreeWeight_min _ _ _ _ _ _ _ _ _

def betaTreeRatio {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)
    (β Λ:ℝ)(r k:ℕ)(z:X):ℝ:=
    betaTreeWeight T S leaf e β Λ r k z / betaTreeMass T S leaf e β Λ r k z

theorem betaTreeRatio_bounds {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)(r k:ℕ)(z:X):
    0 ≤ betaTreeRatio T S leaf e β Λ r k z ∧ betaTreeRatio T S leaf e β Λ r k z ≤ 1 ∧
    betaTreeRatio T S leaf e β Λ r k z*betaTreeMass T S leaf e β Λ r k z=
      betaTreeWeight T S leaf e β Λ r k z := by
  have h:=betaTreeWeight_bounds T S leaf e β Λ hΛ he r k z
  have hN:0 ≤ betaTreeMass T S leaf e β Λ r k z:=h.1.trans h.2.1
  unfold betaTreeRatio
  by_cases hzero:betaTreeMass T S leaf e β Λ r k z=0
  · have hW:betaTreeWeight T S leaf e β Λ r k z=0:=le_antisymm (h.2.1.trans_eq hzero) h.1
    simp [hzero,hW]
  · have hp:0<betaTreeMass T S leaf e β Λ r k z:=lt_of_le_of_ne hN (Ne.symm hzero)
    exact ⟨div_nonneg h.1 hN,(div_le_iff₀ hp).mpr (by simpa using h.2.1),div_mul_cancel₀ _ hzero⟩

/-- This is the literal upward redistribution: multiply every current
leaf mass by the ratio at its unique ancestor in each successive level.
The zero incoming case gives zero final mass, as in 2.10. -/
def betaPathMass {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ):ℕ→ι→X→ℝ
  | 0, i, z => betaTreeRatio T S leaf e β Λ 0 (leaf i) z*e i z
  | r+1, i, z => betaTreeRatio T S leaf e β Λ (r+1) (leaf i/T.branching^(r+1)) z*
    betaPathMass T S leaf e β Λ r i z

theorem betaPathMass_measurable {ι X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)(β Λ:ℝ)
    (he:∀i∈S,Measurable (e i)) (i:ι)(hi:i∈S):
    ∀r,Measurable (betaPathMass T S leaf e β Λ r i) := by
  have hq r k:Measurable (betaTreeRatio T S leaf e β Λ r k):=
    (betaTreeMassWeight_measurable T S leaf e β Λ he r k).2.div
      (betaTreeMassWeight_measurable T S leaf e β Λ he r k).1
  intro r
  induction r with
  |zero=>exact (hq 0 (leaf i)).mul (he i hi)
  |succ r ih=> exact (hq (r+1) _).mul ih

theorem betaPathMass_nonneg_le {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X):
    ∀r, 0 ≤ betaPathMass T S leaf e β Λ r i z ∧
      betaPathMass T S leaf e β Λ r i z ≤ e i z := by
  intro r
  induction r with
  |zero=>
    have H:=betaTreeRatio_bounds T S leaf e β Λ hΛ he 0 (leaf i) z
    refine ⟨mul_nonneg H.1 (he i hi z),?_⟩
    change betaTreeRatio T S leaf e β Λ 0 (leaf i) z * e i z ≤ e i z
    exact mul_le_of_le_one_left (he i hi z) H.2.1
  |succ r ih=>
    have H:=betaTreeRatio_bounds T S leaf e β Λ hΛ he (r+1) (leaf i/T.branching^(r+1)) z
    refine ⟨mul_nonneg H.1 ih.1,?_⟩
    exact (show _ ≤ betaPathMass T S leaf e β Λ r i z from by
      simpa [betaPathMass] using mul_le_mul_of_nonneg_right H.2.1 ih.1).trans ih.2

end R532.CFJLZSelection
