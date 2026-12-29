module
public import R532.ActualAnnularCrossingGeometricFinal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Half-open dyadic frequency intervals partition [-2,2). -/
def annularFreqWidth (j:ℕ):ℝ := 4/(2:ℝ)^j
def annularFreqLeft (j k:ℕ):ℝ := -2+(k:ℝ)*annularFreqWidth j
def annularFreqCell (j k:ℕ):Set ℝ := Ico (annularFreqLeft j k) (annularFreqLeft j (k+1))

theorem annularFreqWidth_pos (j:ℕ):0<annularFreqWidth j:=by unfold annularFreqWidth;positivity
theorem annularFreqWidth_succ (j:ℕ):annularFreqWidth (j+1)=annularFreqWidth j/2:=by
  unfold annularFreqWidth;rw[pow_succ];ring
theorem annularFreqLeft_even (j k:ℕ):annularFreqLeft (j+1) (2*k)=annularFreqLeft j k:=by
  unfold annularFreqLeft;rw[annularFreqWidth_succ];push_cast;ring
theorem annularFreqLeft_odd (j k:ℕ):
    annularFreqLeft (j+1) (2*k+1)=annularFreqLeft j k+annularFreqWidth j/2:=by
  unfold annularFreqLeft;rw[annularFreqWidth_succ];push_cast;ring
theorem annularFreqLeft_mono (j:ℕ):Monotone (annularFreqLeft j):=by
  intro k l h
  unfold annularFreqLeft
  exact add_le_add_right (mul_le_mul_of_nonneg_right (show (k:ℝ)≤(l:ℝ) by exact_mod_cast h)
    (annularFreqWidth_pos _).le) _
theorem annularFreqCell_measurable (j k:ℕ):MeasurableSet (annularFreqCell j k):=measurableSet_Ico
theorem annularFreqCell_split (j k:ℕ):
    annularFreqCell j k=annularFreqCell (j+1) (2*k)∪annularFreqCell (j+1) (2*k+1):=by
  unfold annularFreqCell
  rw[annularFreqLeft_even,show 2*k+1+1=2*(k+1) by omega,annularFreqLeft_even]
  ext x
  simp only [mem_union,mem_Ico]
  constructor
  · intro h
    by_cases hm:x<annularFreqLeft (j+1) (2*k+1)
    · exact Or.inl ⟨h.1,hm⟩
    · exact Or.inr ⟨le_of_not_gt hm,h.2⟩
  · intro h
    have hl:annularFreqLeft j k≤annularFreqLeft (j+1) (2*k+1):=by
      rw[←annularFreqLeft_even j k];exact annularFreqLeft_mono _ (by omega)
    have hr:annularFreqLeft (j+1) (2*k+1)≤annularFreqLeft j (k+1):=by
      rw[←annularFreqLeft_even j (k+1)];exact annularFreqLeft_mono _ (by omega)
    rcases h with h|h
    · exact ⟨h.1,h.2.trans_le hr⟩
    · exact ⟨hl.trans h.1,h.2⟩

theorem annularFreqCell_disjoint (j:ℕ) {k l:ℕ} (h:k<l):
    Disjoint (annularFreqCell j k) (annularFreqCell j l):=by
  rw [Set.disjoint_left]
  intro x hx hy
  exact (not_le_of_gt hx.2) ((annularFreqLeft_mono j (show k+1≤l by omega)).trans hy.1)

def annularFreqIntegral (F:ℝ→ℂ)(j k:ℕ):ℂ:=∫x in annularFreqCell j k,F x

theorem annularFreqIntegral_split (F:ℝ→ℂ)(hF:Integrable F)(j k:ℕ) :
    annularFreqIntegral F j k=annularFreqIntegral F (j+1) (2*k)+annularFreqIntegral F (j+1) (2*k+1):=by
  unfold annularFreqIntegral
  rw[annularFreqCell_split j k]
  exact setIntegral_union (annularFreqCell_disjoint _ (by omega))
    (annularFreqCell_measurable _ _) hF.integrableOn hF.integrableOn

/-- Exact finite Fourier projection telescope for a concrete integrable
frequency density; no abstract child relation remains. -/
theorem annularFreqIntegral_telescope (F:ℝ→ℂ)(hF:Integrable F)(J:ℕ):
    annularM 1 (annularFreqIntegral F 0)≤annularM (2^J) (annularFreqIntegral F J)+
      4*∑j∈Finset.range J,annularD (2^(j+1)) (annularFreqIntegral F (j+1)):=by
  simpa using annular_actual_dyadic_telescope (annularFreqIntegral F) 1 J
    (fun j _ k _=>annularFreqIntegral_split F hF j k)

end
end R532
