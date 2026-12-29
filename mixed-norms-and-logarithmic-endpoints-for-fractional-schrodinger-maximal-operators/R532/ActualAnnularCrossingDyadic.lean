module
public import R532.ActualAnnularCrossingCombinatorics
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace R532
open scoped BigOperators
noncomputable section

def annularAdjacentValues (n:ℕ) (v:ℕ→ℂ) : Finset ℝ :=
  {0} ∪ (Finset.range n).image (fun k=>‖v k‖) ∪
    (Finset.range (n-1)).image (fun k=>‖v k+v (k+1)‖)

def annularSeparatedValues (n:ℕ) (v:ℕ→ℂ) : Finset ℝ :=
  {0} ∪ (Finset.range (n-2)).image (fun k=> min ‖v k‖ ‖v (k+2)‖) ∪
    (Finset.range (n-3)).image (fun k=> min ‖v k‖ ‖v (k+3)‖)

theorem annularAdjacent_nonempty (n:ℕ) (v:ℕ→ℂ) :
    (annularAdjacentValues n v).Nonempty := ⟨0,by simp [annularAdjacentValues]⟩
theorem annularSeparated_nonempty (n:ℕ) (v:ℕ→ℂ) :
    (annularSeparatedValues n v).Nonempty := ⟨0,by simp [annularSeparatedValues]⟩
def annularM (n:ℕ) (v:ℕ→ℂ) : ℝ :=
  (annularAdjacentValues n v).max' (annularAdjacent_nonempty n v)
def annularD (n:ℕ) (v:ℕ→ℂ) : ℝ :=
  (annularSeparatedValues n v).max' (annularSeparated_nonempty n v)
theorem annularM_nonneg (n:ℕ) (v:ℕ→ℂ) : 0≤annularM n v :=
  Finset.le_max' _ _ (by simp [annularAdjacentValues])
theorem annularD_nonneg (n:ℕ) (v:ℕ→ℂ) : 0≤annularD n v :=
  Finset.le_max' _ _ (by simp [annularSeparatedValues])
theorem annularM_single (n:ℕ) (v:ℕ→ℂ) (k:ℕ) (hk:k<n):
    ‖v k‖≤annularM n v := by
  apply Finset.le_max'
  simp only [annularAdjacentValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
  exact Or.inl (Or.inr ⟨k,hk,rfl⟩)
theorem annularM_pair (n:ℕ) (v:ℕ→ℂ) (k:ℕ) (hk:k+1<n):
    ‖v k+v (k+1)‖≤annularM n v := by
  apply Finset.le_max'
  simp only [annularAdjacentValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
  exact Or.inr ⟨k,by omega,rfl⟩
theorem annularD_pair2 (n:ℕ) (v:ℕ→ℂ) (k:ℕ) (hk:k+2<n):
    min ‖v k‖ ‖v (k+2)‖≤annularD n v := by
  apply Finset.le_max'
  simp only [annularSeparatedValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
  exact Or.inl (Or.inr ⟨k,by omega,rfl⟩)
theorem annularD_pair3 (n:ℕ) (v:ℕ→ℂ) (k:ℕ) (hk:k+3<n):
    min ‖v k‖ ‖v (k+3)‖≤annularD n v := by
  apply Finset.le_max'
  simp only [annularSeparatedValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
  exact Or.inr ⟨k,by omega,rfl⟩

/-- Maxima over all actual children, not a fixed pair selected in advance. -/
theorem annularM_refine (n:ℕ) (u v:ℕ→ℂ)
    (h:∀k<n,u k=v (2*k)+v (2*k+1)) :
    annularM n u≤annularM (2*n) v+4*annularD (2*n) v := by
  change (annularAdjacentValues n u).max' _ ≤ annularM (2*n) v+4*annularD (2*n) v
  apply Finset.max'_le
  intro a ha
  simp only [annularAdjacentValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
    Finset.mem_range] at ha
  rcases ha with (rfl|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩
  · have H:=annularM_nonneg (2*n) v
    have H':=annularD_nonneg (2*n) v
    linarith
  · rw [h k hk]
    have H:=annularM_pair (2*n) v (2*k) (by omega)
    exact annular_two_child _ _ _ _ (annularD_nonneg _ _) H
  · rw [h k (by omega),h (k+1) (by omega)]
    have h2:2*(k+1)=2*k+2:=by omega
    have h3:2*(k+1)+1=2*k+3:=by omega
    rw [h3,h2]
    have H:=annular_four_child (v (2*k)) (v (2*k+1)) (v (2*k+2)) (v (2*k+3))
      (annularD (2*n) v) (annularM (2*n) v) (annularD_nonneg _ _)
      (annularD_pair2 (2*n) v (2*k) (by omega))
      (annularD_pair3 (2*n) v (2*k) (by omega))
      (by convert annularD_pair2 (2*n) v (2*k+1) (by omega) using 1)
      (annularM_pair (2*n) v (2*k) (by omega))
      (by convert annularM_pair (2*n) v (2*k+1) (by omega) using 1)
      (by convert annularM_pair (2*n) v (2*k+2) (by omega) using 1)
    simpa only [add_assoc] using H

end
end R532
