module
public import Mathlib
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial
open scoped ENat

variable {K R : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
variable [IsNoetherianRing R]

/-- A generic linear combination in V avoids all current lower components
at those original isolated components that have not yet been cut away. -/
theorem affine_generic_cut (V : Submodule K R)
    (I J : Ideal R) (hI : I = Ideal.span (V : Set R)) :
    ∃ g : V, ∀ Q ∈ J.minimalPrimes,
      (∃ P ∈ I.minimalPrimes, Q < P) → (g : R) ∉ Q := by
  classical
  let bad : Set (Ideal R) := { Q | Q ∈ J.minimalPrimes ∧
    ∃ P ∈ I.minimalPrimes, Q < P }
  have hb : bad.Finite :=
    J.finite_minimalPrimes_of_isNoetherianRing.subset (fun _ h => h.1)
  letI : Finite bad := hb.to_subtype
  let B (Q : bad) : Submodule K V :=
    Submodule.comap V.subtype ((Q.1 : Submodule R R).restrictScalars K)
  have hB : ∀ Q : bad, B Q ≠ ⊤ := by
    intro Q he
    obtain ⟨hQ, P, hP, hlt⟩ := Q.2
    have hVQ : (V : Set R) ⊆ Q.1 := by
      intro x hx
      have he' : (⟨x,hx⟩ : V) ∈ B Q := by rw [he]; exact Submodule.mem_top
      exact he'
    have hIQ : I ≤ Q.1 := by
      rw [hI]
      exact Ideal.span_le.2 hVQ
    have hPQ : P ≤ Q.1 := hP.2 ⟨hQ.isPrime,hIQ⟩ hlt.le
    exact (not_le_of_gt hlt) hPQ
  obtain ⟨g,hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top B hB
  refine ⟨g,fun Q hQ hP hmem => ?_⟩
  exact hg ⟨Q, hQ,hP⟩ hmem

theorem affine_span_inside (V : Submodule K R)
    (I : Ideal R) (hI : I = Ideal.span (V : Set R))
    {m : ℕ} (g : Fin m → V) :
    Ideal.span (Set.range fun i => (g i : R)) ≤ I := by
  rw [hI,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact Ideal.subset_span (g i).property

/-- After k genuine linear cuts, every strict lower local component has
height at least k. The original components stay in the enlarged zero locus. -/
theorem affine_square_cut_induction (V : Submodule K R)
    (I : Ideal R) (hI : I = Ideal.span (V : Set R)) :
    ∀ k : ℕ, ∃ g : Fin k → V,
      ∀ P ∈ I.minimalPrimes,
        ∀ Q ∈ (Ideal.span (Set.range fun i => (g i : R))).minimalPrimes,
          Q < P → (k : ℕ∞) ≤ Q.height := by
  classical
  intro k
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun _ _ _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    let J : Ideal R := Ideal.span (Set.range fun i => (g i : R))
    obtain ⟨a,ha⟩ := affine_generic_cut V I J hI
    let g' : Fin (k+1) → V := Fin.snoc g a
    refine ⟨g', ?_⟩
    intro P hP Q hQ hQP
    let J' : Ideal R := Ideal.span (Set.range fun i => (g' i : R))
    have hJJ' : J ≤ J' := by
      apply Ideal.span_le.2
      rintro _ ⟨i,rfl⟩
      apply Ideal.subset_span
      exact ⟨i.castSucc,by simp [g']⟩
    have haQ : (a : R) ∈ Q := hQ.le (Ideal.subset_span
      ⟨Fin.last k,by simp [g']⟩)
    haveI : Q.IsPrime := hQ.isPrime
    obtain ⟨S,hS,hSQ⟩ := Ideal.exists_minimalPrimes_le (hJJ'.trans hQ.le)
    have hSP : S < P := lt_of_le_of_lt hSQ hQP
    have hneq : S ≠ Q := by
      intro h
      exact ha S hS ⟨P,hP,hSP⟩ (h ▸ haQ)
    haveI : S.IsPrime := hS.isPrime
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne hSQ hneq)
    have hprev := hg P hP S hS hSP
    calc
      ((k+1 : ℕ) : ℕ∞) = (k : ℕ∞)+1 := by simp
      _ ≤ S.height+1 := add_le_add hprev le_rfl
      _ ≤ Q.height := hstep

/-- A square system of actual linear combinations preserves every original
maximal minimal prime; valid even when arbitrary other components remain. -/
theorem affine_square_reduction (V : Submodule K R)
    (I : Ideal R) (hI : I = Ideal.span (V : Set R))
    (n : ℕ) (hDim : ringKrullDim R ≤ (n : WithBot ℕ∞)) :
    ∃ g : Fin n → V, I.minimalPrimes ⊆
      (Ideal.span (Set.range fun i => (g i : R))).minimalPrimes ∪
        {P | ¬P.IsMaximal} := by
  classical
  obtain ⟨g,hg⟩ := affine_square_cut_induction V I hI n
  refine ⟨g,?_⟩
  intro P hP
  by_cases hm : P.IsMaximal
  · left
    refine ⟨⟨hP.isPrime,(affine_span_inside V I hI g).trans hP.le⟩,?_⟩
    intro Q hQ hQP
    by_contra! hn
    have hlt : Q < P := lt_of_le_of_ne hQP (fun e => hn e.ge)
    haveI : Q.IsPrime := hQ.1
    obtain ⟨S,hS,hSQ⟩ := Ideal.exists_minimalPrimes_le hQ.2
    have hSP : S < P := lt_of_le_of_lt hSQ hlt
    have hge := hg P hP S hS hSP
    haveI : S.IsPrime := hS.isPrime
    haveI : P.IsPrime := hP.isPrime
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hSP
    have hbound : P.height ≤ (n : ℕ∞) := by
      exact WithBot.coe_le_coe.mp (P.height_le_ringKrullDim_of_isPrime.trans hDim)
    have : (n : ℕ∞) + 1 ≤ (n : ℕ∞) :=
      (add_le_add hge le_rfl).trans (hstep.trans hbound)
    have hbad : n + 1 ≤ n := by exact_mod_cast this
    omega
  · exact Or.inr hm

end R533
