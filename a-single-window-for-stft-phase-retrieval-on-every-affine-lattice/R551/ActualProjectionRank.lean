module
public import R551.ActualFieldProjection
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
noncomputable section
namespace R551
open Set
open scoped BigOperators

abbrev ProjectionRows (d : ℕ) := Sum (Fin (2*d)) (Fin (2*d))→ℝ

def projectionSlope {d : ℕ} (p : Fin (3*d)→ℕ) : Option (Fin (3*d))→ℝ
  | none => 0
  | some i => Real.sqrt (p i)

def projectionLeft {d : ℕ} (k : Fin (2*d)→ℝ) : ProjectionRows d := Sum.elim k 0

def projectionRight {d : ℕ} (k : Fin (2*d)→ℝ) : ProjectionRows d := Sum.elim 0 k

def projectionRow {d : ℕ} (k : Fin (2*d)→ℝ) (c : ℝ) : ProjectionRows d :=
  projectionLeft k+c • projectionRight (-k)

theorem projectionRow_nonzero {d : ℕ} {k : Fin (2*d)→ℝ} (hk : k≠0) (c : ℝ) :
    projectionRow k c≠0 := by
  intro h
  apply hk
  funext i
  have he := congrFun h (Sum.inl i)
  simpa [projectionRow,projectionLeft,projectionRight] using he

theorem actual_prime_projection_rank {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Fin (3*d)→ℕ) (hp : ∀ i,Nat.Prime (p i)) (hpinj : Function.Injective p)
    (F : ProjectionRows d→ₗ[ℝ] E) (hker : Module.finrank ℝ F.ker≤3*d)
    (hinj : ∀ k : Fin (2*d)→ℝ, F (projectionLeft k)=0 → F (projectionRight k)=0 → k=0)
    (k : Option (Fin (3*d))→Fin (2*d)→ℤ) (hk : ∀ j,k j≠0)
    (hrows : ∀ j,F (projectionRow (integerCoordinates (2*d) (k j)) (projectionSlope p j))=0) : False := by
  classical
  let ι := Option (Fin (3*d))
  let v : ι→ProjectionRows d := fun j=>projectionRow (integerCoordinates (2*d) (k j)) (projectionSlope p j)
  let v' : ι→F.ker := fun j=>⟨v j,hrows j⟩
  have hli : ¬LinearIndependent ℝ v' := by
    intro h
    have hn := h.fintype_card_le_finrank
    have hc : Fintype.card ι=3*d+1 := by simp [ι]
    omega
  obtain ⟨a,ha,hn⟩ := Fintype.not_linearIndependent_iff.mp hli
  have hs : ∑ j,a j • v j=0 := by
    have h := congrArg (F.ker.subtype) ha
    simpa [v'] using h
  have hsome : ∃ i : Fin (3*d), a (some i)≠0 := by
    by_contra! h
    obtain ⟨j,hj⟩ := hn
    cases j with
    | some i => exact hj (h i)
    | none =>
      have hsum : ∑ j,a j • v j=a none • v none := by
        apply Finset.sum_eq_single none
        · intro j _ hj'; cases j with
          | none=>exact (hj' rfl).elim
          | some i=>simp [h i]
        · simp
      rw [hsum] at hs
      have hv : v none=0 := (smul_eq_zero.mp hs).resolve_left hj
      apply projectionRow_nonzero (c:=projectionSlope p none) _ hv
      intro he
      apply hk none
      funext i
      have hh := congrFun he i
      change ((k none i:ℤ):ℝ)=0 at hh
      exact_mod_cast hh
  obtain ⟨i,hai⟩ := hsome
  let S := (Finset.univ.erase i).image p
  have hS : ∀ j∈S,Nat.Prime j := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact hp l
  have hpi : p i∉S := by
    intro hi
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hi
    exact (Finset.ne_of_mem_erase hl) (hpinj he)
  obtain ⟨K,hK⟩ := primeField_exists S hS
  have hroot := primeField_new_root hK (hp i) hpi
  have hothers : ∀ j≠some i,∀ t,v j t∈K := by
    intro j hj t
    cases j with
    | none =>
      cases t <;> simp [v,projectionRow,projectionSlope,projectionLeft,projectionRight,integerCoordinates]
    | some l =>
      have hl : l≠i := fun he=>hj (congrArg some he)
      have hmem : p l∈S := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩,rfl⟩
      have hrootl := hK.1 (p l) hmem
      cases t with
      | inl t=>simp [v,projectionRow,projectionLeft,projectionRight,integerCoordinates]
      | inr t=>
        simpa [v,projectionRow,projectionSlope,projectionLeft,projectionRight,integerCoordinates] using
          K.mul_mem hrootl (K.neg_mem (intCast_mem K (k (some l) t)))
  let u := projectionLeft (integerCoordinates (2*d) (k (some i)))
  let w := projectionRight (-integerCoordinates (2*d) (k (some i)))
  have hu : ∀ t,u t∈K := by intro t; cases t <;> simp [u,projectionLeft,integerCoordinates]
  have hw : ∀ t,w t∈K := by intro t; cases t <;> simp [w,projectionRight,integerCoordinates]
  have hvi : v (some i)=u+Real.sqrt (p i) • w := rfl
  have hspan := field_component_in_span K hroot (some i) v u w hothers hu hw hvi a hai hs
  have hsub : Submodule.span ℝ (v '' {j | j≠some i})≤F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact hrows j
  have hw0 : F w=0 := hsub hspan
  have hu0 : F u=0 := by
    have hh := hrows (some i)
    change F (v (some i))=0 at hh
    rw [hvi,map_add,map_smul,hw0,smul_zero,add_zero] at hh
    exact hh
  have hw' : w=-projectionRight (integerCoordinates (2*d) (k (some i))) := by
    ext t; cases t <;> simp [w,projectionRight]
  rw [hw',map_neg,neg_eq_zero] at hw0
  have hzero := hinj _ hu0 hw0
  apply hk (some i)
  funext t
  have hh := congrFun hzero t
  change ((k (some i) t:ℤ):ℝ)=0 at hh
  exact_mod_cast hh

end R551
