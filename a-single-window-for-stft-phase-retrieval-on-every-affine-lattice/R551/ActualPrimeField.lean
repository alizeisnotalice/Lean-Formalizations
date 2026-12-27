module
public import R551.ActualQuadraticField
@[expose] public section
noncomputable section
namespace R551
open Set
open scoped BigOperators

def PrimeFieldInvariant (S : Finset ℕ) (K : Subfield ℝ) : Prop :=
  (∀ p∈S, Real.sqrt p∈K) ∧
  ∀ q : ℕ, Nat.Prime q → q∉S → ∀ a : ℚ, ∀ x∈K,
    x^2=(a:ℝ) → Even (padicValRat q a)

theorem primeField_empty : PrimeFieldInvariant ∅ (Rat.castHom ℝ).fieldRange := by
  refine ⟨by simp,?_⟩
  intro q hq _ a x hx h
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨b,rfl⟩ := RingHom.mem_fieldRange.mp hx
  have he : b^2=a := by change (b:ℝ)^2=(a:ℝ) at h; exact_mod_cast h
  rw [←he,padicValRat.pow]
  exact ⟨padicValRat q b,by ring⟩

theorem primeField_new_root {S : Finset ℕ} {K : Subfield ℝ}
    (hK : PrimeFieldInvariant S K) {p : ℕ} (hp : Nat.Prime p) (hpS : p∉S) :
    Real.sqrt p∉K := by
  intro h
  have hv := hK.2 p hp hpS (p:ℚ) (Real.sqrt p) h
    (by rw [Real.sq_sqrt (by positivity : (0:ℝ)≤p)]; norm_cast)
  rw [padicValRat.self hp.one_lt] at hv
  obtain ⟨v,hv⟩ := hv
  omega

theorem primeField_insert {S : Finset ℕ} {K : Subfield ℝ}
    (hK : PrimeFieldInvariant S K) {p : ℕ} (hp : Nat.Prime p) (hpS : p∉S) :
    ∃ L : Subfield ℝ, PrimeFieldInvariant (insert p S) L := by
  classical
  let r := Real.sqrt p
  have hrr : r^2=(p:ℝ) := Real.sq_sqrt (by positivity)
  have hrin : r^2∈K := hrr.symm ▸ natCast_mem K p
  have hrout : r∉K := primeField_new_root hK hp hpS
  let L := quadraticField K r hrin hrout
  have hKL : K≤L := quadraticField_le
  refine ⟨L,⟨?_,?_⟩⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hqS
    · exact quadraticField_root
    · exact hKL (hK.1 q hqS)
  · intro q hq hqS a x hx hxa
    letI : Fact (Nat.Prime q) := ⟨hq⟩
    have hqp : q≠p := fun he=>hqS (Finset.mem_insert.mpr (Or.inl he))
    have hqS' : q∉S := fun h=>hqS (Finset.mem_insert_of_mem h)
    have hx2 : x^2∈K := hxa.symm ▸ SubfieldClass.ratCast_mem K a
    rcases quadraticField_square_split hx hx2 with hxK|⟨b,hb,he⟩
    · exact hK.2 q hq hqS' a x hxK hxa
    · by_cases ha : a=0
      · subst a; simp
      have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
      have hb2 : b^2=((a/(p:ℚ):ℚ):ℝ) := by
        push_cast
        apply (eq_div_iff (by exact_mod_cast hp.ne_zero : (p:ℝ)≠0)).2
        rw [he] at hxa
        nlinarith [show (b*r)^2=b^2*r^2 by ring]
      have hbval := hK.2 q hq hqS' (a/(p:ℚ)) b hb hb2
      have hvp : padicValRat q (p:ℚ)=0 := by
        have hdvd : ¬q∣p := fun h=>hqp ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp h).symm
        simp [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd hdvd]
      rw [padicValRat.div ha hp0,hvp,sub_zero] at hbval
      exact hbval

theorem primeField_exists (S : Finset ℕ) (hS : ∀ p∈S,Nat.Prime p) :
    ∃ K : Subfield ℝ, PrimeFieldInvariant S K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,primeField_empty⟩
  | @insert p S hpS ih =>
    obtain ⟨K,hK⟩ := ih (fun q hq=>hS q (Finset.mem_insert_of_mem hq))
    exact primeField_insert hK (hS p (Finset.mem_insert_self _ _)) hpS

end R551
