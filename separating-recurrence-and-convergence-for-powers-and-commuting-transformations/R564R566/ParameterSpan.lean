module
public import R564R566.HilbertJumps
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory
namespace PTZ.R564R566
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

def higherDuals (D : ℝ → Set E) (u : ℝ) : Set E :=
  {x | ∃ v ∈ Ioo (0:ℝ) 1, u < v ∧ x ∈ D v}

def higherEqDuals (D : ℝ → Set E) (u : ℝ) : Set E :=
  {x | ∃ v ∈ Ioo (0:ℝ) 1, u ≤ v ∧ x ∈ D v}

def higherSpan (D : ℝ → Set E) (u : ℝ) : Submodule ℂ E :=
  (Submodule.span ℂ (higherDuals D u)).topologicalClosure

def higherEqSpan (D : ℝ → Set E) (u : ℝ) : Submodule ℂ E :=
  (Submodule.span ℂ (higherEqDuals D u)).topologicalClosure

theorem higherSpan_le (D : ℝ → Set E) (u : ℝ) :
    higherSpan D u ≤ higherEqSpan D u := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro x ⟨v,hv,hu,hx⟩
  exact ⟨v,hv,hu.le,hx⟩

theorem higherSpan_isClosed (D : ℝ → Set E) (u : ℝ) :
    IsClosed (higherSpan D u : Set E) := Submodule.isClosed_topologicalClosure _

theorem higherEqSpan_isClosed (D : ℝ → Set E) (u : ℝ) :
    IsClosed (higherEqSpan D u : Set E) := Submodule.isClosed_topologicalClosure _

theorem higherEqSpan_nested (D : ℝ → Set E) {u v : ℝ} (h : u < v) :
    higherEqSpan D v ≤ higherSpan D u := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro x ⟨t,ht,hv,hx⟩
  exact ⟨t,ht,h.trans_le hv,hx⟩

theorem higherSpan_jump_countable (D : ℝ → Set E) :
    Set.Countable {u : ℝ | higherSpan D u ≠ higherEqSpan D u} :=
  nested_jump_countable _ _ (higherSpan_le D) (higherSpan_isClosed D)
    (fun _ _ h => higherEqSpan_nested D h)

/-- The exceptional set is countable, even though the dual sets vary over all real parameters.
The lower-parameter property is only required one upper dual at a time. -/
theorem higherSpan_ae_transfer (D : ℝ → Set E) (Good : ℝ → Submodule ℂ E)
    (hClosed : ∀ u, IsClosed (Good u : Set E))
    (hLower : ∀ v ∈ Ioo (0:ℝ) 1, ∀ x ∈ D v,
       ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), u < v → x ∈ Good u)
    (hOrth : ∀ u ∈ Ioo (0:ℝ) 1, ∀ x : E, x ∈ (higherEqSpan D u)ᗮ → x ∈ Good u) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), ∀ x:E, x ∈ Good u := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have hGen : ∀ q : ℚ, ∃ S : Set E, S.Countable ∧ S ⊆ higherDuals D q ∧
      higherDuals D q ⊆ closure S := fun q =>
        exists_countable_dense_subset (higherDuals D q)
  choose S hSc hS hSd using hGen
  have hcount : ∀ q : ℚ, ∀ᵐ u ∂μ, u < (q:ℝ) → S q ⊆ Good u := by
    intro q
    have hall : ∀ x : S q, ∀ᵐ u ∂μ, u < (q:ℝ) → x.val ∈ Good u := by
      intro x
      obtain ⟨v,hv,hq,hx⟩ := hS q x.property
      filter_upwards [hLower v hv _ hx] with u hu
      exact fun huq => hu (huq.trans hq)
    letI : Countable (S q) := (hSc q).to_subtype
    have H := ae_all_iff.mpr hall
    filter_upwards [H] with u hu huq x hx
    exact hu ⟨x,hx⟩ huq
  have hAll : ∀ᵐ u ∂μ, ∀ q : ℚ, u < (q:ℝ) → S q ⊆ Good u :=
    ae_all_iff.mpr hcount
  have hJump : ∀ᵐ u ∂μ, higherSpan D u = higherEqSpan D u := by
    have hh := (higherSpan_jump_countable D).measure_zero μ
    have H : ∀ᵐ u ∂μ, u ∉ {u:ℝ | higherSpan D u ≠ higherEqSpan D u} :=
      ae_iff.mpr (by simpa using hh)
    exact H.mono (fun u hu => not_ne_iff.mp hu)
  have hInt : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hAll,hJump,hInt] with u hu hj hi
  have hMem : higherDuals D u ⊆ Good u := by
    intro x hx
    obtain ⟨v,hv,huv,hx⟩ := hx
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn huv
    have hmx : x ∈ higherDuals D (q:ℝ) := ⟨v,hv,hq2,hx⟩
    have hcl : closure (S q) ⊆ Good u := closure_minimal (hu q hq1) (hClosed u)
    exact hcl (hSd q hmx)
  have hSpan : higherSpan D u ≤ Good u := by
    unfold higherSpan
    change closure (Submodule.span ℂ (higherDuals D u) : Set E) ⊆ (Good u : Set E)
    exact closure_minimal (Submodule.span_le.mpr hMem) (hClosed u)
  have hEq : higherEqSpan D u ≤ Good u := hj ▸ hSpan
  letI : CompleteSpace (higherEqSpan D u) := (higherEqSpan_isClosed D u).isComplete.completeSpace_coe
  intro x
  obtain ⟨y,hy,z,hz,he⟩ := (higherEqSpan D u).exists_add_mem_mem_orthogonal x
  rw [he]
  exact (Good u).add_mem (hEq hy) (hOrth u hi z hz)

end PTZ.R564R566
