module
public import R551.ActualClosedSubgroupLine
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem discrete_subgroup_integer_functional [Nontrivial E] (H : AddSubgroup E)
    [DiscreteTopology H] :
    ∃ f : E→ₗ[ℝ]ℝ, f≠0 ∧ ∀ x∈H,∃ z : ℤ,f x=z := by
  classical
  let L : Submodule ℤ E := H.toIntSubmodule
  letI : DiscreteTopology L := inferInstanceAs (DiscreteTopology H)
  let S := Submodule.span ℝ (L:Set E)
  by_cases hs : S=⊤
  · letI : IsZLattice ℝ L := ⟨hs⟩
    let b := Module.Free.chooseBasis ℤ L
    let c := b.ofZLatticeBasis ℝ L
    have hn : Nonempty (Module.Free.ChooseBasisIndex ℤ L) := by
      by_contra! h
      obtain ⟨x,hx⟩ := exists_ne (0:E)
      apply hx
      apply c.repr.injective
      ext i
      exact (h.false i).elim
    let i := Classical.choice hn
    refine ⟨c.coord i,?_,?_⟩
    · intro he
      have hh := DFunLike.congr_fun he (c i)
      simp [Module.Basis.coord] at hh
    · intro x hx
      let u : L := ⟨x,hx⟩
      exact ⟨b.repr u i,b.ofZLatticeBasis_repr_apply ℝ L u i⟩
  · obtain ⟨f,hfn,hf⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hs)
    exact ⟨f,hfn,fun x hx=>⟨0,by simpa using hf (Submodule.subset_span (s:=(L:Set E)) hx)⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def subgroupLineSpace (H : AddSubgroup V) : Submodule ℝ V where
  carrier := {x | ∀ a : ℝ,a • x∈H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a
    rw [smul_add]
    exact H.add_mem (hx a) (hy a)
  smul_mem' := by
    intro a x hx b
    rw [smul_smul]
    exact hx _

theorem subgroupLineSpace_le (H : AddSubgroup V) : (subgroupLineSpace H:Set V)⊆H :=
  fun x hx=>by simpa using hx 1

theorem closed_subgroup_integer_functional (H : AddSubgroup V)
    (hH : IsClosed (H:Set V)) (hproper : (H:Set V)≠univ) :
    ∃ f : V→ₗ[ℝ]ℝ, f≠0 ∧ ∀ x∈H,∃ z : ℤ,f x=z := by
  classical
  let S := subgroupLineSpace H
  have hSt : S≠⊤ := by
    intro h
    apply hproper
    apply eq_univ_of_forall
    intro x
    exact subgroupLineSpace_le H (show x∈S by simp [h])
  have hbot : Sᗮ≠⊥ := fun h=>hSt (Submodule.orthogonal_eq_bot_iff.mp h)
  letI : Nontrivial ↥Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr hbot
  let G : AddSubgroup ↥Sᗮ := H.comap Sᗮ.subtype.toAddMonoidHom
  have hGclosed : IsClosed (G:Set ↥Sᗮ) := hH.preimage continuous_subtype_val
  have hdisc : DiscreteTopology G := by
    by_contra hn
    obtain ⟨u,hu,hl⟩ := closed_nondiscrete_subgroup_line G hGclosed hn
    have hm : (u:V)∈S := by
      intro a
      exact hl a
    have hh : (u:V)∈S⊓Sᗮ := ⟨hm,u.property⟩
    have hzero : (u:V)=0 := by
      rw [S.isCompl_orthogonal.inf_eq_bot] at hh
      exact hh
    have hun : u=0 := Subtype.ext hzero
    simp [hun] at hu
  letI : DiscreteTopology G := hdisc
  obtain ⟨f,hfn,hf⟩ := discrete_subgroup_integer_functional G
  let P := Sᗮ.orthogonalProjectionOnto.toLinearMap
  refine ⟨f.comp P,?_,?_⟩
  · intro hz
    apply hfn
    ext x
    have h := DFunLike.congr_fun hz (x:V)
    have hP : P x=x := Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self x
    change f (P x)=0 at h
    simpa [hP] using h
  · intro x hx
    have hproj : (↑(P x):V)=x-S.starProjection x := by
      have h1 := S.sub_starProjection_mem_orthogonal x
      change Sᗮ.starProjection x=x-S.starProjection x
      have he := S.starProjection_add_starProjection_orthogonal x
      exact eq_sub_of_add_eq (by simpa [add_comm] using he)
    have hmem : P x∈G := by
      change (↑(P x):V)∈H
      rw [hproj]
      exact H.sub_mem hx (subgroupLineSpace_le H (S.starProjection_apply_mem x))
    exact hf (P x) hmem

end R551
