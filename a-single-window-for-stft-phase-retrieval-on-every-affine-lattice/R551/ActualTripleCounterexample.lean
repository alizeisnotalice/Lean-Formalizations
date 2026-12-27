module
public import R551.ActualPrimeProjection
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology
open scoped BigOperators

def tripleA {d : ℕ} (s : Fin d→Fin 3→ℝ) (i : Fin d) := s i 2-s i 1
def tripleB {d : ℕ} (s : Fin d→Fin 3→ℝ) (i : Fin d) := s i 0-s i 2

def tripleTransform {d : ℕ} (s : Fin d→Fin 3→ℝ) :
    AffineSpace d→ₗ[ℝ](Fin d ⊕ Fin d→ℝ) where
  toFun z := Sum.elim (fun i=>tripleA s i*(z.2 i+s i 0*z.1 i))
    (fun i=>tripleB s i*(z.2 i+s i 1*z.1 i))
  map_add' z z' := by
    funext i
    cases i <;> simp [tripleA,tripleB] <;> ring
  map_smul' c z := by
    funext i
    cases i <;> simp [tripleA,tripleB] <;> ring

theorem tripleTransform_injective {d : ℕ} (s : Fin d→Fin 3→ℝ)
    (hs : ∀ i,Function.Injective (s i)) : Function.Injective (tripleTransform s) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  change tripleTransform s z=0 at hz
  have hpair (i : Fin d) : z.1 i=0 ∧ z.2 i=0 := by
    have h1 := congrFun hz (Sum.inl i)
    have h2 := congrFun hz (Sum.inr i)
    change tripleA s i*(z.2 i+s i 0*z.1 i)=0 at h1
    change tripleB s i*(z.2 i+s i 1*z.1 i)=0 at h2
    have hA : tripleA s i≠0 := sub_ne_zero.mpr (fun he=>by have h:=hs i he; omega)
    have hB : tripleB s i≠0 := sub_ne_zero.mpr (fun he=>by have h:=hs i he; omega)
    have hC : s i 0-s i 1≠0 := sub_ne_zero.mpr (fun h=>by have he:=hs i h; omega)
    have ha := (mul_eq_zero.mp h1).resolve_left hA
    have hb := (mul_eq_zero.mp h2).resolve_left hB
    have he : (s i 0-s i 1)*z.1 i=0 := by nlinarith
    have hzero := (mul_eq_zero.mp he).resolve_left hC
    exact ⟨hzero,by simpa [hzero] using ha⟩
  apply Prod.ext
  · ext i; exact (hpair i).1
  · ext i; exact (hpair i).2

def tripleTransformEquiv {d : ℕ} (s : Fin d→Fin 3→ℝ) (hs : ∀ i,Function.Injective (s i)) :
    AffineSpace d≃ₗ[ℝ](Fin d ⊕ Fin d→ℝ) :=
  LinearEquiv.ofBijective (tripleTransform s) ⟨tripleTransform_injective s hs,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [AffineSpace,Module.finrank_prod])).mp (tripleTransform_injective s hs)⟩

def tripleReindex (d : ℕ) : (Fin d ⊕ Fin d) ≃ Fin (2*d) :=
  Fintype.equivOfCardEq (by simp; omega)

def tripleLattice {d : ℕ} (s : Fin d→Fin 3→ℝ) (hs : ∀ i,Function.Injective (s i)) :
    AffineCoords d ≃L[ℝ] AffineSpace d :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (tripleReindex d)).trans (tripleTransformEquiv s hs).symm).toContinuousLinearEquiv

theorem tripleLattice_transform {d : ℕ} (s : Fin d→Fin 3→ℝ) (hs : ∀ i,Function.Injective (s i))
    (k : Fin (2*d)→ℤ) (i : Fin d ⊕ Fin d) :
    tripleTransform s (tripleLattice s hs (integerCoordinates (2*d) k)) i = k (tripleReindex d i) := by
  change tripleTransformEquiv s hs ((tripleTransformEquiv s hs).symm
    (LinearEquiv.funCongrLeft ℝ ℝ (tripleReindex d) (integerCoordinates (2*d) k))) i=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem not_dense_of_integer_valued {α : Type*} (f : α→ℝ)
    (hf : ∀ n,∃ z : ℤ,f n=z) : ¬DenseRange f := by
  intro h
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp h (1/2) (1/4) (by norm_num)
  obtain ⟨z,hz⟩ := hf n
  rw [Real.dist_eq,hz,abs_lt] at hn
  have hp : 0<z := by exact_mod_cast (show (0:ℝ)<z by linarith [hn.2])
  have hq : z<1 := by exact_mod_cast (show (z:ℝ)<1 by linarith [hn.1])
  omega

theorem projected_coordinate_not_dense {d : ℕ} (A : AffineCoords d≃L[ℝ]AffineSpace d)
    (c a₀ : ℝ) (ha₀ : a₀≠0) (i : Fin d)
    (h : ∀ k,∃ z : ℤ,a₀*(projectedLattice A 0 c k) i=z) :
    ¬DenseRange (projectedLattice A 0 c) := by
  intro hd
  let F (v : Space d) := a₀*v i
  have hF : Continuous F := continuous_const.mul (PiLp.continuous_apply _ _ i)
  have hsurj : Function.Surjective F := by
    intro x
    refine ⟨EuclideanSpace.single i (x/a₀),?_⟩
    simp [F,PiLp.single_apply,ha₀]
    field_simp
  exact not_dense_of_integer_valued _ h (hsurj.denseRange.comp hd hF)

theorem tripleLattice_not_dense {d : ℕ} (s : Fin d→Fin 3→ℝ)
    (hs : ∀ i,Function.Injective (s i)) (i : Fin d) (j : Fin 3) :
    ¬DenseRange (projectedLattice (tripleLattice s hs) 0 (s i j)) := by
  have hA : tripleA s i≠0 := sub_ne_zero.mpr (fun he=>by have h:=hs i he; omega)
  have hB : tripleB s i≠0 := sub_ne_zero.mpr (fun he=>by have h:=hs i he; omega)
  have hC : tripleA s i+tripleB s i≠0 := by
    intro h
    have he : s i 0=s i 1 := by dsimp [tripleA,tripleB] at h; linarith
    have h' := hs i he
    omega
  fin_cases j
  · apply projected_coordinate_not_dense _ _ _ hA i
    intro k
    refine ⟨k (tripleReindex d (Sum.inl i)),?_⟩
    simpa [projectedLattice,projectionMap,tripleTransform,add_comm] using tripleLattice_transform s hs k (Sum.inl i)
  · apply projected_coordinate_not_dense _ _ _ hB i
    intro k
    refine ⟨k (tripleReindex d (Sum.inr i)),?_⟩
    simpa [projectedLattice,projectionMap,tripleTransform,add_comm] using tripleLattice_transform s hs k (Sum.inr i)
  · apply projected_coordinate_not_dense _ _ _ hC i
    intro k
    refine ⟨k (tripleReindex d (Sum.inl i))+k (tripleReindex d (Sum.inr i)),?_⟩
    have h1 := tripleLattice_transform s hs k (Sum.inl i)
    have h2 := tripleLattice_transform s hs k (Sum.inr i)
    change tripleA s i*((tripleLattice s hs (integerCoordinates (2*d) k)).2 i+
      s i 0*(tripleLattice s hs (integerCoordinates (2*d) k)).1 i)=_ at h1
    change tripleB s i*((tripleLattice s hs (integerCoordinates (2*d) k)).2 i+
      s i 1*(tripleLattice s hs (integerCoordinates (2*d) k)).1 i)=_ at h2
    simp only [projectedLattice,map_zero,add_zero,projectionMap,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Int.cast_add]
    dsimp [tripleA,tripleB] at h1 h2 ⊢
    nlinarith

theorem literal_projection_optimal {d : ℕ} (S : Finset ℝ) (hS : S.card≤3*d) :
    ∃ A : AffineCoords d≃L[ℝ]AffineSpace d, ∀ c∈S, ¬DenseRange (projectedLattice A 0 c) := by
  obtain ⟨T,hST,hcard⟩ := Infinite.exists_superset_card_eq S (3*d) hS
  let e : (Fin d × Fin 3) ≃ ↥T := Fintype.equivOfCardEq (by simp [hcard]; omega)
  let s (i : Fin d) (j : Fin 3) : ℝ := (e (i,j):ℝ)
  have hs : ∀ i,Function.Injective (s i) := by
    intro i j j' h
    have he := e.injective (Subtype.ext h)
    exact congrArg Prod.snd he
  refine ⟨tripleLattice s hs,fun c hc=>?_⟩
  obtain ⟨⟨i,j⟩,he⟩ := e.surjective ⟨c,hST hc⟩
  have h : s i j=c := congrArg Subtype.val he
  rw [←h]
  exact tripleLattice_not_dense s hs i j

end R551
