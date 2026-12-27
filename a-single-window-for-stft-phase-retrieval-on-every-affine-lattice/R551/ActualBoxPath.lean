module
public import R551.ActualRetainedBoxes
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

theorem good_box_cut {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (hu : DenseRange (fun j=> (u j).toLp 2 volume))
    {R : ℝ} (hR : 0≤R) {A : BoxOp d} (hA : A.IsInvertible)
    (hgood : RetrievesPhase (boxSample K w k A)) (U : Set (BoxOp d))
    (hU : IsOpen U) (hAU : A∈U) {m : ℕ} (hm : 0<m) :
    ∃ J : RationalBox d, A∈interior J.carrier ∧ J.carrier⊆U ∧ retainedBox K w e k u R m J := by
  obtain ⟨N,hN,hn⟩ := (gram_hierarchy e _).mp hgood m hm
  have hNp : (0:ℝ)<N := by exact_mod_cast (hm.trans_le hN)
  let G : Set (BoxOp d) := {B | gramValue e (boxSample K w k B) m N (1/(N:ℝ))<1/(m:ℝ)}
  have hG : IsOpen G := gram_strict_open e (boxSample K w k) (boxSample_continuous K w k) _ _
    (by positivity) _
  let I : Set (BoxOp d) := {B | B.IsInvertible}
  have hI : IsOpen I := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hopen : IsOpen (U∩G∩I) := (hU.inter hG).inter hI
  have hmem : A∈U∩G∩I := ⟨⟨hAU,hn⟩,hA⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu w (1/(8*(N:ℝ))) (by positivity)
  rw [dist_eq_norm] at hi
  let D := boxL k N*(gradientL2 (u i)+R*‖w‖)
  have hD : 0≤D := mul_nonneg (boxL_nonneg k N) (add_nonneg (gradientL2_nonneg _) (mul_nonneg hR (norm_nonneg _)))
  let ε : ℝ := min ((2:ℝ)⁻¹^m/4) (1/(8*(N:ℝ)*(D+1)))
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  obtain ⟨J,hJA,hJU,hδ⟩ := box_in_small_neighborhood A _ hopen hmem hε
  have hcent := hJU J.center_mem
  refine ⟨J,hJA,fun B hB=>(hJU hB).1.1,?_,?_,N,hN,i,hcent.1.2,?_⟩
  · exact fun B hB=>(hJU hB).2
  · intro B hB C hC
    have h1 := J.dist_le hB hC
    have h2 := hδ.trans_le (min_le_left _ _)
    have h3 : 0≤(2:ℝ)⁻¹^m := by positivity
    linarith
  · have hδ' := hδ.trans_le (min_le_right _ _)
    have hδ'' := (lt_div_iff₀ (by positivity : 0<8*(N:ℝ)*(D+1))).mp hδ'
    have hi' := (lt_div_iff₀ (by positivity : 0<8*(N:ℝ))).mp hi
    apply (lt_div_iff₀ hNp).2
    have hpos := mul_nonneg J.delta_nonneg hNp.le
    rw [mul_assoc J.delta]
    change 2*(2*‖w-(u i).toLp 2 volume‖+J.delta*D)*(N:ℝ)<1
    nlinarith

theorem good_parameter_nested_path {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (hu : DenseRange (fun j=> (u j).toLp 2 volume))
    {R : ℝ} (hR : 0≤R) {A : BoxOp d} (hA : A.IsInvertible)
    (hgood : RetrievesPhase (boxSample K w k A)) :
    ∃ J : ℕ→RationalBox d, (∀ n, retainedBox K w e k u R (n+1) (J n)) ∧
      ∀ n,(J (n+1)).carrier⊆(J n).carrier := by
  classical
  let B (n : ℕ) := {J : RationalBox d // A∈interior J.carrier ∧ retainedBox K w e k u R (n+1) J}
  have h0 : Nonempty (B 0) := by
    obtain ⟨J,hJ,_,hret⟩ := good_box_cut K w e k u hu hR hA hgood univ isOpen_univ
      (mem_univ _) (m:=1) (by decide)
    exact ⟨⟨J,hJ,hret⟩⟩
  have hstep (n : ℕ) (J : B n) : ∃ J' : B (n+1), J'.1.carrier⊆J.1.carrier := by
    obtain ⟨J',hJ',hsub,hret⟩ := good_box_cut K w e k u hu hR hA hgood
      (interior J.1.carrier) isOpen_interior J.2.1 (m:=n+1+1) (by omega)
    exact ⟨⟨J',hJ',hret⟩,hsub.trans interior_subset⟩
  let p : ∀ n, B n := Nat.rec (Classical.choice h0) (fun n J=>Classical.choose (hstep n J))
  exact ⟨fun n=>(p n).1,fun n=>(p n).2.2,fun n=>Classical.choose_spec (hstep n (p n))⟩

/-- Exact full nested rational box equivalence for the actual restricted L² signal space. -/
theorem literal_nested_boxes {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (hu : DenseRange (fun j=> (u j).toLp 2 volume))
    {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R) :
    (∃ A : BoxOp d, A.IsInvertible ∧ supportedRetrieval K w (fun j=>A (integerCoordinates (2*d) (k j)))) ↔
    ∃ J : ℕ→RationalBox d, (∀ n, retainedBox K w e k u R (n+1) (J n)) ∧
      ∀ n,(J (n+1)).carrier⊆(J n).carrier := by
  constructor
  · rintro ⟨A,hA,hgood⟩
    exact good_parameter_nested_path K w e k u hu hR hA ((supportedRetrieval_iff K w (Lp.memLp w) _).mp hgood)
  · rintro ⟨J,hJ,hNest⟩
    obtain ⟨A,hA,_,hgood⟩ := retainedBox_path_good K w e k u hR hK J hJ hNest
    exact ⟨A,hA,(supportedRetrieval_iff K w (Lp.memLp w) _).mpr hgood⟩

end R551
