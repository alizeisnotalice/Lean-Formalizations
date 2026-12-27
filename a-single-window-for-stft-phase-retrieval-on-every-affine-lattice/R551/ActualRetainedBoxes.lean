module
public import R551.ActualApproximateGram
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

def boxIndexNorm {d : ℕ} (k : Fin (2*d) → ℤ) : ℝ≥0 :=
  ‖(WithLp.toLp 2 (integerCoordinates (2*d) k) : EuclideanSpace ℝ (Fin (2*d)))‖₊

def boxL {d : ℕ} (k : ℕ→Fin (2*d)→ℤ) (N : ℕ) : ℝ :=
  ((Finset.range N).sup fun j=>boxIndexNorm (k j) : ℝ≥0)

theorem boxL_nonneg {d : ℕ} (k : ℕ→Fin (2*d)→ℤ) (N : ℕ) : 0≤boxL k N :=
  NNReal.zero_le_coe

theorem integerCoordinates_norm_le_boxL {d : ℕ} (k : ℕ→Fin (2*d)→ℤ)
    {N j : ℕ} (hj : j<N) : ‖integerCoordinates (2*d) (k j)‖≤boxL k N := by
  have h : boxIndexNorm (k j) ≤ (Finset.range N).sup (fun j=>boxIndexNorm (k j)) :=
    Finset.le_sup (f:=fun j=>boxIndexNorm (k j)) (Finset.mem_range.mpr hj)
  unfold boxL
  apply le_trans _ (NNReal.coe_le_coe.mpr h)
  apply (pi_norm_le_iff_of_nonneg (NNReal.zero_le_coe (q:=boxIndexNorm (k j)))).mpr
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 (integerCoordinates (2*d) (k j))) i

def boxSample {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (k : ℕ→Fin (2*d)→ℤ) (A : BoxOp d) (j : ℕ) : SupportHilbert K :=
  supportedSample K w (Lp.memLp w) (A (integerCoordinates (2*d) (k j)))

theorem boxSample_continuous {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (k : ℕ→Fin (2*d)→ℤ) (j : ℕ) : Continuous (fun A=>boxSample K w k A j) :=
  (supportedSample_continuous K w).comp (ContinuousLinearMap.apply ℝ (AffineSpace d)
    (integerCoordinates (2*d) (k j))).continuous

def retainedBox {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (R : ℝ) (m : ℕ) (J : RationalBox d) : Prop :=
  (∀ A∈J.carrier, ContinuousLinearMap.IsInvertible A) ∧
  (∀ A∈J.carrier, ∀ B∈J.carrier, dist A B≤(2:ℝ)⁻¹^m) ∧
  ∃ N≥m, ∃ i : ℕ,
    gramValue e (boxSample K w k J.centerOp) m N (1/(N:ℝ))<1/(m:ℝ) ∧
    2*(2*‖w-(u i).toLp 2 volume‖+
      J.delta*boxL k N*(gradientL2 (u i)+R*‖w‖))<1/(N:ℝ)

theorem retainedBox_sample_error {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (k : ℕ→Fin (2*d)→ℤ) (u : SchwartzMap (Space d) ℂ) {R : ℝ}
    (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R) (J : RationalBox d) {A : BoxOp d}
    (hA : A∈J.carrier) {N j : ℕ} (hj : j<N) :
    ‖boxSample K w k J.centerOp j-boxSample K w k A j‖≤
      2*‖w-u.toLp 2 volume‖+J.delta*boxL k N*(gradientL2 u+R*‖w‖) := by
  have hh : ‖J.centerOp (integerCoordinates (2*d) (k j))-A (integerCoordinates (2*d) (k j))‖
      ≤J.delta*boxL k N := by
    change ‖(J.centerOp-A) (integerCoordinates (2*d) (k j))‖≤_
    have h1 := (J.centerOp-A).le_opNorm (integerCoordinates (2*d) (k j))
    have h2 : ‖J.centerOp-A‖≤J.delta := by rw [norm_sub_rev,←dist_eq_norm]; exact J.dist_center hA
    exact h1.trans (mul_le_mul h2 (integerCoordinates_norm_le_boxL k hj) (norm_nonneg _) J.delta_nonneg)
  exact (actual_supported_sample_error K w u hR hK _ _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hh
      (add_nonneg (gradientL2_nonneg u) (mul_nonneg hR (norm_nonneg w)))) _)

theorem retainedBox_path_good {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) {R : ℝ}
    (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R) (J : ℕ→RationalBox d)
    (hJ : ∀ n, retainedBox K w e k u R (n+1) (J n))
    (hnest : ∀ n, (J (n+1)).carrier⊆(J n).carrier) :
    ∃ A : BoxOp d, A.IsInvertible ∧ (∀ n,A∈(J n).carrier) ∧
      RetrievesPhase (boxSample K w k A) := by
  obtain ⟨A,hA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n=>(J n).carrier) hnest (fun n=>⟨_,(J n).center_mem⟩)
    (J 0).isCompact (fun n=>(J n).isClosed)
  have hm : ∀ n,A∈(J n).carrier := mem_iInter.mp hA
  refine ⟨A,(hJ 0).1 _ (hm 0),hm,?_⟩
  apply approximate_gram_retrieval e
  intro m hmp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmp.ne'
  obtain ⟨N,hN,i,hGram,herror⟩ := (hJ n).2.2
  refine ⟨N,hN,boxSample K w k (J n).centerOp,hGram,fun j hj=>?_⟩
  have h := retainedBox_sample_error K w k (u i) hR hK (J n) (hm n) hj
  linarith

end R551
