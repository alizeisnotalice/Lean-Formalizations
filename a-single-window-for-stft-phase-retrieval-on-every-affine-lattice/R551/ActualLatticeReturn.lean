module
public import R551.ActualTorusReturn
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set

theorem lattice_positive_return {d : ℕ}
    (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d))
    (y : Space d × Space d) (M : ℕ) (hM : 0<M) :
    ∃ l : ℕ, 1≤l ∧ l≤M^(2*d) ∧ ∃ k : Fin (2*d)→ℤ,
      ‖A (integerCoordinates (2*d) k)-(l:ℝ) • y‖ ≤
        ‖A.toContinuousLinearMap‖ * (M:ℝ)⁻¹ := by
  obtain ⟨l,k,hl,hl',hk⟩ := actual_torus_return (A.symm y) M hM
  refine ⟨l,hl,hl',k,?_⟩
  have he : A (integerCoordinates (2*d) k) - (l:ℝ) • y =
      -(A ((l:ℝ) • A.symm y - integerCoordinates (2*d) k)) := by
    rw [map_sub,map_smul,A.apply_symm_apply,neg_sub]
  rw [he,norm_neg]
  exact (A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hk (norm_nonneg _))

theorem fullRankAffine_add_grid {d : ℕ}
    (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d))
    (b z : Space d × Space d) (k : Fin (2*d)→ℤ)
    (hz : FullRankAffinePoint A b z) :
    FullRankAffinePoint A b (z+A (integerCoordinates (2*d) k)) := by
  obtain ⟨l,hl⟩ := hz
  change z=b+A (integerCoordinates (2*d) l) at hl
  refine ⟨l+k,?_⟩
  change z+A (integerCoordinates (2*d) k)=b+A (integerCoordinates (2*d) (l+k))
  rw [map_add,map_add,hl]
  abel

theorem positive_return_near_sample {d : ℕ}
    (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d))
    (b : Space d × Space d) (x η y : Space d) (M : ℕ) (hM : 0<M)
    {δ J : ℝ} (hA : ‖A.toContinuousLinearMap‖≤J) (hδ : J*(M:ℝ)⁻¹<δ)
    (hz : FullRankAffinePoint A b (x,η)) :
    ∃ l : ℕ, 1≤l ∧ l≤M^(2*d) ∧ ∃ z, FullRankAffinePoint A b z ∧
      ‖z.1-(x+(l:ℝ) • y)‖<δ ∧ ‖z.2-η‖<δ := by
  obtain ⟨l,hl,hl',k,hk⟩ := lattice_positive_return A (y,0) M hM
  let z := (x,η)+A (integerCoordinates (2*d) k)
  have herr : ‖A (integerCoordinates (2*d) k)-(l:ℝ) • (y,0)‖<δ :=
    (hk.trans (mul_le_mul_of_nonneg_right hA (by positivity))).trans_lt hδ
  refine ⟨l,hl,hl',z,fullRankAffine_add_grid A b (x,η) k hz,?_ ,?_⟩
  · have he := (norm_fst_le (A (integerCoordinates (2*d) k)-(l:ℝ) • (y,0))).trans_lt herr
    change ‖((A (integerCoordinates (2*d) k)).1-(l:ℝ) • y)‖<δ at he
    convert he using 1
    congr 1
    dsimp [z]
    abel
  · have he := (norm_snd_le (A (integerCoordinates (2*d) k)-(l:ℝ) • (y,0))).trans_lt herr
    change ‖((A (integerCoordinates (2*d) k)).2-(l:ℝ) • (0:Space d))‖<δ at he
    convert he using 1
    congr 1
    dsimp [z]
    simp

end R551
