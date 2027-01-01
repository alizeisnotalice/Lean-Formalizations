module

public import Gap.Selection.GraphMajorantTail

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators Classical

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Selection.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def lowIntrinsicModes (T : PositiveCompact H) : Finset T.SpectralIndex :=
  (T.finite_frequencies_below (8/5)).toFinset

theorem mem_lowIntrinsicModes {T : PositiveCompact H} (i : T.SpectralIndex) :
    i ∈ lowIntrinsicModes T ↔ i.1⁻¹-1 ≤ (3/5:ℝ) := by
  rw [lowIntrinsicModes,Set.Finite.mem_toFinset]
  change i.1⁻¹ ≤ 8/5 ↔ i.1⁻¹-1 ≤ (3/5:ℝ)
  constructor <;> intro h <;> linarith only [h]

/-- Orthogonal spectral projection onto the zero-to-three-fifths band of
the actual intrinsic generator, parametrized by the compact unit shift. -/
def lowIntrinsicProjection (T : PositiveCompact H) (f : H) : H :=
  ∑ i ∈ lowIntrinsicModes T, T.spectralBasis.repr f i • T.spectralBasis i

theorem lowIntrinsicProjection_repr (T : PositiveCompact H) (f : H) (j : T.SpectralIndex) :
    T.spectralBasis.repr (lowIntrinsicProjection T f) j =
      if j ∈ lowIntrinsicModes T then T.spectralBasis.repr f j else 0 := by
  classical
  let b := T.spectralBasis
  rw [b.repr_apply_apply,lowIntrinsicProjection,inner_sum]
  simp only [real_inner_smul_right]
  have hOff (i : T.SpectralIndex) (hij : i ≠ j) : ⟪b j,b i⟫_ℝ = 0 :=
    b.orthonormal.2 hij.symm
  by_cases hj : j ∈ lowIntrinsicModes T
  · rw [if_pos hj,Finset.sum_eq_single_of_mem j hj (fun i _ hi => by rw [hOff i hi,mul_zero]),
      real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one]
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun i hi => by
      rw [hOff i (fun h => hj (h ▸ hi)),mul_zero]

theorem lowIntrinsicProjection_norm_le (T : PositiveCompact H) (f : H) :
    ‖lowIntrinsicProjection T f‖ ≤ ‖f‖ := by
  let b := T.spectralBasis
  rw [← b.repr.norm_map (lowIntrinsicProjection T f),← b.repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro j
  change ‖b.repr (lowIntrinsicProjection T f) j‖ ≤ ‖b.repr f j‖
  rw [lowIntrinsicProjection_repr]
  split_ifs
  · exact le_rfl
  · exact norm_zero.trans_le (norm_nonneg _)

theorem lowIntrinsicProjection_eq_iff (T : PositiveCompact H) (f : H) :
    lowIntrinsicProjection T f = f ↔
      ∀ i : T.SpectralIndex, (3/5:ℝ) < i.1⁻¹-1 → T.spectralBasis.repr f i = 0 := by
  constructor
  · intro h i hi
    have he := lowIntrinsicProjection_repr T f i
    rw [h,if_neg ((mem_lowIntrinsicModes i).not.mpr (not_le.mpr hi))] at he
    exact he
  · intro h
    apply T.spectralBasis.repr.injective
    apply lp.ext
    funext i
    rw [lowIntrinsicProjection_repr]
    split_ifs with hi
    · rfl
    · exact (h i (lt_of_not_ge ((mem_lowIntrinsicModes i).not.mp hi))).symm

/-- Lemma 3.3 for the full spectral projector of the weighted self-adjoint
intrinsic realization. The finite graph basis is constructed and used
internally. -/
theorem lemma33_intrinsic_projection :
    ∀ K ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∀ (ρ : Amb n → ℝ) (A : Amb n → End n) (hPair : SmoothPair ρ A)
      (hn : 0 < n) (p : RoundDensityBounds ρ), ∀ [IsFiniteMeasure (weighted ρ)],
      ∀ z : Lp ℝ 2 (weighted ρ), ‖z‖ ≤ 1 →
      ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n), VolumeHOne v dv →
      (∫ x, v x^2 ∂round n)+(∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
      ∀ J : ℕ, 3 ≤ J → ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
        (∫ x in {x | amplitude j < |v x|},
          ((lowIntrinsicProjection (intrinsicCompact hn p hPair) z) x)^2 ∂weighted ρ) ≤
            C*(J:ℝ)^(-1/8:ℝ) := by
  classical
  intro K hK
  obtain ⟨C,hC,h⟩ := lemma33_graph_band K hK
  refine ⟨C,hC,?_⟩
  intro n hn ρ A hPair hn₀ p hF z hz v dv hv hNorm J hJ
  let T := intrinsicCompact hn₀ p hPair
  let b := T.spectralBasis
  let F := lowIntrinsicModes T
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  choose f hf using fun i : F => intrinsicGraphEigenvector hn₀ p hPair i.val
  let r (i : F) : ℝ := (4/3)*(i.val.1⁻¹-1)
  let u (i : F) := b.repr z i.val • f i
  have hR (i : F) : 0 ≤ r i ∧ r i ≤ 4/5 := by
    have h := (mem_lowIntrinsicModes i.val).1 i.property
    have ha := intrinsicFrequency_nonneg hn₀ p hPair i.val
    unfold r
    constructor <;> linarith only [h,ha]
  have hV (i : F) : V (u i) = b.repr z i.val • b i.val := by
    unfold u
    rw [map_smul,(hf i).1]
  have hL (i : F) : L (u i) = ((3/4)*r i) • V (u i) := by
    have hQ : (3/4)*r i = i.val.1⁻¹-1 := by unfold r; ring
    rw [hV,hQ]
    unfold u
    rw [map_smul,(hf i).2,smul_comm]
  have hO (i j : F) (hij : i ≠ j) : ⟪V (u i), V (u j)⟫_ℝ = 0 := by
    have hne : i.val ≠ j.val := Subtype.val_injective.ne hij
    rw [hV,hV,real_inner_smul_left,real_inner_smul_right,b.orthonormal.2 hne,mul_zero,mul_zero]
  have hZ : lowIntrinsicProjection T z = ∑ i : F,V (u i) := by
    unfold lowIntrinsicProjection
    simp only [hV]
    exact (Finset.sum_attach F (fun i => b.repr z i • b i)).symm
  exact h n hn ρ A hPair p F r u hR hL hO (lowIntrinsicProjection T z) hZ
    ((lowIntrinsicProjection_norm_le T z).trans hz) v dv hv hNorm J hJ

end YauGap.Selection
