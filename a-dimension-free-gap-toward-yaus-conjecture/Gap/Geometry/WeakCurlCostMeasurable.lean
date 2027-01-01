module

public import Gap.Geometry.CommonWeakCurlTrajectory
public import Gap.Selection.RankThreeUnscale

/-! # The true weak curl norm at its variable physical scale is Borel -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

private theorem norm_eq_iSup_inner_ratio {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nonempty I] (W : I → E) (hW : DenseRange W) (Y : E) :
    ‖Y‖ = ⨆ i, |⟪Y,W i⟫_ℝ|/‖W i‖ := by
  let q (i : I) := |⟪Y,W i⟫_ℝ|/‖W i‖
  let K := ⨆ i, q i
  have hq (i : I) : q i ≤ ‖Y‖ := by
    unfold q
    by_cases hz : ‖W i‖ = 0
    · simp [hz]
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr (abs_real_inner_le_norm _ _)
  have hB : BddAbove (range q) := ⟨‖Y‖,by rintro _ ⟨i,rfl⟩; exact hq i⟩
  refine le_antisymm ?_ (ciSup_le hq)
  have hClosed : IsClosed {v : E | |⟪Y,v⟫_ℝ| ≤ K*‖v‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hDense (i : I) : |⟪Y,W i⟫_ℝ| ≤ K*‖W i‖ := by
    by_cases hz : ‖W i‖ = 0
    · have hz' : W i = 0 := norm_eq_zero.mp hz
      simp [hz']
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp (le_ciSup hB i)
  have hR : range W ⊆ {v | |⟪Y,v⟫_ℝ| ≤ K*‖v‖} := by
    rintro _ ⟨i,rfl⟩
    exact hDense i
  have h : |⟪Y,Y⟫_ℝ| ≤ K*‖Y‖ := closure_minimal hR hClosed (hW Y)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  change ‖Y‖ ≤ K
  by_cases hz : ‖Y‖ = 0
  · have hq₀ (i : I) : 0 ≤ q i := div_nonneg (abs_nonneg _) (norm_nonneg _)
    exact hz.trans_le ((hq₀ (Classical.arbitrary I)).trans (le_ciSup hB _))
  · exact le_of_mul_le_mul_right ((pow_two _).symm.trans_le h) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

set_option maxHeartbeats 850000 in
theorem rankThree_variable_norm_measurable {n : ℕ} {R : Type*} [MeasurableSpace R]
    {t : R → ℝ} (hTm : Measurable t) (hT : ∀ r, 0 < t r)
    (Y : (r : R) → rankThreeSobolevSpace n (t r))
    (hY : ∀ W : SmoothRankThreeFields n, Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ)) :
    Measurable (fun r => ‖Y r‖) := by
  let H := rankThreeSobolevSpace n 1
  let : SecondCountableTopology (Lp (RankThreeValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (RankThreeValueJet n)
  have hD : Dense (range (rankThreeSobolevJet n 1)) := rankThreeSobolevJet_dense n 1
  obtain ⟨I,hI,hC,hId⟩ := hD.exists_countable_dense_subset
  let : Countable I := hC.to_subtype
  let : Nonempty I := hId.nonempty.to_subtype
  choose W hW using fun i : I => hI i.property
  have hWD : DenseRange (fun i : I => rankThreeSobolevJet n 1 (W i)) := by
    have he : (fun i : I => rankThreeSobolevJet n 1 (W i)) = Subtype.val := funext hW
    rw [he]
    exact hId.denseRange_subtypeVal
  have hWDr (r : R) : DenseRange (fun i : I => rankThreeSobolevJet n (t r) (W i)) := by
    let L := rankThreeUnscale n (hT r)
    have hL : Function.Surjective L := fun z => ⟨rankThreeRescale n (hT r) z,rankThreeUnscale_rescale (hT r) z⟩
    have he : (fun i : I => rankThreeSobolevJet n (t r) (W i)) =
        L ∘ (fun i : I => rankThreeSobolevJet n 1 (W i)) := funext fun i => (rankThreeUnscale_eq (hT r) (W i)).symm
    rw [he]
    exact hL.denseRange.comp hWD L.continuous
  simp_rw [fun r => norm_eq_iSup_inner_ratio _ (hWDr r) (Y r)]
  apply Measurable.iSup
  intro i
  have hN (r : R) : ‖rankThreeSobolevJet n (t r) (W i)‖ = rankThreeRoundH1 (t r) (W i).val :=
    rankThreeSobolevJet_norm (hT r).le _
  have hNm : Measurable (fun r => ‖rankThreeSobolevJet n (t r) (W i)‖) := by
    simp_rw [hN,rankThreeRoundH1]
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add (hTm.inv.mul measurable_const))
  exact (continuous_abs.measurable.comp (hY (W i))).div hNm

theorem common_weak_curl_cost_measurable {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (pair : SmoothPair ρ A)
    {T h : ℝ} (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1) {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n}
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable (Function.uncurry d)) :
    Measurable (fun t => ‖commonWeakCurlTrajectory hn pair T h hT₁ hh hG (Real.log t)‖^2) := by
  have h := rankThree_variable_norm_measurable (t := fun r => h*Real.exp r)
    (measurable_const.mul Real.measurable_exp) (fun _ => mul_pos hh.1 (Real.exp_pos _))
    (commonWeakCurlTrajectory hn pair T h hT₁ hh hG)
    (common_weak_curl_trajectory_borel hn pair hT₁ hh hG hg hd)
  exact (h.comp Real.measurable_log).pow_const (2 : ℕ)

end YauGap.Geometry
