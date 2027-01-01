module

public import Gap.Selection.WeakSquareTimeAverage
public import Gap.Selection.LocalizedHeatJetOccupation
public import Gap.Selection.ActualDyadicPartition
public import Gap.Selection.MovingHeatLevel
public import Gap.Selection.LpJointRepresentative
public import Gap.Selection.LpSquareRestriction
public import Gap.Selection.HeatBandGaussian

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

variable {n : ℕ}

theorem moving_level_weak_average {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : MovingHeatLevel n) (T : ℝ), 2*T ≤ V.limit →
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    ∀ [SecondCountableTopology (Lp H 2 (round n))] [MeasurableSpace (Lp H 2 (round n))]
      [BorelSpace (Lp H 2 (round n))],
    ∀ (B : ℝ), Real.log 2 ≤ B →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    ∀ Q : ℝ → Lp H 2 (round n), Measurable Q →
    ∀ G : Submodule ℝ (Lp H 2 (round n)), IsClosed (G : Set (Lp H 2 (round n))) →
      (∀ r, Q r ∈ G) →
      (∀ r, Real.exp r ≤ T → ∀ j : ℤ,
        ‖squareRestrict {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B} (Q r)‖ ≤
          D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)*N r) →
      ∃ J : G, ‖J‖ ≤ C*Real.sqrt (∫ r,(N r)^2 ∂τ) ∧
        ∀ W : Lp H 2 (round n), Integrable (fun r => ⟪Q r,W⟫_ℝ) τ ∧
          ⟪J.val,W⟫_ℝ = ∫ r,⟪Q r,W⟫_ℝ ∂τ := by
  let w (j : ℤ) := D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)
  let K : ℝ := 8*Real.log 2+Real.log (2^53)/48
  have hK : 0 ≤ K := by
    have h₁ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h₂ : 0 ≤ Real.log ((2:ℝ)^53) := Real.log_nonneg (by norm_num)
    unfold K
    positivity
  have hw : Summable w := by
    have h := summable_integer_gaussian (c := c*(Real.log 2)^2)
      (mul_pos hc (sq_pos_of_pos (Real.log_pos (by norm_num))))
    have he : w = fun j : ℤ => D*Real.exp (-(c*(Real.log 2)^2)*(j:ℝ)^2) := by
      funext j
      unfold w
      congr 2
      ring
    rw [he]
    exact h.mul_left _
  have hw₀ (j : ℤ) : 0 ≤ w j := by unfold w; positivity
  let C := 1+(∑' j,w j)*Real.sqrt K
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (tsum_nonneg hw₀) (Real.sqrt_nonneg _))
  refine ⟨C,hC,?_⟩
  intro n V T hLim H _ _ _ _ _ _ B hB τ N hN Q hQ G hG hMem hClip
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hτ : τ = volume.restrict {r | Real.exp r ≤ T} := rfl
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := by
    rw [hτ]
    exact ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  obtain ⟨Z,hZ,hZeq⟩ := lp_two_jointRepresentative hQ
  let ℓ (p : ℝ × Amb n) := V.level (Real.exp p.1) p.2
  let S := logarithmicDyadicBands ℓ
  have hℓ : Measurable ℓ :=
    V.measurable_level.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hS : ∀ j, MeasurableSet (S j) := logarithmicDyadicBands_measurable hℓ
  have hOcc (j : ℤ) : ∀ᵐ x ∂round n, τ {r | (r,x) ∈ S j} ≤ ENNReal.ofReal K := by
    filter_upwards [round_support n] with x hx
    have hsx : MeasurableSet {r | (r,x) ∈ S j} :=
      (hS j).preimage (measurable_id.prodMk measurable_const)
    rw [hτ,Measure.restrict_apply hsx]
    refine (measure_mono (t := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ V.level (Real.exp a) x ∧
      V.level (Real.exp a) x < ((j:ℝ)+1)*Real.log 2}) ?_).trans ?_
    · intro r hr
      exact ⟨hr.2,hr.1.1,hr.1.2⟩
    · exact V.occupation T hLim j x hx
  have hZ₂ (r : ℝ) : MemLp (Z r) 2 (round n) :=
    (memLp_congr_ae (hZeq r)).2 (Lp.memLp (Q r))
  have hZint (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    (memLp_two_iff_integrable_sq_norm (hZ₂ r).aestronglyMeasurable).1 (hZ₂ r)
  have hCover (r : ℝ) : (⋃ j : ℤ, {x | (r,x) ∈ S j}) = (univ : Set (Amb n)) :=
    logarithmicDyadicBands_cover (fun x => ℓ (r,x))
  have hDisj (r : ℝ) : Pairwise (Disjoint on fun j => {x | (r,x) ∈ S j}) :=
    logarithmicDyadicBands_disjoint (fun x => ℓ (r,x))
  have hLocal (j : ℤ) : ∀ᵐ r ∂τ,
      (∫ x in {x | (r,x) ∈ S j},‖Z r x‖^2 ∂round n) ≤ (w j)^2*(N r)^2 := by
    filter_upwards [hAE] with r hr
    let Bset := {x : Amb n | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B}
    have hSubset : {x | (r,x) ∈ S j} ⊆ Bset := by
      intro x hx
      exact (logarithmicDyadicBands_abs ℓ hx).trans (hB)
    have hZI : (fun x => ‖Z r x‖^2) =ᵐ[(round n).restrict Bset] (fun x => ‖Q r x‖^2) :=
      ae_restrict_of_ae ((hZeq r).mono (fun _ hx => congrArg (fun z : H => ‖z‖^2) hx))
    refine (setIntegral_mono_set (hZint r).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hSubset)).trans ?_
    rw [integral_congr_ae hZI,← squareRestrict_normSq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hClip r hr j) 2).trans_eq (mul_pow _ _ _)
  have hBound (W : Amb n → H) (hW : StronglyMeasurable W)
      (hWI : Integrable (fun x => ‖W x‖^2) (round n)) :
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        (C*Real.sqrt (∫ r,(N r)^2 ∂τ))*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
    obtain ⟨hI,hB⟩ := integrate_occupied_jet_bands_integrable τ hS hDisj hCover hK hOcc
      hZ hZint hW hWI hN (ae_of_all _ fun _ => sq_nonneg _) hw hw₀ hLocal
    refine ⟨hI,hB.trans ?_⟩
    have hC₁ : (∑' j,w j)*Real.sqrt K ≤ C := le_add_of_nonneg_left zero_le_one
    calc
      _ = ((∑' j,w j)*Real.sqrt K)*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hZG : ∀ r, (hZ₂ r).toLp (Z r) ∈ G := by
    intro r
    have he : (hZ₂ r).toLp (Z r) = Q r := by
      apply Lp.ext
      exact (MemLp.coeFn_toLp (hZ₂ r)).trans (hZeq r)
    exact he.symm ▸ hMem r
  obtain ⟨J,hJ,hJn,hPair⟩ := weak_square_time_average_exists hZ₂ G hG (ae_of_all _ hZG)
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) hBound
  refine ⟨⟨J,hJ⟩,hJn,?_⟩
  intro W
  let v := (Lp.aestronglyMeasurable W).mk W
  have hv : StronglyMeasurable v := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk
  have he : (fun x => W x) =ᵐ[round n] v := (Lp.aestronglyMeasurable W).ae_eq_mk
  have hvLp : MemLp v 2 (round n) := (memLp_congr_ae he).1 (Lp.memLp W)
  have hv₂ := (memLp_two_iff_integrable_sq_norm hvLp.aestronglyMeasurable).1 hvLp
  have hEq (r : ℝ) : ⟪Q r,W⟫_ℝ = ∫ x,⟪Z r x,W x⟫_ℝ ∂round n := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hZeq r).symm.mono (fun x hx => congrArg (fun y => ⟪y,W x⟫_ℝ) hx))
  refine ⟨?_,(hPair W).trans (integral_congr_ae (ae_of_all _ fun r => (hEq r).symm))⟩
  have hEq' (r : ℝ) : ⟪Q r,W⟫_ℝ = ∫ x,⟪Z r x,v x⟫_ℝ ∂round n :=
    (hEq r).trans (integral_congr_ae (he.mono (fun x hx => congrArg (fun y => ⟪Z r x,y⟫_ℝ) hx)))
  simp_rw [hEq']
  exact (hBound v hv hv₂).1

end YauGap.Selection
