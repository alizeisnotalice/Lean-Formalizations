module

public import R411
public import Solution.Objects

@[expose] public section

namespace PalomarR411

open Filter MeasureTheory FourierTransform R411
open scoped Classical ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1800000

variable {n q N : ℕ}

namespace MultiplierProof

/-- Both unitary transforms agree on the dense Schwartz subspace. -/
lemma fourier_eq (f : Hilb n) : actualFourierL2 n f = 𝓕 f := by
  have hd : DenseRange (schwartzEmbed n) := actualSchwartz_dense
  refine hd.induction_on (p := fun u => actualFourierL2 n u = 𝓕 u) f ?_ ?_
  · exact isClosed_eq (actualFourierL2 n).continuous (Lp.fourierTransformₗᵢ (E n) ℂ).continuous
  · intro g
    rw [actualFourierL2_on_schwartz]
    exact (SchwartzMap.toLp_fourier_eq g).symm

/-- The guard in the challenge succeeds even if the original symbol differs
from the bounded representative on a null set. -/
lemma abs_eq (v : E n) (m : ℝ → ℂ) (S : ActualSymbol n)
    (hS : ∀ᵐ ξ ∂volume, S.m ξ = m (inner ℝ ξ v)) (f : Hilb n) (x : E n) :
    multiplierAbs v m f x = ‖actualFourierMultiplier S f x‖ₑ := by
  let u := actualFourierMultiplier S f
  let g : E n → ℂ := fun ξ => m (inner ℝ ξ v) * (𝓕 f) ξ
  have he : ((𝓕 u : Hilb n) : E n → ℂ) =ᵐ[volume] g := by
    have hF := actualFourierMultiplier_freq_ae S f
    rw [fourier_eq, fourier_eq] at hF
    filter_upwards [hF, hS] with ξ hξ hσ
    exact hξ.trans (congrArg (fun z : ℂ => z * (𝓕 f) ξ) hσ)
  have hg : MemLp g 2 volume := MemLp.ae_eq he (Lp.memLp (𝓕 u))
  have ht : hg.toLp g = 𝓕 u := Lp.ext ((MemLp.coeFn_toLp hg).trans he.symm)
  change (if h : MemLp g 2 volume then ‖(𝓕⁻ (h.toLp g)) x‖ₑ else ⊤) = ‖u x‖ₑ
  rw [dif_pos hg, ht, fourierInv_fourier_eq]

lemma max_eq (V : Fin q → E n) (M : Fin q → ℝ → ℂ) (S : Fin q → ActualSymbol n)
    (hS : ∀ i, ∀ᵐ ξ ∂volume, (S i).m ξ = M i (inner ℝ ξ (V i))) (f : Hilb n) :
    symbolMax V M f = bvFamilyNorm (fun i => actualFourierMultiplier (S i) f) := by
  unfold symbolMax bvFamilyNorm actualFamilyMax
  rw [actualOutputLp_two_eLpNorm]
  simp_rw [fun i => abs_eq (V i) (M i) (S i) (hS i) f]
  have hm : Measurable (fun x=>⨆ i : Fin q,‖actualFourierMultiplier (S i) f x‖ₑ) :=
    actualFamilyMax_measurable (fun i=>actualFourierMultiplier (S i) f)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  norm_num

lemma max_empty (V : Fin 0 → E n) (M : Fin 0 → ℝ → ℂ) (f : Hilb n) :
    symbolMax V M f = 0 := by
  unfold symbolMax
  have h : (fun x => ⨆ i : Fin 0, multiplierAbs (V i) (M i) f x) = (0 : E n → ℝ≥0∞) := by
    funext x
    exact iSup_of_empty _
  rw [h, eLpNorm_zero]

lemma power_le (hn : 3 ≤ n) (hq : q ≤ N) : power q (a n) ≤ power N (a n) := by
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (Nat.cast_nonneg q) (by exact_mod_cast hq) (an_pos hn).le

lemma condition {M : Fin q → ℝ → ℂ} (hM : smoothSymbols n M)
    (hfin : symbolCost n M < ⊤) (i : Fin q) :
    ActualMikhlinCondition n (symbolCost n M).toReal (M i) := by
  refine ⟨?_, (hM i).2, (hM i).1, ?_⟩
  · apply measurable_of_continuousOn_compl_singleton 0
    intro s hs
    change s ≠ 0 at hs
    rcases lt_or_gt_of_ne hs with h | h
    · exact ((hM i).1.continuousOn.continuousAt (isOpen_Iio.mem_nhds h)).continuousWithinAt
    · exact ((hM i).2.continuousOn.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt
  · intro j hj s hs
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_mul (by positivity), ofReal_norm]
    unfold symbolCost
    exact le_iSup_of_le i (le_iSup_of_le (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n+1))
      (le_iSup_of_le (⟨s, hs⟩ : {s : ℝ // s ≠ 0}) le_rfl))

lemma cost_le_one {M : Fin q → ℝ → ℂ} (hM : ∀ i, ActualMikhlinCondition n 1 (M i)) :
    symbolCost n M ≤ 1 := by
  refine iSup_le fun i => iSup_le fun j => iSup_le fun s => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal
    ((hM i).2.2.2 j.val (Nat.le_of_lt_succ j.isLt) s.val s.property)).trans_eq ENNReal.ofReal_one

lemma mikhlin_max (V : Fin q → E n) (hV : ∀ i, V i ≠ 0)
    (M : Fin q → ℝ → ℂ) (A : ℝ) (hM : ∀ i, ActualMikhlinCondition n A (M i))
    (f : Hilb n) :
    symbolMax V M f = bvFamilyNorm (fun i => actualFourierMultiplier
      (actualMikhlinSymbol A (M i) (hM i) (V i)) f) := by
  apply max_eq
  intro i
  filter_upwards [actual_inner_ne_zero_ae (hV i)] with ξ hξ
  simp only [actualMikhlinSymbol, if_neg hξ]

/-- Put a nonzero lower witness in the closed unit ball. -/
lemma unit_witness (S : Fin q → ActualSymbol n) (B : ℝ≥0∞)
    (f : Hilb n) (hf : f ≠ 0)
    (h : B * ENNReal.ofReal ‖f‖ ≤ bvFamilyNorm (fun i => actualFourierMultiplier (S i) f)) :
    ∃ g : Hilb n, ‖g‖ ≤ 1 ∧ B ≤ bvFamilyNorm (fun i => actualFourierMultiplier (S i) g) := by
  let z : ℂ := (‖f‖ : ℂ)
  have hz : ‖z‖ = ‖f‖ := by simp [z]
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hp.trans_eq hz.symm)
  let g := z⁻¹ • f
  have hfg : z • g = f := smul_inv_smul₀ hz0 f
  refine ⟨g, ?_, ?_⟩
  · exact (show ‖g‖ = 1 by
      unfold g
      rw [norm_smul, norm_inv, hz, inv_mul_cancel₀ hp.ne']).le
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    rw [mul_comm _ B]
    refine h.trans ?_
    have hs := bvFamilyNorm_smul_le z (fun i => actualFourierMultiplier (S i) g)
    simp only [← actualFourierMultiplier_smul, hfg, hz] at hs
    exact hs

/-- The chart has a single distinguished coordinate. A single permutation
therefore works for the whole family, without any direction-dependent dilation. -/
lemma chart_bound {d : ℕ} (V : Fin q → E (d+1)) (hV : chart V)
    (m : ℝ → ℂ) (S : E (d+1) → ActualSymbol (d+1))
    (hS : ∀ v ξ, (S v).m ξ = m (inner ℝ ξ v)) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ (y : Fin q → E d) (u : Hilb (d+1)),
      bvFamilyNorm (fun j => actualFourierMultiplier (S (actualChartDirection (y j))) u) ≤
        ENNReal.ofReal K * ENNReal.ofReal ‖u‖) (f : Hilb (d+1)) :
    symbolMax V (fun _ => m) f ≤ ENNReal.ofReal K * ENNReal.ofReal ‖f‖ := by
  obtain ⟨i, hi⟩ := hV
  let y (j : Fin q) := (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun l => actualChartSwap i (V j) l.succ)
  have hy (j : Fin q) : actualChartSwap i (V j) = actualChartDirection (y j) := by
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
    funext l
    refine Fin.cases ?_ (fun _ => rfl) l
    change actualChartSwap i (V j) 0 = 1
    rw [actualChartSwap_apply, Equiv.swap_apply_left, (hi j).1]
  let T (j : Fin q) := S (actualChartDirection (y j))
  have hT (j : Fin q) : ∀ᵐ ξ ∂volume,
      (actualPulledSymbol (actualChartSwap i) (T j)).m ξ = m (inner ℝ ξ (V j)) := by
    refine Eventually.of_forall fun ξ => ?_
    change (S (actualChartDirection (y j))).m (actualChartSwap i ξ) = m (inner ℝ ξ (V j))
    rw [hS, ← hy j, actualChartSwap_inner]
  rw [max_eq V (fun _ => m) (fun j => actualPulledSymbol (actualChartSwap i) (T j)) hT f]
  exact actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK (hb y) f

end MultiplierProof

open MultiplierProof

theorem theorem_1_2 (n : ℕ) (hn : 3 ≤ n) :
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, q ≤ N →
      ∀ V : Fin q → E n, (∀ i, V i ≠ 0) → ∀ M : Fin q → ℝ → ℂ,
      smoothSymbols n M → symbolCost n M < ⊤ → ∀ f : Hilb n,
      symbolMax V M f ≤ ENNReal.ofReal C * symbolCost n M * power N (a n) * ‖f‖ₑ) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∃ q : ℕ, q ≤ N ∧
      ∃ V : Fin q → E n, (∀ i, V i ≠ 0) ∧ ∃ M : Fin q → ℝ → ℂ,
      smoothSymbols n M ∧ symbolCost n M ≤ 1 ∧ ∃ f : Hilb n, ‖f‖ ≤ 1 ∧
      ENNReal.ofReal c * power N (a n) ≤ symbolMax V M f) := by
  constructor
  · obtain ⟨C, hC, hu⟩ := verified_theorem_1_2.1 n hn
    refine ⟨C, hC, ?_⟩
    intro N _ q hq V hV M hM hfin f
    by_cases h0 : q = 0
    · subst q
      rw [max_empty]
      exact zero_le
    have hcond := condition hM hfin
    rw [mikhlin_max V hV M _ hcond]
    refine (hu q (by omega) V M _ hcond hV f).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hfin.ne, ofReal_norm]
    exact mul_le_mul_left (mul_le_mul_right (power_le hn hq) _) _
  · obtain ⟨c, hc, hl⟩ := verified_theorem_1_2.2 n hn
    refine ⟨c, hc, ?_⟩
    intro N hN
    obtain ⟨V, M, hM, hV, f, hf, h⟩ := hl N hN
    refine ⟨N, le_rfl, V, hV, M, fun i => ⟨(hM i).2.2.1, (hM i).2.1⟩, cost_le_one hM, ?_⟩
    rw [ENNReal.ofReal_mul hc.le] at h
    obtain ⟨g, hg, hg'⟩ := unit_witness
      (fun i => actualMikhlinSymbol 1 (M i) (hM i) (V i)) (ENNReal.ofReal c * power N (a n)) f hf h
    refine ⟨g, hg, ?_⟩
    rw [mikhlin_max V hV M 1 hM]
    exact hg'

theorem fixed_offsets (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, q ≤ N →
    ∀ V : Fin q → E n, chart V → ∀ s : ℝ, ∀ f : Hilb n,
    symbolMax V (fun _ u => if s < u then 1 else 0) f ≤
      ENNReal.ofReal C * power N (a n) * ‖f‖ₑ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨C, hC, hb⟩ := actualFixedHalfspace_section8_bound (d := d) (by omega)
  refine ⟨C, hC, ?_⟩
  intro N _ q hq V hV s f
  by_cases h0 : q = 0
  · subst q
    rw [max_empty]
    exact zero_le
  let S (v : E (d+1)) := actualMaskSymbol (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s)
  have hS (v ξ : E (d+1)) : (S v).m ξ = if s < inner ℝ ξ v then 1 else 0 := by
    simp only [S, actualMaskSymbol, Set.indicator_apply, fixedHalfspaceSet, Set.mem_setOf_eq]
  refine (chart_bound V hV (fun u => if s < u then 1 else 0) S hS
    (C * (q : ℝ) ^ en (d+1) 2) (by positivity) (fun y u => hb q (by omega) y s u) f).trans ?_
  rw [en_two, ENNReal.ofReal_mul hC.le, ofReal_norm]
  exact mul_le_mul_left (mul_le_mul_right (power_le hn hq) _) _

theorem common_bv (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, q ≤ N →
    ∀ V : Fin q → E n, chart V → ∀ m₀ : ℝ → ℂ,
    (∀ u, ContinuousWithinAt m₀ (Set.Ici u) u) → BoundedVariationOn m₀ Set.univ →
    ∀ f : Hilb n, symbolMax V (fun _ => m₀) f ≤
      (‖limUnder atBot m₀‖ₑ + ENNReal.ofReal C * eVariationOn m₀ Set.univ * power N (a n)) *
        ‖f‖ₑ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨C, hC, hb⟩ := actual_commonBV_section8 (d := d) (by omega)
  refine ⟨C, hC, ?_⟩
  intro N _ q hq V hV m hr hm f
  by_cases h0 : q = 0
  · subst q
    rw [max_empty]
    exact zero_le
  obtain ⟨l, hl⟩ := actual_bv_exists_left_limit m hm
  let S := actualBVSymbol (n := d+1) m l hm hr hl
  let K := ‖l‖ + C * (eVariationOn m Set.univ).toReal * (q : ℝ) ^ en (d+1) 2
  have hlocal (y : Fin q → E d) (u : Hilb (d+1)) :
      bvFamilyNorm (fun j => actualFourierMultiplier (S (actualChartDirection (y j))) u) ≤
        ENNReal.ofReal K * ENNReal.ofReal ‖u‖ := by
    obtain ⟨l', hl', h⟩ := hb q (by omega) y m hm hr
    have he : l' = l := tendsto_nhds_unique hl' hl
    subst l'
    exact h u
  refine (chart_bound V hV m S (fun _ _ => rfl) K (by unfold K; positivity) hlocal f).trans ?_
  unfold K
  rw [hl.limUnder_eq, en_two, ENNReal.ofReal_add (norm_nonneg _) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hC.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_toReal hm, ofReal_norm, ofReal_norm]
  exact mul_le_mul_left (add_le_add_right (mul_le_mul_right (power_le hn hq) _) _) _

end

end PalomarR411
