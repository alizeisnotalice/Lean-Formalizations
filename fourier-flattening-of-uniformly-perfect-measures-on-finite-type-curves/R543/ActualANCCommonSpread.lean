module

public import R543.ActualCommonChain

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R339.Actual R339.CSWZ Filter
open scoped ENNReal NNReal BigOperators Pointwise Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- A common set of scales, all singular at each point of Q. The slab width
parameter β is distinct from the exponential mass decay exponent κ. -/
def commonSpread {d:ℕ} (P:Finset (Param d)) (w:Param d → ℝ) (j:ℕ)
    (β κ C:ℝ) : Prop :=
  ∀ Q ⊆ P, ∀ I : Finset ℕ, I ⊆ Finset.range (j+1) →
    (∀ i∈I, ∀ x∈Q, actualSingular (Q:Set (Param d)) x (dyScale i) β) →
    ∑ x∈Q,w x ≤ C*(2:ℝ)^(-κ*(I.card:ℝ))

def ancModulus (φ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ t₀ > 0, ∀ t > 0, t < t₀ → φ t ≤ ε

theorem exists_dyScale_small {z:ℝ} (hz:0 < z) : ∃ M:ℕ, ∀ m ≥ M, dyScale m < z := by
  exact eventually_atTop.mp (by
    simpa only [Real.rpow_one] using
      (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds hz))

theorem common_card_exponential (N : ℝ) (hN : 0 ≤ N) (b S n m : ℕ)
    (hS : 0 < S) (hn : n ≤ b+S*m) :
    2*N*(1/2:ℝ)^m ≤ (2*N*2^((b:ℝ)/(S:ℝ)))*2^(-(1/(S:ℝ))*(n:ℝ)) := by
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hnr : (n:ℝ) ≤ b+(S:ℝ)*m := by exact_mod_cast hn
  have hm : -(m:ℝ) ≤ (b:ℝ)/S-(n:ℝ)/S := by
    apply (mul_le_mul_iff_left₀ hSr).mp
    field_simp [hSr.ne'] <;> nlinarith
  have hpow : (1/2:ℝ)^m = (2:ℝ)^(-(m:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)), Real.rpow_natCast, ←inv_pow]
    norm_num
  rw [hpow]
  calc
    _ ≤ 2*N*2^((b:ℝ)/S-(n:ℝ)/S) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm) (by positivity)
    _ = _ := by
      rw [mul_assoc (2*N),←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
      congr 2 <;> ring

/-- Actual enlarged-ball ANC implies shared-scale exponential decay uniformly
over all finite physical grids of all measures with these parameters.
No doubling assumption and no cardinality-based surrogate for mass. -/
theorem actual_ANC_commonSpread {d : ℕ} (c r₀ : ℝ) (hr₀ : 0 < r₀)
    (φ : ℝ → ℝ) (hmod : ancModulus φ) :
    ∃ β κ C : ℝ, 0 < β ∧ 0 < κ ∧ 0 < C ∧
      ∀ (μ : Measure (Param d)) [IsProbabilityMeasure μ],
        wideGridANC μ c r₀ φ → ∀ (j : ℕ) (P : Finset (Param d)),
        GridPoints (dyScale j) P → commonSpread P (gridWeight μ j) j β κ C := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (3:ℝ) (3*c))
  have hK3 : 3 ≤ K := by
    have h := (le_max_left (3:ℝ) (3*c)).trans hK.le
    exact_mod_cast h
  have hKc : 3*c ≤ K := (le_max_right _ _).trans hK.le
  obtain ⟨H,hHall⟩ := exists_dyScale_small (show 0 < 1/(2*((d:ℝ)+1)) by positivity)
  have hHv := hHall H le_rfl
  have hH : 2*dyScale H < 1/((d:ℝ)+1) := by
    field_simp [show ((d:ℝ)+1) ≠ 0 by positivity] at hHv ⊢
    nlinarith
  let N : ℝ := ((2*K+3)^d:ℕ)
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨t₀,ht₀,hφ⟩ := hmod ((1/2)/N) (by positivity)
  let t := min t₀ 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have htt : t < t₀ := by
    have h := min_le_left t₀ (1:ℝ)
    unfold t;linarith
  have ht1 : t < 1 := by
    have h := min_le_right t₀ (1:ℝ)
    unfold t;linarith
  let β := t*dyScale H
  have hβ : 0 < β := mul_pos ht (dyScale_pos _)
  have htβ : β / dyScale H = t := by unfold β;field_simp [ne_of_gt (dyScale_pos H)]
  have hφ' : ((((2*K+3)^d:ℕ):ℝ≥0∞)*ENNReal.ofReal (φ (β/dyScale H))) ≤ 1/2 := by
    rw [htβ]
    have hh := hφ t ht htt
    have hmul : N*((1/2:ℝ)/N) = 1/2 := by field_simp [hN.ne']
    have he : ENNReal.ofReal N = (((2*K+3)^d:ℕ):ℝ≥0∞) := ENNReal.ofReal_natCast _
    rw [←he]
    calc
      _ ≤ ENNReal.ofReal N * ENNReal.ofReal ((1/2)/N) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hh) _
      _ = ENNReal.ofReal (N*((1/2)/N)) := (ENNReal.ofReal_mul hN.le).symm
      _ = _ := by rw [hmul];norm_num [ENNReal.ofReal_div_of_pos]
  obtain ⟨S₀,hSall⟩ := exists_dyScale_small
    (show 0 < min 1 t / ((K:ℝ)+1) by positivity)
  let S := S₀+1
  have hS : 0 < S := by unfold S;omega
  have hS' : ((K:ℝ)+1)*dyScale S ≤ min 1 t := by
    have hh := hSall S (by unfold S;omega)
    have hm := (lt_div_iff₀ (show 0 < (K:ℝ)+1 by positivity)).mp hh
    nlinarith
  obtain ⟨J₀,hJall⟩ := exists_dyScale_small (show 0 < r₀/3 by positivity)
  have hJ₀ : 3*dyScale (J₀+H) ≤ r₀ := by
    have hh := hJall (J₀+H) (by omega)
    linarith
  let κ := 1/(S:ℝ)
  let C : ℝ := 2*N*2^(((J₀+H:ℕ):ℝ)/(S:ℝ))
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hκ : 0 < κ := by unfold κ;positivity
  have hC : 0 < C := by unfold C;positivity
  refine ⟨β,κ,C,hβ,hκ,hC,?_⟩
  intro μ hProb hANC j P hPg Q hQP I hI hSing
  let G := I.filter (fun i=> J₀ ≤ i ∧ i+H ≤ j)
  obtain ⟨J,hJG,hcard,hgap⟩ := common_residue_chain G S hS
  have hgood : I.card ≤ J₀+H+G.card := common_good_card I j J₀ H hI
  have htot : I.card ≤ J₀+H+S*J.card := by omega
  have hjgood : ∀i∈J,J₀ ≤ i ∧ i+H ≤ j :=
    fun i hi => (Finset.mem_filter.mp (hJG hi)).2
  have hjSing : ∀i∈J,∀x∈Q,actualSingular (Q:Set (Param d)) x (dyScale i) β :=
    fun i hi => hSing i (Finset.mem_filter.mp (hJG hi)).1
  rw [gridWeight_sum_eq μ j Q (gridPoint_subset hPg hQP)]
  have hchain := actual_common_chain μ φ hANC K H S J₀ j hK3 hKc hS β hβ
    (htβ ▸ ht1) hH hJ₀ (hS'.trans (min_le_left _ _))
    (hS'.trans (htβ ▸ min_le_right _ _)) hφ' Q (gridPoint_subset hPg hQP) J hjgood hgap hjSing
  exact hchain.trans (common_card_exponential N hN.le (J₀+H) S I.card J.card hS htot)
 
end
end R543.Actual
