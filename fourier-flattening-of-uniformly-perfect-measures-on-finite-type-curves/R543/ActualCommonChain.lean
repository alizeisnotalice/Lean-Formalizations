module

public import R543.ActualCommonStep

@[expose] public section

namespace R543.Actual
open MeasureTheory Set Metric R339.Actual R339.CSWZ
open scoped ENNReal NNReal BigOperators Pointwise Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Repeated contractions on the same list of genuinely shared scales. -/
theorem ordered_chain_bound (F : ℕ → ℝ) (N : ℝ)
    (J : Finset ℕ) (hne : J.Nonempty)
    (hN : ∀ i∈J, F i ≤ N) (hdec : ∀ i∈J, ∀ j∈J, i < j → F j ≤ F i/2) :
    F (J.max' hne) ≤ N * (1/2:ℝ)^(J.card-1) := by
  revert hne hN hdec
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert a J hJa ih =>
      intro hne hN hdec
      have ha : a∈insert a J := Finset.mem_insert_self _ _
      have hnot : a∉J := fun h => (lt_irrefl a) (hJa a h)
      have hmax : (insert a J).max' hne = a := by
        apply le_antisymm
        · apply Finset.max'_le
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact le_rfl
          · exact (hJa x hx).le
        · exact Finset.le_max' _ _ ha
      rw [hmax,Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
      rcases J.eq_empty_or_nonempty with he|hJ
      · simpa [he] using hN a ha
      · have hstep := hdec (J.max' hJ) (Finset.mem_insert_of_mem (Finset.max'_mem _ _)) a ha
            (hJa _ (Finset.max'_mem _ _))
        have hprev := ih hJ
          (fun i hi => hN i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj hij => hdec i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        refine hstep.trans ?_
        have hc : 0 < J.card := Finset.card_pos.mpr hJ
        have hcard : J.card = (J.card-1)+1 := by omega
        calc
          F (J.max' hJ)/2 ≤ (N*(1/2:ℝ)^(J.card-1))/2 := by linarith
          _ = N*(1/2:ℝ)^J.card := by
            conv_rhs => rw [hcard,pow_succ]
            ring

/-- At most the first J₀ and the last H indices are unusable. -/
theorem common_good_card (I : Finset ℕ) (j J₀ H : ℕ)
    (hI : I ⊆ Finset.range (j+1)) :
    I.card ≤ J₀+H+(I.filter (fun i => J₀ ≤ i ∧ i+H ≤ j)).card := by
  let G := I.filter (fun i => J₀ ≤ i ∧ i+H ≤ j)
  let A := I.filter (fun i => i < J₀)
  let B := I.filter (fun i => j < i+H)
  have hA : A.card ≤ J₀ := by
    have hh : A ⊆ Finset.range J₀ := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    simpa only [Finset.card_range] using Finset.card_le_card hh
  have hB : B.card ≤ H := by
    have hinj : Set.InjOn (fun i:ℕ => j-i) (B:Set ℕ) := by
      intro x hx y hy hxy
      have hxj : x < j+1 := Finset.mem_range.mp (hI (Finset.mem_filter.mp hx).1)
      have hyj : y < j+1 := Finset.mem_range.mp (hI (Finset.mem_filter.mp hy).1)
      change j-x = j-y at hxy
      omega
    have hsub : B.image (fun i => j-i) ⊆ Finset.range H := by
      intro i hi
      obtain ⟨x,hx,rfl⟩:= Finset.mem_image.mp hi
      have hxj : x < j+1 := Finset.mem_range.mp (hI (Finset.mem_filter.mp hx).1)
      have hh := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    rw [←Finset.card_image_of_injOn hinj]
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hcover : I ⊆ (A∪B)∪G := by
    intro i hi
    by_cases ha:i < J₀
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,ha⟩))
    by_cases hb:j < i+H
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by omega⟩)
  have hU := Finset.card_le_card hcover
  have hU₁ := Finset.card_union_le A B
  have hU₂ := Finset.card_union_le (A∪B) G
  change I.card ≤ J₀+H+G.card
  omega

/-- Some residue class contains at least a 1/S fraction of the good scales.
All its distinct scales have the required separation, not just adjacent ones. -/
theorem common_residue_chain (G : Finset ℕ) (S : ℕ) (hS : 0 < S) :
    ∃ J : Finset ℕ, J ⊆ G ∧ G.card ≤ S*J.card ∧       ∀ i∈J, ∀ j∈J, i < j → i+S ≤ j := by
  let F (r:ℕ):= G.filter (fun i => i%S = r)
  have hmap : ∀i∈G,i%S∈Finset.range S := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.mod_lt _ hS)
  have hsum : G.card = ∑r∈Finset.range S,(F r).card :=     Finset.card_eq_sum_card_fiberwise hmap
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image (Finset.range S)
    (fun r => (F r).card) (Finset.nonempty_range_iff.mpr hS.ne')
  refine ⟨F r,Finset.filter_subset _ _,?_,?_⟩
  · rw [hsum]
    calc
      _ ≤ ∑ _r ∈ Finset.range S,(F r).card := Finset.sum_le_sum hmax
      _ = S*(F r).card := by simp
  · intro i hi j hj hij
    have hri : i%S = r := (Finset.mem_filter.mp hi).2
    have hrj : j%S = r := (Finset.mem_filter.mp hj).2
    have hi' := Nat.mod_add_div i S
    have hj' := Nat.mod_add_div j S
    have hdiv : i/S < j/S := by
      by_contra hn
      have hm := Nat.mul_le_mul_left S (show j/S ≤ i/S by omega)
      omega
    have hm := Nat.mul_le_mul_left S (show i/S+1 ≤ j/S by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega

/-- Physical small-scale budget for any separated collection of shared
singularity scales. It uses neither a doubling assumption nor the ratios
of masses of individual fine grid cells. -/
theorem actual_common_chain {d : ℕ} (μ : Measure (Param d)) [IsProbabilityMeasure μ]
    {c r₀ : ℝ} (φ : ℝ → ℝ) (hANC : wideGridANC μ c r₀ φ)
    (K H S J₀ j : ℕ) (hK : 3 ≤ K) (hc : 3*c ≤ K)
    (hS : 0 < S) (β : ℝ) (hβ : 0 < β) (ht : β/dyScale H < 1)
    (hH : 2*dyScale H < 1/((d:ℝ)+1))
    (hr₀ : 3*dyScale (J₀+H) ≤ r₀)
    (hsep : ((K:ℝ)+1)*dyScale S ≤ 1)
    (hthin : ((K:ℝ)+1)*dyScale S ≤ β/dyScale H)
    (hφ : ((((2*K+3)^d:ℕ):ℝ≥0∞)*ENNReal.ofReal (φ (β/dyScale H))) ≤ 1/2)
    (Q : Finset (Param d)) (hQ : GridPoints (dyScale j) Q)
    (J : Finset ℕ) (hJ : ∀i∈J,J₀ ≤ i ∧ i+H ≤ j)
    (hgap : ∀i∈J,∀k∈J,i < k → i+S ≤ k)
    (hSing : ∀i∈J,∀x∈Q,actualSingular (Q:Set (Param d)) x (dyScale i) β) :
    (μ (gridCarrier j Q)).toReal ≤       2*((2*K+3)^d:ℕ)*(1/2:ℝ)^J.card := by
  let N : ℝ := ((2*K+3)^d:ℕ)
  have hN : 1 ≤ N := by
    dsimp [N];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity : (2*K+3)^d ≠ 0))
  let F (i:ℕ) := (coarseMass μ K H Q i).toReal
  have hFinite (i:ℕ) : coarseMass μ K H Q i ≠ ∞ :=     ne_of_lt ((coarseMass_le μ K H Q i).trans_lt (ENNReal.natCast_lt_top _))
  have hBound : ∀i∈J,F i ≤ N := by
    intro i hi
    have hh := ENNReal.toReal_mono (ne_of_lt (ENNReal.natCast_lt_top ((2*K+3)^d)))
      (coarseMass_le μ K H Q i)
    simpa only [F,N,ENNReal.toReal_natCast] using hh
  have hDec : ∀i∈J,∀k∈J,i < k → F k ≤ F i/2 := by
    intro i hi k hk hik
    have hscale : dyScale (k+H) ≤ dyScale (i+H)*dyScale S := by
      rw [←dyScale_add']
      exact dyScale_le _ _ (by have hh:= hgap i hi k hk hik;omega)
    have hKpos : 0 ≤ (K:ℝ)+1 := by positivity
    have hsep' : ((K:ℝ)+1)*dyScale (k+H) ≤ dyScale (i+H) := by
      calc
        _ ≤ ((K:ℝ)+1)*(dyScale (i+H)*dyScale S) := mul_le_mul_of_nonneg_left hscale hKpos
        _ = dyScale (i+H)*(((K:ℝ)+1)*dyScale S) := by ring
        _ ≤ dyScale (i+H)*1 := mul_le_mul_of_nonneg_left hsep (dyScale_pos _).le
        _ = _ := mul_one _
    have hthin' : ((K:ℝ)+1)*dyScale (k+H) ≤ β*dyScale i := by
      calc
        _ ≤ ((K:ℝ)+1)*(dyScale (i+H)*dyScale S) := mul_le_mul_of_nonneg_left hscale hKpos
        _ = dyScale (i+H)*(((K:ℝ)+1)*dyScale S) := by ring
        _ ≤ dyScale (i+H)*(β/dyScale H) := mul_le_mul_of_nonneg_left hthin (dyScale_pos _).le
        _ = _ := by rw [dyScale_add'];field_simp [ne_of_gt (dyScale_pos H)] <;> ring
    have hr : 3*dyScale (i+H) ≤ r₀ := by
      have hh := dyScale_le (J₀+H) (i+H) (Nat.add_le_add_right (hJ i hi).1 H)
      linarith
    have hstep := actual_common_step μ φ hANC K H i k hc hik β hβ ht hH hr hsep' hthin' Q (hSing i hi)
    have hu : coarseMass μ K H Q k ≤ (1/2:ℝ≥0∞)*coarseMass μ K H Q i :=       hstep.trans (mul_le_mul_left hφ _)
    have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (hFinite i)) hu
    simpa [F,ENNReal.toReal_mul,div_eq_mul_inv, mul_comm] using hv
  change (μ (gridCarrier j Q)).toReal ≤ 2*N*(1/2:ℝ)^J.card
  rcases J.eq_empty_or_nonempty with he|hne
  · have hu : μ (gridCarrier j Q) ≤ 1 := prob_le_one
    have hu' := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) hu
    rw [ENNReal.toReal_one] at hu'
    simp [he]
    linarith
  · let k := J.max' hne
    have hk : k∈J:= Finset.max'_mem _ _
    have hcarrier := gridCarrier_le_coarseMass μ K H j k hK (hJ k hk).2 Q hQ
    have hm := ENNReal.toReal_mono (hFinite k) hcarrier
    refine hm.trans ((ordered_chain_bound F N J hne hBound hDec).trans ?_)
    have hcJ : J.card = (J.card-1)+1 := by have := Finset.card_pos.mpr hne;omega
    conv_rhs => rw [hcJ,pow_succ]
    ring_nf
    exact le_rfl

end
end R543.Actual
