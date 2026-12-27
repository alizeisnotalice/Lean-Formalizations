module

public import EuclideanBallJN.Caloric

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

variable {K O : Set (Point d)} {ε : ℝ}

theorem heat_small_set (ht : 0 < t) (x : Point d) (hE : MeasurableSet E)
    (hε : 0 < ε) (hm : volume E < ENNReal.ofReal (ε * (√(π*t))^d)) :
    heat t x E ≤ ε := by
  have hn := (hm.trans_le le_top).ne
  have hv : volume.real E ≤ ε * (√(π*t))^d := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε * (√(π*t))^d)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le
  refine (setIntegral_mono_on (kernel_integrable ht x).integrableOn
    (integrableOn_const hn) hE (fun y _ => kernel_bound ht x y)).trans ?_
  rw [setIntegral_const, smul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  exact hv

theorem heat_compact (ht : 0 < t) (x : Point d) (hE : MeasurableSet E)
    (hv : volume E ≠ ∞) (hε : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ heat t x E ≤ heat t x K + ε := by
  have he : ENNReal.ofReal (ε * (√(π*t))^d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K,hK,hc,hm⟩ := hE.exists_isCompact_sdiff_lt hv he
  refine ⟨K,hK,hc,(heat_cover ht x hc.measurableSet (hE.diff hc.measurableSet) ?_).trans
    (add_le_add_right (heat_small_set ht x (hE.diff hc.measurableSet) hε hm) _)⟩
  intro y hy
  by_cases h : y ∈ K
  · exact Or.inl h
  · exact Or.inr ⟨hy,h⟩

theorem heat_open (ht : 0 < t) (x : Point d) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ O ⊇ K, IsOpen O ∧ volume O ≠ ∞ ∧ heat t x (O \ K) ≤ ε := by
  have he : ENNReal.ofReal (ε * (√(π*t))^d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨O,hKO,ho,hv,hm⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt (μ := volume) hK.measure_lt_top.ne he
  exact ⟨O,hKO,ho,hv.ne,heat_small_set ht x (ho.measurableSet.diff hK.measurableSet) hε hm⟩

theorem heat_bottom (hT : 0 < T) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
    ∀ x : Point d, heat τ x K ≤ 1/2 → heat τ x K ≤ heat τ x (O \ K) + ε := by
  obtain ⟨r,hr,hs⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨t,ht,hh⟩ := outside_small d (half_pos hr) hε
  let τ := min t (min T 1)
  have ht0 : 0 < τ := lt_min ht (lt_min hT one_pos)
  refine ⟨τ,ht0, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro x h
  have htail := (hh τ ht0 (min_le_left _ _) x).trans
    (mul_le_of_le_one_right hε.le (show τ ≤ 1 from (min_le_right _ _).trans (min_le_right _ _)))
  by_cases h0 : ∃ y ∈ K, dist x y < r/2
  · obtain ⟨y,hy,hxy⟩ := h0
    have hb : ball x (r/2) ⊆ K ∪ (O \ K) := by
      intro z hz
      by_cases hm : z ∈ K
      · exact Or.inl hm
      · refine Or.inr ⟨hs (mem_thickening_iff.mpr ⟨y,hy,?_⟩),hm⟩
        linarith [dist_triangle z x y, mem_ball.mp hz]
    linarith only [h, heat_cover ht0 x hK.measurableSet
      (hO.measurableSet.diff hK.measurableSet) hb, htail,
      heat_compl ht0 x (measurableSet_ball (x := x) (ε := r/2))]
  · have hsub : K ⊆ (ball x (r/2))ᶜ :=
      fun y hy h' => h0 ⟨y,hy,by rw [dist_comm]; exact h'⟩
    exact ((heat_mono ht0 x hsub).trans htail).trans (le_add_of_nonneg_left (heat_nonneg ht0 _ _))

theorem heat_side (hd : 16 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/1024)
    (hx : Q.radius/2 ≤ dist x Q.center) (hK : IsCompact K)
    (hk : K ⊆ closedBall Q.center (Q.radius/8)) :
    heat t x K ≤ 1/2 * heat T Q.center K := by
  have hh := (kernel_integrable (ht.trans_le hT) Q.center).const_mul (1/2)
  refine (setIntegral_mono_on (kernel_integrable ht x).integrableOn hh.integrableOn
    hK.measurableSet (fun _ hy => kernel_exit hd ht hT hscale hx (hk hy))).trans ?_
  rw [integral_const_mul, heat]

end EuclideanBallJN
