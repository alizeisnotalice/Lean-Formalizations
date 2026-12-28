module

public import R339.CSWZABCCollision
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-! Nonconcentration for the actual grid law. The enlarged denominator is retained. -/
namespace R543.Actual

open MeasureTheory Set Metric R339.Actual R339.CSWZ
open scoped ENNReal NNReal BigOperators Pointwise Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Open affine slab, with the normalized coordinate normal used in the
finite lattice flattening library. -/
def gridSlab {d : ℕ} (v : Param d) (a w : ℝ) : Set (Param d) :=
  {x | |scalarDot v x - a| < w}

theorem gridSlab_measurable {d : ℕ} (v : Param d) (a w : ℝ) :
    MeasurableSet (gridSlab v a w) := by
  have h : Continuous (fun x : Param d => |scalarDot v x-a|) := by
    unfold scalarDot
    fun_prop
  exact measurableSet_lt h.measurable measurable_const

/-- ANC on support centers in the sup metric, with a possibly enlarged
right ball; no doubling condition. -/
def supportedGridANC {d : ℕ} (μ : Measure (Param d)) (c r0 : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ r > 0, r ≤ r0 → ∀ t > 0, t < 1 →
    ∀ v : Param d, unitL1 v → ∀ a : ℝ,
    μ (ball x r ∩ gridSlab v a (t*r)) ≤ ENNReal.ofReal (φ t) * μ (ball x (c*r))

/-- Same ANC statement at arbitrary centers; used only after the actual
recentring proof. -/
def wideGridANC {d : ℕ} (μ : Measure (Param d)) (c r0 : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∀ x : Param d, ∀ r > 0, r ≤ r0 → ∀ t > 0, t < 1 →
    ∀ v : Param d, unitL1 v → ∀ a : ℝ,
    μ (ball x r ∩ gridSlab v a (t*r)) ≤ ENNReal.ofReal (φ t) * μ (ball x (c*r))

theorem wideGridANC_of_supported {d : ℕ} (μ : Measure (Param d)) {c r0 : ℝ}
    (hc : 1 ≤ c) (φ : ℝ → ℝ) (h : supportedGridANC μ c r0 φ) :
    wideGridANC μ (2*c+1) (r0/2) (fun t => φ (t/2)) := by
  intro x r hr hr0 t ht ht1 v hv a
  by_cases hz : μ (ball x r) = 0
  · rw [measure_mono_null inter_subset_left hz]
    exact bot_le
  · obtain ⟨y,hy,hyS⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hz)
    have hxy : dist y x < r := hy
    have hsub : ball x r ∩ gridSlab v a (t*r) ⊆
        ball y (2*r) ∩ gridSlab v a ((t/2)*(2*r)) := by
      rintro z ⟨hz,hz'⟩
      refine ⟨?_,?_⟩
      · exact (dist_triangle z x y).trans_lt (by rw [dist_comm x y]; linarith [show dist z x < r from hz])
      · rw [show (t/2)*(2*r)=t*r by ring]
        exact hz' 
    refine (measure_mono hsub).trans ((h y hyS (2*r) (by positivity) (by linarith)
      (t/2) (by positivity) (by linarith) v hv a).trans ?_)
    gcongr
    intro z hz'
    exact (dist_triangle z y x).trans_lt (by
      have H : dist z y < c*(2*r) := hz'
      nlinarith)

/-- Exact atomic weights attached to physical half-open cells. -/
def gridWeight {d : ℕ} (μ : Measure (Param d)) (j : ℕ) (p : Param d) : ℝ :=
  (μ (gridCell (dyScale j) (gridIndex (dyScale j) p))).toReal

def gridCarrier {d : ℕ} (j : ℕ) (P : Finset (Param d)) : Set (Param d) :=
  gridUnion (dyScale j) (P.image (gridIndex (dyScale j)))

theorem gridCarrier_measurable {d : ℕ} (j : ℕ) (P : Finset (Param d)) :
    MeasurableSet (gridCarrier j P) := gridUnion_measurable _ _

theorem gridWeight_sum_eq {d : ℕ} (μ : Measure (Param d)) [IsFiniteMeasure μ]
    (j : ℕ) (P : Finset (Param d)) (hP : GridPoints (dyScale j) P) :
    ∑ x ∈ P, gridWeight μ j x = (μ (gridCarrier j P)).toReal := by
  have hinj : Set.InjOn (gridIndex (dyScale j)) (P : Set (Param d)) := by
    intro p hp q hq he
    obtain ⟨u,rfl⟩ := hP p hp
    obtain ⟨v,rfl⟩ := hP q hq
    rw [R339.Frostman.gridIndex_center (dyScale_pos j),
      R339.Frostman.gridIndex_center (dyScale_pos j)] at he
    rw [he]
  unfold gridWeight gridCarrier
  rw [gridUnion_measure μ (dyScale_pos j), ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [Finset.sum_image]
  exact fun a ha b hb he => hinj ha hb he

theorem gridCarrier_point {d : ℕ} {j : ℕ} {P : Finset (Param d)}
    (hP : GridPoints (dyScale j) P) {x : Param d} (hx : x ∈ gridCarrier j P) :
    ∃ p ∈ P, dist x p ≤ dyScale j := by
  unfold gridCarrier gridUnion at hx
  obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  refine ⟨p,hp,?_⟩
  have he : snap (dyScale j) p = p := snap_id_grid (dyScale_pos j) _ (hP p hp)
  rw [← he]
  exact grid_dist_center (dyScale_pos j) hx

/-- Exact bounded overlap of balls centered on any subset of a regular grid. -/
theorem gridBall_point_overlap {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (P : Finset (Param d)) (hP : GridPoints ρ P) (K : ℕ) (x : Param d) :
    (P.filter fun p => x ∈ ball p ((K:ℝ)*ρ)).card ≤ (2*K+3)^d := by
  let F := P.filter fun p => x ∈ ball p ((K:ℝ)*ρ)
  have hi : Set.InjOn (gridIndex ρ) (F : Set (Param d)) := by
    intro p hp q hq he
    obtain ⟨u,rfl⟩ := hP p (Finset.mem_filter.mp hp).1
    obtain ⟨v,rfl⟩ := hP q (Finset.mem_filter.mp hq).1
    rw [R339.Frostman.gridIndex_center hρ,R339.Frostman.gridIndex_center hρ] at he
    rw [he]
  have hsub : F.image (gridIndex ρ) ⊆ gridNeighbors ((K:ℤ)+1) (gridIndex ρ x) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    apply gridNeighbors_mem
    have hdist : dist p x ≤ (K:ℝ)*ρ := by
      rw [dist_comm]
      exact (Finset.mem_filter.mp hp).2.le
    exact gridIndex_near hρ p x K hdist
  change F.card ≤ _
  rw [← Finset.card_image_of_injOn hi]
  refine (Finset.card_le_card hsub).trans ?_
  rw [gridNeighbors_card (by positivity)]
  rw [show (2*((K:ℤ)+1)+1).toNat = 2*K+3 by omega]

theorem gridBall_measure_overlap {d : ℕ} (μ : Measure (Param d)) {ρ : ℝ}
    (hρ : 0 < ρ) (P : Finset (Param d)) (hP : GridPoints ρ P) (K : ℕ)
    (S : Set (Param d)) (hS : MeasurableSet S) :
    (∑ p ∈ P, μ (ball p ((K:ℝ)*ρ) ∩ S)) ≤ ((2*K+3)^d:ℕ) * μ S := by
  let ν := μ.restrict S
  let f (p : Param d) := (ball p ((K:ℝ)*ρ)).indicator (1 : Param d → ℝ≥0∞)
  calc
    _ = ∑ p ∈ P, ∫⁻ x, f p x ∂ν := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [show (∫⁻ x,f p x ∂ν)=ν (ball p ((K:ℝ)*ρ)) from
        lintegral_indicator_one measurableSet_ball,
          Measure.restrict_apply measurableSet_ball]
    _ = ∫⁻ x, ∑ p ∈ P, f p x ∂ν :=
      (lintegral_finsetSum P fun p _ => measurable_one.indicator measurableSet_ball).symm
    _ ≤ ∫⁻ _ : Param d, (((2*K+3)^d:ℕ):ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro x
      simp only [f,Set.indicator_apply,Pi.one_apply,←Finset.sum_filter]
      simpa using (show (((P.filter fun p=>x∈ball p ((K:ℝ)*ρ)).card:ℕ):ℝ≥0∞)≤
        (((2*K+3)^d:ℕ):ℝ≥0∞) from by exact_mod_cast gridBall_point_overlap hρ P hP K x)
    _ = _ := by simp [ν]

end
end R543.Actual
