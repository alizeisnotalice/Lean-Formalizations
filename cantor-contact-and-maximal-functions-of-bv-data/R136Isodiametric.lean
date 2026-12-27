module

public import Mathlib
public import R136.BVStepDensityUpgrade

/-!
# Euclidean isodiametric inequality by two-point rearrangement

Among compact subsets of the radius-2r ball of prescribed minimum volume and
diameter at most 2r, maximize the volume inside the radius-r ball. If some mass
remains outside, reflect an exterior support point to a missing interior point.
Polarization about their bisector improves the objective and cannot increase
diameter. The compactness argument uses the Vietoris topology.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set Filter TopologicalSpace EuclideanGeometry AffineSubspace R136
open scoped ENNReal Topology Classical

namespace PTZ.R136

set_option maxHeartbeats 3000000
variable {n : ℕ}

/-- Plane calibration shows that all Euclidean isometries preserve volume on every set. -/
lemma iso_vol (e : BVSpace n ≃ᵢ BVSpace n) (S : Set (BVSpace n)) :
    volume (e ⁻¹' S) = volume S := by
  rw [← normalized_hausdorff_volume n,Measure.smul_apply,Measure.smul_apply,
    e.hausdorffMeasure_preimage]

/-- Compact-set volume in a closed window is upper semicontinuous. -/
lemma window_usc {B : Set (BVSpace n)} (hB : IsClosed B) :
    UpperSemicontinuous (fun K : Compacts (BVSpace n) => volume ((K : Set _) ∩ B)) := by
  intro K t ht
  obtain ⟨U,hU,ho,hlt⟩ := ((K : Set _) ∩ B).exists_isOpen_lt_of_lt t ht
  have hsub : (K : Set _) ⊆ U ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl (hU ⟨hx,h⟩)
    · exact Or.inr h
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen (ho.union hB.isOpen_compl)).mem_nhds
    (show K ∈ {L : Compacts (BVSpace n) | ↑L ⊆ U ∪ Bᶜ} from hsub)] with L hL
  apply lt_of_le_of_lt _ hlt
  apply measure_mono
  intro x hx
  rcases hL hx.1 with h|h
  · exact h
  · exact (h hx.2).elim

set_option backward.isDefEq.respectTransparency false in
/-- Compactness of the class of competitors, including the diameter constraint. -/
lemma competitors_compact (r : ℝ) (m : ℝ≥0∞) :
    IsCompact {K : Compacts (BVSpace n) | (K : Set (BVSpace n)) ⊆ closedBall 0 (2*r) ∧
      m ≤ volume (K : Set (BVSpace n)) ∧ ∀ p ∈ (K : Set (BVSpace n)), ∀ q ∈ (K : Set (BVSpace n)), dist p q ≤ 2*r} := by
  have hu : UpperSemicontinuous (fun K : Compacts (BVSpace n) => volume (K : Set (BVSpace n))) := by
    simpa only [inter_univ] using window_usc (n := n) isClosed_univ
  have hd : IsClosed {K : Compacts (BVSpace n) | ∀ p ∈ (K : Set (BVSpace n)), ∀ q ∈ (K : Set (BVSpace n)), dist p q ≤ 2*r} := by
    let D := {z : BVSpace n × BVSpace n | dist z.1 z.2 ≤ 2*r}
    have hc : IsClosed D := isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have h := (Compacts.isClosed_subsets_of_isClosed hc).preimage
      (Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
    convert h using 1
    ext K
    change (∀ p ∈ (K : Set (BVSpace n)), ∀ q ∈ (K : Set (BVSpace n)), dist p q ≤ 2*r) ↔
      ((K : Set (BVSpace n)) ×ˢ (K : Set (BVSpace n))) ⊆ D
    constructor
    · intro H z hz
      exact H z.1 hz.1 z.2 hz.2
    · intro H p hp q hq
      have hpair : (p,q) ∈ (K : Set (BVSpace n)) ×ˢ (K : Set (BVSpace n)) := ⟨hp,hq⟩
      have hh : (p,q) ∈ D := H hpair
      exact hh
  exact (Compacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : BVSpace n) (2*r))).inter_right
    ((hu.isClosed_preimage m).inter hd)

/-- Reflection across the perpendicular bisector of the two selected points. -/
def mirror (x y : BVSpace n) : BVSpace n ≃ᵢ BVSpace n :=
  (reflection (perpBisector x y)).toIsometryEquiv

/-- The reflection is involutive. -/
lemma mirror_twice (x y p : BVSpace n) : mirror x y (mirror x y p) = p :=
  reflection_reflection _ _

/-- The exterior point is sent to the chosen interior point. -/
lemma mirror_left (x y : BVSpace n) : mirror x y x = y :=
  reflection_perpBisector_left x y

/-- The interior point is sent to the chosen exterior point. -/
lemma mirror_right (x y : BVSpace n) : mirror x y y = x :=
  reflection_perpBisector_right y x

/-- Reflection of a far point shortens the distance to every near point.
The segment crosses the perpendicular bisector. -/
lemma mirror_shortens {x y p q : BVSpace n}
    (hp : dist p y ≤ dist p x) (hq : dist q x ≤ dist q y) :
    dist p (mirror x y q) ≤ dist p q := by
  obtain ⟨z,hz,he⟩ := (convex_segment (𝕜:=ℝ) p q).isPreconnected.intermediate_value₂
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    (continuous_id.dist (continuous_const (y := y))).continuousOn
    (continuous_id.dist (continuous_const (y := x))).continuousOn hp hq
  have hmem : z ∈ perpBisector x y := mem_perpBisector_iff_dist_eq.mpr he.symm
  have h : dist z (mirror x y q) = dist z q := dist_reflection_eq_of_mem _ hmem q
  exact (dist_triangle p z _).trans_eq (by rw [h,dist_add_dist_of_mem_segment hz])

/-- The side of the bisector containing the selected interior point. -/
def nearSide (x y : BVSpace n) : Set (BVSpace n) := {p | dist p y ≤ dist p x}

/-- The near side is closed. -/
lemma nearSide_closed (x y : BVSpace n) : IsClosed (nearSide x y) :=
  isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Keep paired points and replace each unpaired point by its nearer reflection. -/
def polarize (x y : BVSpace n) (K : Set (BVSpace n)) : Set (BVSpace n) :=
  ((K ∪ mirror x y ⁻¹' K) ∩ nearSide x y) ∪ (K ∩ mirror x y ⁻¹' K)

/-- Compactness is preserved by polarization. -/
lemma polarize_compact (x y : BVSpace n) {K : Set (BVSpace n)} (hk : IsCompact K) :
    IsCompact (polarize x y K) := by
  have hi : IsCompact (mirror x y ⁻¹' K) := (mirror x y).toHomeomorph.isCompact_preimage.mpr hk
  exact ((hk.union hi).inter_right (nearSide_closed x y)).union (hk.inter hi)

/-- Each point of the new set has at least one preimage in the old set.
A point retained on the far side has both preimages. -/
lemma polarize_mem {x y p : BVSpace n} {K : Set (BVSpace n)} (h : p ∈ polarize x y K) :
    (p ∈ K ∨ mirror x y p ∈ K) ∧ (p ∉ nearSide x y → p ∈ K ∧ mirror x y p ∈ K) := by
  rcases h with ⟨ha,hb⟩|h
  · exact ⟨ha,fun hn => (hn hb).elim⟩
  · exact ⟨Or.inl h.1,fun _ => h⟩

/-- Polarization preserves an upper bound on all pairwise distances. -/
lemma polarize_dist {x y : BVSpace n} {K : Set (BVSpace n)} {D : ℝ}
    (hd : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D) :
    ∀ p ∈ polarize x y K, ∀ q ∈ polarize x y K, dist p q ≤ D := by
  let f := mirror x y
  have mixed (p q : BVSpace n) (hp : p ∈ polarize x y K) (hq : q ∈ polarize x y K)
      (hp' : p ∈ K) (hq' : f q ∈ K) : dist p q ≤ D := by
    by_cases h : p ∈ nearSide x y
    · by_cases h' : q ∈ nearSide x y
      · have hfar : dist (f q) x ≤ dist (f q) y := by
          have hx : dist (f q) x = dist q y := by
            simpa only [f,mirror_right] using (mirror x y).dist_eq q y
          have hy : dist (f q) y = dist q x := by
            simpa only [f,mirror_left] using (mirror x y).dist_eq q x
          rw [hx,hy]
          exact h'
        have ht := mirror_shortens (x := x) (y := y) (p := p) h hfar
        rw [show mirror x y (f q) = q from mirror_twice _ _ _] at ht
        exact ht.trans (hd _ hp' _ hq')
      · exact hd _ hp' _ ((polarize_mem hq).2 h').1
    · exact (f.dist_eq p q).symm.le.trans (hd _ ((polarize_mem hp).2 h).2 _ hq')
  intro p hp q hq
  rcases (polarize_mem hp).1 with hp'|hp' <;> rcases (polarize_mem hq).1 with hq'|hq'
  · exact hd _ hp' _ hq'
  · exact mixed p q hp hq hp' hq'
  · rw [dist_comm]
    exact mixed q p hq hp hq' hp'
  · exact (f.dist_eq p q).symm.le.trans (hd _ hp' _ hq')

/-- The far-side points that actually move. -/
def moved (x y : BVSpace n) (K : Set (BVSpace n)) :=
  K ∩ ((nearSide x y)ᶜ ∩ mirror x y ⁻¹' Kᶜ)

/-- A moved point is reflected into the new set and outside the original one. -/
lemma moved_target {x y p : BVSpace n} {K : Set (BVSpace n)} (h : p ∈ moved x y K) :
    mirror x y p ∈ polarize x y K ∧ mirror x y p ∉ K := by
  refine ⟨Or.inl ⟨Or.inr ?_,?_⟩,h.2.2⟩
  · change mirror x y (mirror x y p) ∈ K
    rw [mirror_twice]
    exact h.1
  · have ht : dist p x < dist p y := lt_of_not_ge h.2.1
    change dist (mirror x y p) y ≤ dist (mirror x y p) x
    simpa only [mirror_left,mirror_right,(mirror x y).dist_eq] using
      (show dist (mirror x y p) (mirror x y x) ≤ dist (mirror x y p) (mirror x y y) by
        rw [(mirror x y).dist_eq,(mirror x y).dist_eq]
        exact ht.le)

/-- Only moved points can be lost. -/
lemma unmoved_mem {x y p : BVSpace n} {K : Set (BVSpace n)}
    (hp : p ∈ K) (h : p ∉ moved x y K) : p ∈ polarize x y K := by
  by_cases hnear : p ∈ nearSide x y
  · exact Or.inl ⟨Or.inl hp,hnear⟩
  · exact Or.inr ⟨hp,Classical.byContradiction fun hn => h ⟨hp,hnear,hn⟩⟩

/-- The new volume in a measurable window counts all points that stayed and all
moved points landing in the window. -/
lemma polarize_window (x y : BVSpace n) {K B : Set (BVSpace n)}
    (hk : IsCompact K) (hB : MeasurableSet B) :
    volume ((K ∩ B) \ moved x y K) + volume (moved x y K ∩ mirror x y ⁻¹' B) ≤
      volume (polarize x y K ∩ B) := by
  let A := moved x y K
  let f := mirror x y
  have hm : MeasurableSet A := hk.measurableSet.inter
    ((nearSide_closed x y).measurableSet.compl.inter
      (f.continuous.measurable hk.measurableSet.compl))
  have he : volume (A ∩ f ⁻¹' B) = volume (f ⁻¹' A ∩ B) := by
    rw [← iso_vol f (A ∩ f ⁻¹' B)]
    congr 1
    ext p
    simp only [mem_preimage,mem_inter_iff,f,mirror_twice]
  have hd : Disjoint ((K ∩ B) \ A) (f ⁻¹' A ∩ B) := by
    apply Set.disjoint_left.mpr
    intro p hp hp'
    have ht := (moved_target (p := f p) hp'.1).2
    rw [show mirror x y (f p) = p from mirror_twice _ _ _] at ht
    exact ht hp.1.1
  rw [he,← measure_union hd ((f.continuous.measurable hm).inter hB)]
  apply measure_mono
  rintro p (hp|hp)
  · exact ⟨unmoved_mem hp.1.1 hp.2,hp.1.2⟩
  · have ht := (moved_target (p := f p) hp.1).1
    rw [show mirror x y (f p) = p from mirror_twice _ _ _] at ht
    exact ⟨ht,hp.2⟩

/-- The total volume does not decrease. -/
lemma polarize_volume (x y : BVSpace n) {K : Set (BVSpace n)} (hk : IsCompact K) :
    volume K ≤ volume (polarize x y K) := by
  let A := moved x y K
  have hm : MeasurableSet A := hk.measurableSet.inter
    ((nearSide_closed x y).measurableSet.compl.inter
      ((mirror x y).continuous.measurable hk.measurableSet.compl))
  have ha : K ∩ A = A := inter_eq_self_of_subset_right inter_subset_left
  have h := polarize_window x y hk MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at h
  rw [← measure_sdiff_add_inter K hm,ha]
  exact h

/-- The reflecting plane places the origin on the near side. -/
lemma reflect_radial {x y p : BVSpace n} (hy : ‖y‖ ≤ ‖x‖) (hp : p ∉ nearSide x y) :
    ‖mirror x y p‖ ≤ ‖p‖ := by
  have h : dist (0 : BVSpace n) y ≤ dist 0 x := by simpa using hy
  simpa using mirror_shortens h (show dist p x ≤ dist p y from (lt_of_not_ge hp).le)

/-- Centered containing balls are preserved. -/
lemma polarize_ball {x y : BVSpace n} (hy : ‖y‖ ≤ ‖x‖) {K : Set (BVSpace n)}
    {R : ℝ} (hK : K ⊆ closedBall 0 R) : polarize x y K ⊆ closedBall 0 R := by
  intro p hp
  by_cases h : p ∈ K
  · exact hK h
  have hnear : p ∈ nearSide x y := Classical.byContradiction fun hh =>
    h ((polarize_mem hp).2 hh).1
  have ha := hK ((polarize_mem hp).1.resolve_left h)
  have h0 : dist (0 : BVSpace n) y ≤ dist 0 x := by simpa using hy
  have hfar : dist (mirror x y p) x ≤ dist (mirror x y p) y := by
    have hx : dist (mirror x y p) x = dist p y := by
      simpa only [mirror_right] using (mirror x y).dist_eq p y
    have hy' : dist (mirror x y p) y = dist p x := by
      simpa only [mirror_left] using (mirror x y).dist_eq p x
    rw [hx,hy']
    exact hnear
  have ht := mirror_shortens h0 hfar
  rw [mirror_twice,dist_comm,dist_comm (0 : BVSpace n)] at ht
  exact mem_closedBall.mpr (ht.trans (mem_closedBall.mp ha))

set_option backward.isDefEq.respectTransparency false in
/-- A support point outside the observation ball moved to a missing interior point
causes a strict increase in the observed volume. -/
lemma polarize_improves {x y : BVSpace n} {K : Set (BVSpace n)} (hk : IsCompact K)
    {r : ℝ} (hx : r < ‖x‖) (hy : ‖y‖ < r) (hym : y ∉ K)
    (hs : x ∈ (volume.restrict (K \ closedBall 0 r)).support) :
    volume (K ∩ closedBall 0 r) < volume (polarize x y K ∩ closedBall 0 r) := by
  let B := closedBall (0 : BVSpace n) r
  let f := mirror x y
  let A := moved x y K
  have hm : MeasurableSet A := hk.measurableSet.inter
    ((nearSide_closed x y).measurableSet.compl.inter (f.continuous.measurable hk.measurableSet.compl))
  have hB : MeasurableSet B := measurableSet_closedBall
  have hi : A ∩ B ⊆ A ∩ f ⁻¹' B := by
    intro p hp
    refine ⟨hp.1,?_⟩
    have ht := reflect_radial (hy.trans hx).le hp.1.2.1
    simpa only [mem_preimage,B,mem_closedBall,dist_zero_right,f] using
      ht.trans (show ‖p‖ ≤ r by simpa [B,mem_closedBall] using hp.2)
  have hpos : 0 < volume ((A ∩ f ⁻¹' B) \ (A ∩ B)) := by
    let U := (nearSide x y)ᶜ ∩ f ⁻¹' (Kᶜ ∩ ball 0 r)
    have hU : IsOpen U := (nearSide_closed x y).isOpen_compl.inter
      ((hk.isClosed.isOpen_compl.inter isOpen_ball).preimage f.continuous)
    have hxy : x ≠ y := by intro h; rw [h] at hx; exact (not_lt_of_ge hx.le) hy
    have hux : x ∈ U := by
      refine ⟨?_,?_⟩
      · change ¬dist x y ≤ dist x x
        rw [dist_self]
        exact not_le_of_gt (dist_pos.mpr hxy)
      change f x ∈ Kᶜ ∩ ball 0 r
      rw [show f x = y from mirror_left _ _]
      exact ⟨hym,by simpa [mem_ball] using hy⟩
    have hν := (Measure.mem_support_iff_forall x).mp hs U (hU.mem_nhds hux)
    rw [Measure.restrict_apply hU.measurableSet] at hν
    have hsub : U ∩ (K \ closedBall 0 r) ⊆ (A ∩ f ⁻¹' B) \ (A ∩ B) := by
      rintro p ⟨⟨hp,hp',hp''⟩,hK,hout⟩
      change p ∈ (A ∩ f ⁻¹' B) \ (A ∩ B)
      refine ⟨⟨?_,?_⟩,?_⟩
      · change p ∈ moved x y K
        exact ⟨hK,hp,hp'⟩
      · have hball : f p ∈ ball (0 : BVSpace n) r := hp''
        exact (ball_subset_closedBall : ball (0 : BVSpace n) r ⊆ closedBall 0 r) hball
      · intro h
        exact hout h.2
    exact hν.trans_le (measure_mono hsub)
  have hlt : volume (A ∩ B) < volume (A ∩ f ⁻¹' B) := by
    have hh := measure_inter_add_sdiff (μ := volume) (A ∩ f ⁻¹' B) (hm.inter hB)
    rw [inter_eq_self_of_subset_right hi] at hh
    rw [← hh]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono inter_subset_right)) hpos.ne'
  have he : (K ∩ B) ∩ A = A ∩ B := by
    have hsub : A ⊆ K := inter_subset_left
    exact Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
  have he' := measure_sdiff_add_inter (μ := volume) (K ∩ B) hm
  rw [he] at he'
  rw [← he']
  have hf : volume ((K ∩ B) \ A) ≠ ⊤ := ne_top_of_le_ne_top hk.measure_lt_top.ne
    (measure_mono fun _ h => h.1.1)
  exact (ENNReal.add_lt_add_left hf hlt).trans_le (polarize_window x y hk hB)

/-- A point outside the radius-r ball forbids an interior point in the opposite
direction when the diameter bound is 2r. -/
lemma missing_inside {x : BVSpace n} {K : Set (BVSpace n)} {r : ℝ}
    (hK : K ⊆ closedBall 0 (2*r)) (hx : x ∈ K) (hout : r < ‖x‖)
    (hd : ∀ p ∈ (K : Set (BVSpace n)), ∀ q ∈ (K : Set (BVSpace n)), dist p q ≤ 2*r) :
    ∃ y : BVSpace n, ‖y‖ < r ∧ y ∉ K := by
  have hxr : ‖x‖ ≤ 2*r := by simpa [mem_closedBall] using hK hx
  have hxp : 0 < ‖x‖ := by linarith
  obtain ⟨t,ht,ht'⟩ := exists_between (show 2*r - ‖x‖ < r by linarith)
  have htp : 0 < t := by linarith
  let y := -((t / ‖x‖) • x)
  have hy : ‖y‖ = t := by
    unfold y
    rw [norm_neg,norm_smul,
      Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hxp.ne']
  refine ⟨y,hy.trans_lt ht',?_⟩
  intro hm
  have he : dist x y = ‖x‖ + t := by
    rw [dist_eq_norm,show x - y = (1 + t / ‖x‖) • x by rw [add_smul,one_smul]; simp [y],
      norm_smul,Real.norm_of_nonneg (by positivity),add_mul,one_mul,div_mul_cancel₀ _ hxp.ne']
  linarith [hd x hx y hm]

set_option backward.isDefEq.respectTransparency false in
/-- The optimal compact competitor fits in the volume of the radius-r ball. -/
lemma compact_isodiametric {K : Set (BVSpace n)} (hk : IsCompact K) {r : ℝ}
    (hK : K ⊆ closedBall 0 (2*r)) (hd : ∀ p ∈ (K : Set (BVSpace n)), ∀ q ∈ (K : Set (BVSpace n)), dist p q ≤ 2*r) :
    volume K ≤ volume (closedBall (0 : BVSpace n) r) := by
  have hc := competitors_compact (n := n) r (volume K)
  have hu := window_usc (isClosed_closedBall (x := (0 : BVSpace n)) (ε := r))
  let S : Set (Compacts (BVSpace n)) := {L | (L : Set (BVSpace n)) ⊆ closedBall 0 (2*r) ∧
      volume K ≤ volume (L : Set (BVSpace n)) ∧
      ∀ p ∈ (L : Set (BVSpace n)), ∀ q ∈ (L : Set (BVSpace n)), dist p q ≤ 2*r}
  let Kc : Compacts (BVSpace n) := ⟨K,hk⟩
  have hKc : Kc ∈ S := ⟨hK,le_rfl,hd⟩
  have hSc : IsCompact S := hc
  obtain ⟨L,hLS,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨Kc,hKc⟩ hSc (hu.upperSemicontinuousOn S)
  obtain ⟨hL,hvol,hdiam⟩ := hLS
  by_contra! h
  have hpos : volume ((L : Set (BVSpace n)) \ closedBall 0 r) ≠ 0 := by
    intro he
    have ht := measure_inter_add_sdiff (μ := volume) (L : Set (BVSpace n)) (measurableSet_closedBall
      (x := (0 : BVSpace n)) (ε := r))
    rw [he,add_zero] at ht
    exact (not_le_of_gt h) (hvol.trans (ht.symm.le.trans (measure_mono inter_subset_right)))
  obtain ⟨x,⟨hx,ho⟩,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (p := fun x => x ∈ (volume.restrict ((L : Set (BVSpace n)) \ closedBall 0 r)).support)
    Measure.support_mem_ae
  have hout : r < ‖x‖ := by simpa [mem_closedBall] using ho
  obtain ⟨y,hy,hym⟩ := missing_inside hL hx hout hdiam
  let M : Compacts (BVSpace n) := ⟨polarize x y L,polarize_compact x y L.isCompact⟩
  exact (not_le_of_gt (polarize_improves L.isCompact hout hy hym hs))
    (isMaxOn_iff.mp hmax M ⟨polarize_ball (hy.trans hout).le hL,
      hvol.trans (polarize_volume x y L.isCompact),polarize_dist hdiam⟩)

/-- The isodiametric inequality for arbitrary sets of finite extended diameter. -/
theorem euclidean_isodiametric (S : Set (BVSpace n)) (hf : ediam S ≠ ⊤) :
    volume S ≤ volume (closedBall (0 : BVSpace n) (diam S / 2)) := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,measure_empty]; exact zero_le
  let f := IsometryEquiv.addRight x
  let K := f ⁻¹' closure S
  have hbd : Bornology.IsBounded S := isBounded_iff_ediam_ne_top.mpr hf
  have hk : IsCompact K := f.toHomeomorph.isCompact_preimage.mpr
    (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hbd.closure⟩)
  have hd (p) (hp : p ∈ K) (q) (hq : q ∈ K) : dist p q ≤ 2 * (diam S / 2) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← f.dist_eq,← diam_closure]
    exact dist_le_diam_of_mem hbd.closure hp hq
  have h0 : (0 : BVSpace n) ∈ K := by
    show (0 : BVSpace n) + x ∈ closure S
    simpa using (subset_closure hx : x ∈ closure S)
  have h := compact_isodiametric hk (fun p hp => hd p hp 0 h0) hd
  rw [show volume K = volume (closure S) from iso_vol f _] at h
  exact (measure_mono subset_closure).trans h

end PTZ.R136
