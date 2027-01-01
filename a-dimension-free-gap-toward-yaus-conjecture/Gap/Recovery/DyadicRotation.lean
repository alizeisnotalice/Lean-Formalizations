module

public import Gap.Recovery.AnnulusMovement
public import Mathlib.Analysis.Convex.Mul

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set

/-- The product of 2^m independent rotation increments, organized in
successive equal-time halves. -/
def DyadicRotationSegment (G : Type*) : ℕ → Type _
  | 0 => G
  | m+1 => DyadicRotationSegment G m × DyadicRotationSegment G m

instance instMeasurableSpaceDyadicRotationSegment {G : Type*} [MeasurableSpace G] :
    (m : ℕ) → MeasurableSpace (DyadicRotationSegment G m)
  | 0 => ‹MeasurableSpace G›
  | m+1 => @Prod.instMeasurableSpace _ _
    (instMeasurableSpaceDyadicRotationSegment m) (instMeasurableSpaceDyadicRotationSegment m)

def dyadicRotationEndpoint {G : Type*} [Mul G] : (m : ℕ) → DyadicRotationSegment G m → G
  | 0, g => g
  | m+1, p => dyadicRotationEndpoint m p.1 * dyadicRotationEndpoint m p.2

def dyadicRotationLaw {G : Type*} [MeasurableSpace G] (law : ℝ → Measure G) :
    (m : ℕ) → ℝ → Measure (DyadicRotationSegment G m)
  | 0, t => law t
  | m+1, t => (dyadicRotationLaw law m (t/2)).prod (dyadicRotationLaw law m (t/2))

theorem dyadicRotationEndpoint_measurable {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G] :
    ∀ m : ℕ, Measurable (dyadicRotationEndpoint (G := G) m) := by
  intro m
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    exact (ih.comp measurable_fst).mul (ih.comp measurable_snd)

section RotationLaw

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableMul₂ G] [BorelSpace H] in
theorem dyadicRotationLaw_probability (L : HalfTimeRotationLaw G H) :
    ∀ (m : ℕ) {t : ℝ}, 0 < t → IsProbabilityMeasure (dyadicRotationLaw L.law m t) := by
  intro m
  induction m with
  | zero => exact fun ht => L.probability _ ht
  | succ m ih =>
    intro t ht
    let _ := ih (half_pos ht)
    change IsProbabilityMeasure ((dyadicRotationLaw L.law m (t/2)).prod
      (dyadicRotationLaw L.law m (t/2)))
    infer_instance

omit [BorelSpace H] in
theorem dyadicRotationLaw_endpoint (L : HalfTimeRotationLaw G H) :
    ∀ (m : ℕ) {t : ℝ}, 0 < t →
      (dyadicRotationLaw L.law m t).map (dyadicRotationEndpoint m) = L.law t := by
  intro m
  induction m with
  | zero =>
    intro t ht
    exact Measure.map_id
  | succ m ih =>
    intro t ht
    let μ := dyadicRotationLaw L.law m (t/2)
    let ν := L.law (t/2)
    have : IsProbabilityMeasure μ := dyadicRotationLaw_probability L m (half_pos ht)
    have : IsProbabilityMeasure ν := L.probability _ (half_pos ht)
    let f := dyadicRotationEndpoint (G := G) m
    let mul : G × G → G := fun p => p.1 * p.2
    have hf : Measurable f := dyadicRotationEndpoint_measurable m
    have hm : Measurable mul := measurable_fst.mul measurable_snd
    have hν : μ.map f = ν := ih (half_pos ht)
    have hs : ((ν.prod ν).map mul) = L.law t := by
      have h := L.halfTime t ht
      symm
      refine h.trans ?_
      change (ν.prod ν).map (mul ∘ Prod.swap) = _
      rw [← Measure.map_map hm measurable_swap, Measure.prod_swap]
    change (μ.prod μ).map (mul ∘ Prod.map f f) = L.law t
    rw [← Measure.map_map hm (hf.prodMap hf), ← Measure.map_prod_map μ μ hf hf, hν, hs]

def dyadicRotationDisplacement (L : HalfTimeRotationLaw G H) (a : H) :
    (m : ℕ) → DyadicRotationSegment G m → ℝ
  | 0, g => ‖L.rotation g a - a‖
  | m+1, p => ‖L.rotation (dyadicRotationEndpoint m p.1) a - a‖ +
      max (dyadicRotationDisplacement L a m p.1) (dyadicRotationDisplacement L a m p.2)

omit [MeasurableMul₂ G] [BorelSpace H] in
theorem dyadicRotationDisplacement_nonneg (L : HalfTimeRotationLaw G H) (a : H) :
    ∀ (m : ℕ) (p : DyadicRotationSegment G m), 0 ≤ dyadicRotationDisplacement L a m p := by
  intro m
  induction m with
  | zero => exact fun p => norm_nonneg _
  | succ m ih =>
    intro p
    exact add_nonneg (norm_nonneg _) ((ih p.1).trans (le_max_left _ _))

theorem dyadicRotationDisplacement_measurable (L : HalfTimeRotationLaw G H) (a : H) :
    ∀ m, Measurable (dyadicRotationDisplacement L a m) := by
  intro m
  induction m with
  | zero =>
    exact ((continuous_id.sub continuous_const).norm.measurable).comp (L.measurable_rotate a)
  | succ m ih =>
    have hM : Measurable (fun p : DyadicRotationSegment G m × DyadicRotationSegment G m =>
        L.rotation (dyadicRotationEndpoint m p.1) a) :=
      (L.measurable_rotate a).comp ((dyadicRotationEndpoint_measurable m).comp measurable_fst)
    exact (((continuous_id.sub continuous_const).norm.measurable).comp hM).add
      ((ih.comp measurable_fst).max (ih.comp measurable_snd))

omit [MeasurableMul₂ G] [BorelSpace H] in
theorem dyadicRotationDisplacement_le (L : HalfTimeRotationLaw G H) {a : H} (ha : ‖a‖ = 1) :
    ∀ (m : ℕ) (p : DyadicRotationSegment G m), dyadicRotationDisplacement L a m p ≤ 2*((m:ℝ)+1) := by
  intro m
  induction m with
  | zero =>
    intro g
    simpa [dyadicRotationDisplacement] using L.norm_move_le g ha
  | succ m ih =>
    intro p
    have hm := max_le (ih p.1) (ih p.2)
    have h₂ := L.norm_move_le (dyadicRotationEndpoint m p.1) ha
    change ‖L.rotation (dyadicRotationEndpoint m p.1) a - a‖ +
      max (dyadicRotationDisplacement L a m p.1) (dyadicRotationDisplacement L a m p.2) ≤ _
    push_cast
    linarith only [hm,h₂]

end RotationLaw

theorem fourth_pow_add_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^4 ≤ 512*a^4 + (3/2)*b^4 := by
  have h := (convexOn_pow (𝕜 := ℝ) 4).2
    (show 8*a ∈ Ici (0 : ℝ) from show 0 ≤ 8*a by positivity)
    (show (8/7)*b ∈ Ici (0 : ℝ) from show 0 ≤ (8/7)*b by positivity)
    (show 0 ≤ (1/8 : ℝ) from by norm_num) (show 0 ≤ (7/8 : ℝ) from by norm_num)
    (show (1/8 : ℝ) + 7/8 = 1 from by norm_num)
  simp only [smul_eq_mul] at h
  nlinarith only [h, pow_nonneg hb 4]

section RotationLaw
variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableMul₂ G] in
theorem fourth_displacement_integrable (L : HalfTimeRotationLaw G H) {a : H} (ha : ‖a‖ = 1)
    (μ : Measure G) [IsFiniteMeasure μ] : Integrable (fun g => ‖L.rotation g a - a‖ ^ 4) μ := by
  have hm : Measurable (fun g => ‖L.rotation g a - a‖ ^ 4) :=
    (((continuous_id.sub continuous_const).norm.pow 4).measurable).comp (L.measurable_rotate a)
  refine Integrable.of_bound hm.aestronglyMeasurable (2^4) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_move_le g ha) _

theorem dyadicRotationDisplacement_fourth_integrable (L : HalfTimeRotationLaw G H) {a : H}
    (ha : ‖a‖ = 1) (m : ℕ) (μ : Measure (DyadicRotationSegment G m)) [IsFiniteMeasure μ] :
    Integrable (fun p => dyadicRotationDisplacement L a m p ^ 4) μ := by
  refine Integrable.of_bound ((dyadicRotationDisplacement_measurable L a m).pow_const (4 : ℕ)).aestronglyMeasurable
    ((2*((m:ℝ)+1))^4) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (dyadicRotationDisplacement_nonneg L a m p) _)]
  exact pow_le_pow_left₀ (dyadicRotationDisplacement_nonneg L a m p)
    (dyadicRotationDisplacement_le L ha m p) _

omit [MeasurableMul₂ G] [BorelSpace H] in
theorem dyadicRotationDisplacement_prefix_bound (L : HalfTimeRotationLaw G H) (a : H) :
    ∀ (m : ℕ) (p : DyadicRotationSegment G m),
      ‖L.rotation (dyadicRotationEndpoint m p) a - a‖ ≤ dyadicRotationDisplacement L a m p := by
  intro m
  induction m with
  | zero => exact fun p => le_rfl
  | succ m ih =>
    intro p
    let g := dyadicRotationEndpoint m p.1
    let h := dyadicRotationEndpoint m p.2
    change ‖L.rotation (g*h) a - a‖ ≤ ‖L.rotation g a - a‖ +
      max (dyadicRotationDisplacement L a m p.1) (dyadicRotationDisplacement L a m p.2)
    rw [L.rotation_mul]
    calc
      _ = ‖L.rotation g (L.rotation h a - a) + (L.rotation g a - a)‖ := by
        rw [map_sub, sub_add_sub_cancel]
      _ ≤ ‖L.rotation h a - a‖ + ‖L.rotation g a - a‖ := by
        simpa only [(L.rotation g).norm_map] using
          norm_add_le (L.rotation g (L.rotation h a - a)) (L.rotation g a - a)
      _ ≤ _ := by
        rw [add_comm ‖L.rotation h a - a‖]
        exact add_le_add_right ((ih p.2).trans (le_max_right _ _)) _

end RotationLaw

def dyadicRotationCheckpoints {G : Type*} [Monoid G] :
    (m : ℕ) → DyadicRotationSegment G m → List G
  | 0, g => [1, g]
  | m+1, p => dyadicRotationCheckpoints m p.1 ++
      (dyadicRotationCheckpoints m p.2).map (fun g => dyadicRotationEndpoint m p.1 * g)

section RotationLaw
variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableMul₂ G] [BorelSpace H] in
theorem dyadicRotationDisplacement_checkpoint (L : HalfTimeRotationLaw G H) (a : H) :
    ∀ (m : ℕ) (p : DyadicRotationSegment G m) {g},
      g ∈ dyadicRotationCheckpoints m p →
      ‖L.rotation g a - a‖ ≤ dyadicRotationDisplacement L a m p := by
  intro m
  induction m with
  | zero =>
    intro p g hg
    change G at p
    change g ∈ ([1,p] : List G) at hg
    have hg' : g = 1 ∨ g = p := by simpa using hg
    rcases hg' with rfl | rfl
    · have he : L.rotation 1 a = a := by
        have h := L.rotation_mul 1 1 a
        rw [one_mul] at h
        exact (L.rotation 1).injective h.symm
      rw [he, sub_self, norm_zero]
      exact dyadicRotationDisplacement_nonneg L a 0 p
    · exact le_rfl
  | succ m ih =>
    intro p g hg
    change g ∈ dyadicRotationCheckpoints m p.1 ++
      (dyadicRotationCheckpoints m p.2).map (fun z => dyadicRotationEndpoint m p.1 * z) at hg
    rw [List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨k,hk,rfl⟩
    · exact (ih p.1 hg).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
    · let g := dyadicRotationEndpoint m p.1
      change ‖L.rotation (g*k) a - a‖ ≤ ‖L.rotation g a - a‖ +
        max (dyadicRotationDisplacement L a m p.1) (dyadicRotationDisplacement L a m p.2)
      rw [L.rotation_mul]
      calc
        _ = ‖L.rotation g (L.rotation k a - a) + (L.rotation g a - a)‖ := by
          rw [map_sub, sub_add_sub_cancel]
        _ ≤ ‖L.rotation k a - a‖ + ‖L.rotation g a - a‖ := by
          simpa only [(L.rotation g).norm_map] using
            norm_add_le (L.rotation g (L.rotation k a - a)) (L.rotation g a - a)
        _ ≤ _ := by
          rw [add_comm ‖L.rotation k a - a‖]
          exact add_le_add_right ((ih p.2 hk).trans (le_max_right _ _)) _

set_option maxHeartbeats 600000 in
/-- A finite path maximal fourth moment, derived from true increments
without a continuous-time path construction. The bound holds at every
dyadic refinement level with one numerical constant. -/
theorem dyadicRotationDisplacement_fourth_le (L : HalfTimeRotationLaw G H) {a : H} (ha : ‖a‖ = 1)
    (hFourth : ∀ t > 0, (∫ g, ‖L.rotation g a - a‖ ^ 4 ∂L.law t) ≤ 32*t^2) :
    ∀ m {t : ℝ}, 0 < t →
      (∫ p, dyadicRotationDisplacement L a m p ^ 4 ∂dyadicRotationLaw L.law m t) ≤ 16384*t^2 := by
  intro m
  induction m with
  | zero =>
    intro t ht
    exact (hFourth t ht).trans (by nlinarith only [sq_nonneg t])
  | succ m ih =>
    intro t ht
    let μ := dyadicRotationLaw L.law m (t/2)
    have : IsProbabilityMeasure μ := dyadicRotationLaw_probability L m (half_pos ht)
    let F : DyadicRotationSegment G m → ℝ := fun p =>
      ‖L.rotation (dyadicRotationEndpoint m p) a - a‖ ^ 4
    let W : DyadicRotationSegment G m → ℝ := fun p => dyadicRotationDisplacement L a m p ^ 4
    have hFM : Measurable F :=
      (((continuous_id.sub continuous_const).norm.pow 4).measurable.comp
        ((L.measurable_rotate a).comp (dyadicRotationEndpoint_measurable m)))
    have hWM : Measurable W := (dyadicRotationDisplacement_measurable L a m).pow_const 4
    have hMs : (μ.prod μ).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hMt : (μ.prod μ).map Prod.snd = μ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hFI : Integrable (fun p => F p.1) (μ.prod μ) := Integrable.of_bound
      (hFM.comp measurable_fst).aestronglyMeasurable (2^4) (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_move_le (dyadicRotationEndpoint m p.1) ha) _)
    have hWint : Integrable W μ := dyadicRotationDisplacement_fourth_integrable L ha m μ
    have hW₁ : Integrable (fun p => W p.1) (μ.prod μ) := by
      have hh : Integrable W ((μ.prod μ).map Prod.fst) := by rwa [hMs]
      exact hh.comp_measurable measurable_fst
    have hW₂ : Integrable (fun p => W p.2) (μ.prod μ) := by
      have hh : Integrable W ((μ.prod μ).map Prod.snd) := by rwa [hMt]
      exact hh.comp_measurable measurable_snd
    have hStep :
        (∫ p, dyadicRotationDisplacement L a (m+1) p^4 ∂μ.prod μ) ≤
        ∫ p, 512 * F p.1 + (3/2)*(W p.1+W p.2) ∂μ.prod μ := by
      let ν : Measure (DyadicRotationSegment G (m+1)) := μ.prod μ
      have : IsProbabilityMeasure ν := (show IsProbabilityMeasure (μ.prod μ) from inferInstance)
      have hν := dyadicRotationDisplacement_fourth_integrable L ha (m+1) ν
      apply integral_mono hν
        ((hFI.const_mul 512).add ((hW₁.add hW₂).const_mul (3/2)))
      intro p
      let u := dyadicRotationDisplacement L a m p.1
      let v := dyadicRotationDisplacement L a m p.2
      have hU : 0 ≤ u := dyadicRotationDisplacement_nonneg L a m p.1
      have hV : 0 ≤ v := dyadicRotationDisplacement_nonneg L a m p.2
      have hMax : (max u v)^4 ≤ u^4+v^4 := by
        rcases le_total u v with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (pow_nonneg hU _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (pow_nonneg hV _)
      exact (fourth_pow_add_bound _ _ (norm_nonneg _) (le_max_of_le_left hU)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hMax (by norm_num)) _)
    have hC := integral_add (hFI.const_mul 512) ((hW₁.add hW₂).const_mul (3/2))
    have hCW := integral_add hW₁ hW₂
    simp only [Pi.add_apply] at hC hCW
    rw [hC, integral_const_mul, integral_const_mul, hCW, ← integral_map measurable_fst.aemeasurable hFM.aestronglyMeasurable,
      ← integral_map measurable_fst.aemeasurable hWM.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hWM.aestronglyMeasurable, hMs, hMt] at hStep
    have hFbound : (∫ p, F p ∂μ) ≤ 32*(t/2)^2 := by
      let f : G → ℝ := fun g => ‖L.rotation g a - a‖ ^ 4
      have hfm : Measurable f :=
        (((continuous_id.sub continuous_const).norm.pow 4).measurable).comp (L.measurable_rotate a)
      change (∫ p, f (dyadicRotationEndpoint m p) ∂μ) ≤ _
      rw [← integral_map (dyadicRotationEndpoint_measurable m).aemeasurable hfm.aestronglyMeasurable,
        dyadicRotationLaw_endpoint L m (half_pos ht)]
      exact hFourth (t/2) (half_pos ht)
    change (∫ p, dyadicRotationDisplacement L a (m+1) p^4 ∂μ.prod μ) ≤ _
    have hWbound : (∫ p, W p ∂μ) ≤ 16384*(t/2)^2 := ih (half_pos ht)
    nlinarith only [hStep, hFbound, hWbound]

end RotationLaw


/-- The true rotation heat has the same maximal fourth-moment bound
at every nested dyadic partition of a positive-time interval. -/
theorem actual_dyadic_rotation_fourth_le {n : ℕ} (hn : 0 < n) {a : Amb n}
    (ha : ‖a‖ = 1) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let L := roundRotationHeatLaw n hn
    (∫ p, dyadicRotationDisplacement L a m p ^ 4 ∂dyadicRotationLaw L.law m t) ≤
      16384*t^2 :=
  dyadicRotationDisplacement_fourth_le (roundRotationHeatLaw n hn) ha
    (fun _ hu => actual_rotation_fourth_displacement hn hu ha) m ht

end YauGap.Recovery
