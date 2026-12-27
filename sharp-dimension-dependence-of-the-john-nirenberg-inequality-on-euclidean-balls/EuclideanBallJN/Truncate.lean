module

public import EuclideanBallJN.Denominators

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN


open Filter Topology
variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem mean_mono {g : Point d → ℝ}
    (hf : Integrable f (volume.restrict B.region))
    (hg : Integrable g (volume.restrict B.region)) (h : ∀ x, f x ≤ g x) :
    mean B f ≤ mean B g := by
  rw [mean_eq, mean_eq]
  exact div_le_div_of_nonneg_right (integral_mono hf hg h) B.mass_pos.le

theorem mean_add_const (hf : Integrable f (volume.restrict B.region)) (a : ℝ) :
    mean B (fun x => f x + a) = mean B f + a := by
  unfold mean
  simpa only [Pi.add_apply, setAverage_const B.vpos.ne' B.vfinite.ne] using
    average_add hf (integrable_const a)

theorem mean_abs_sub (hf : Integrable f (volume.restrict B.region)) (a : ℝ) :
    |mean B f - a| ≤ mean B (fun x => |f x - a|) := by
  have eq : mean B (fun x => f x - a) = mean B f - a := by
    simpa only [sub_eq_add_neg] using mean_add_const hf (-a)
  rw [← eq, mean_eq, abs_div, abs_of_pos B.mass_pos, mean_eq]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs B.mass_pos.le

theorem osc_one_compare (hf : Integrable f (volume.restrict B.region)) (a : ℝ) :
    osc .one B f ≤ 2 * mean B (fun x => |f x - a|) := by
  have h1 : Integrable (fun x => |f x - mean B f|) (volume.restrict B.region) :=
    (hf.sub (integrable_const _)).abs
  have h2 : Integrable (fun x => |f x - a|) (volume.restrict B.region) :=
    (hf.sub (integrable_const _)).abs
  have h3 : Integrable (fun x => |f x - a| + |a - mean B f|) (volume.restrict B.region) :=
    h2.add (integrable_const _)
  refine (mean_mono h1 h3 (fun x => abs_sub_le (f x) a (mean B f))).trans ?_
  rw [mean_add_const h2, abs_sub_comm a]
  linarith [mean_abs_sub hf a]

def clip (n : ℕ) (x : ℝ) : ℝ := max (-(n:ℝ)) (min (n:ℝ) x)

theorem clip_lip (n : ℕ) : LipschitzWith 1 (clip n) :=
  (LipschitzWith.id.const_min _).const_max _

theorem clip_dist (n : ℕ) (x y : ℝ) : |clip n x - clip n y| ≤ |x-y| := by
  simpa [Real.dist_eq] using (clip_lip n).dist_le_mul x y

theorem clip_dom (n : ℕ) (x : ℝ) : |clip n x| ≤ |x| := by
  have hh : clip n 0 = 0 := by simp [clip]
  simpa only [hh, sub_zero] using clip_dist n x 0

theorem clip_bound (n : ℕ) (x : ℝ) : |clip n x| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

theorem clip_tendsto (x : ℝ) : Tendsto (fun n : ℕ => clip n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
    with n hn
  obtain ⟨h1, h2⟩ := abs_le.mp hn
  simp [clip, min_eq_right h2, max_eq_right h1]

theorem clip_mem {μ : Measure (Point d)} (hf : MemLp f p.power μ) (n : ℕ) :
    MemLp (fun x => clip n (f x)) p.power μ :=
  hf.mono ((clip_lip n).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using clip_dom n (f x))

theorem space.clip_mem' (hf : space s p Q f) (n : ℕ) : space s p Q (fun x => clip n (f x)) := by
  cases s with
  | parent => exact clip_mem hf n
  | whole => exact fun B => clip_mem (hf B) n

theorem clip_integrable (hf : Integrable f (volume.restrict B.region)) (n : ℕ) :
    Integrable (fun x => clip n (f x)) (volume.restrict B.region) :=
  hf.mono ((clip_lip n).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using clip_dom n (f x))

theorem osc_clip (hf : Integrable f (volume.restrict B.region)) (n : ℕ) :
    osc .one B (fun x => clip n (f x)) ≤ 2 * osc .one B f := by
  have hi := clip_integrable hf n
  refine (osc_one_compare hi (clip n (mean B f))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact mean_mono (g := fun x => |f x - mean B f|)
    (hi.sub (integrable_const _)).abs (hf.sub (integrable_const _)).abs
      (fun x => clip_dist n (f x) (mean B f))

theorem mean_clip_limit (hf : Integrable f (volume.restrict B.region)) :
    Tendsto (fun n => mean B (fun x => clip n (f x))) atTop (𝓝 (mean B f)) := by
  simp only [mean_eq]
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence
    (fun x => |f x|) (fun n => (clip_integrable hf n).1) hf.abs ?_ ?_) _
  · exact fun n => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using clip_dom n (f x)
  · exact Eventually.of_forall fun x => clip_tendsto (f x)

/-- Pointwise eventual inclusion of strict tail events is enough.
No measurable representative has to be selected on the complement of the parent. -/
theorem prob_eventual_le {E : Set (Point d)} {F : ℕ → Set (Point d)} {b : ℝ}
    (he : ∀ x ∈ E, ∀ᶠ n in atTop, x ∈ F n) (h : ∀ n, Q.prob (F n) ≤ b) :
    Q.prob E ≤ b := by
  let L (n : ℕ) := Q.region ∩ {x | ∀ k ≥ n, x ∈ F k}
  have hm : Monotone L := fun _ _ hnm _ hx =>
    ⟨hx.1, fun k hk => hx.2 k (hnm.trans hk)⟩
  have hsub : Q.region ∩ E ⊆ ⋃ n, L n := by
    intro x hx
    obtain ⟨n, hn⟩ := eventually_atTop.1 (he x hx.2)
    exact mem_iUnion.mpr ⟨n, hx.1, hn⟩
  have hfin : volume (⋃ n, L n) ≠ ∞ :=
    ((measure_mono (iUnion_subset fun n => show L n ⊆ Q.region from inter_subset_left)).trans_lt
      Q.vfinite).ne
  refine (div_le_div_of_nonneg_right (measureReal_mono hsub hfin) Q.mass_pos.le).trans ?_
  have ht : Tendsto (fun n => volume.real (L n)) atTop (𝓝 (volume.real (⋃ n, L n))) :=
    (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_iUnion_atTop hm)
  refine le_of_tendsto (ht.div_const Q.mass) (Eventually.of_forall fun n => ?_)
  have hL : L n ⊆ Q.region ∩ F n := fun _ hx => ⟨hx.1, hx.2 n le_rfl⟩
  exact (div_le_div_of_nonneg_right (measureReal_mono hL
    ((measure_mono inter_subset_left).trans_lt Q.vfinite).ne) Q.mass_pos.le).trans (h n)

theorem limit_tail {a : ℕ → Point d → ℝ} {b : ℝ}
    (hf : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => mean Q (a n)) atTop (𝓝 (mean Q f)))
    (t : ℝ) (h : ∀ n, tail Q (a n) t ≤ b) : tail Q f t ≤ b := by
  refine prob_eventual_le (F := fun n => {x | t < |a n x - mean Q (a n)|}) ?_ h
  intro x hx
  exact ((hf x).sub hm).abs.eventually (lt_mem_nhds (show t < |f x - mean Q f| from hx))

def BoundedTest (s : Domain) (d : ℕ) (D : ℝ) : Prop :=
  ∀ (Q : Ball d) (f : Point d → ℝ), space s .one Q f → seminorm s .one Q f ≤ 1 →
    (∃ A : ℝ, ∀ x, |f x| ≤ A) → ∀ t : ℝ, 0 < t → tail Q f t ≤ 2 * exp (-t / D)

theorem BoundedTest.extend {D : ℝ} (h : BoundedTest s d D) :
    Admissible s .one d (2*D) := by
  intro Q f hf hn t ht
  refine limit_tail (a := fun n x => clip n (f x)) (fun x => clip_tendsto (f x))
    (mean_clip_limit hf.integrable) t ?_
  intro n
  let g (x : Point d) := clip n (f x)
  have hg : space s .one Q g := hf.clip_mem' n
  have hs : seminorm s .one Q (fun x => (1/2 : ℝ) * g x) ≤ 1 := by
    apply seminorm_unit_iff.mpr
    intro B hB
    have hi : Integrable f (volume.restrict B.region) :=
      memLp_one_iff_integrable.mp (hf.at_ball hB)
    have hh : osc .one B g ≤ 2 * osc .one B f := osc_clip hi n
    have hh' := seminorm_unit_iff.mp hn B hB
    simp only [osc, mean_smul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change 1/2 * osc .one B g ≤ 1
    linarith
  have hb : ∃ A : ℝ, ∀ x, |(1/2 : ℝ) * g x| ≤ A := by
    refine ⟨n, fun x => ?_⟩
    rw [abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
    have h₁ : |g x| ≤ n := clip_bound _ _
    linarith [abs_nonneg (g x)]
  have he := h Q _ (hg.const_mul (1/2)) hs hb (t/2) (by positivity)
  rw [show -(t/2) / D = -t/(2*D) by ring] at he
  refine le_trans (Q.prob_mono ?_) he
  intro x hx
  change t < |g x - mean Q g| at hx
  change t/2 < |1/2 * g x - mean Q (fun y => 1/2 * g y)|
  rw [mean_smul, ← mul_sub, abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
  linarith

end EuclideanBallJN
