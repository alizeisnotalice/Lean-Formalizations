module

public import Gap.Core.Smoothing.Cone
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Averaging over essentially compact, merely measurable data -/

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff
namespace YauGap.Smoothing

variable {α β X Y F Z : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}

def CompactParam [TopologicalSpace X] (μ : Measure α) (p : α → X) : Prop :=
  AEStronglyMeasurable p μ ∧ ∃ K : Set X, IsCompact K ∧ ∀ᵐ a ∂μ, p a ∈ K

section Top
variable [TopologicalSpace X] [TopologicalSpace Y] {p : α → X} {q : β → Y}

theorem CompactParam.prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : CompactParam μ p) (hq : CompactParam ν q) :
    CompactParam (μ.prod ν) (fun z => (p z.1, q z.2)) := by
  obtain ⟨hm,C,hC,hp⟩ := hp
  obtain ⟨hn,D,hD,hq⟩ := hq
  exact ⟨hm.comp_fst.prodMk hn.comp_snd, C ×ˢ D, hC.prod hD,
    (quasiMeasurePreserving_fst.ae hp).and (quasiMeasurePreserving_snd.ae hq)⟩

theorem CompactParam.integrable [IsFiniteMeasure μ] [NormedAddCommGroup F]
    (hp : CompactParam μ p) {f : X → F} (hf : Continuous f) :
    Integrable (fun a => f (p a)) μ := by
  obtain ⟨hm,K,hK,hp⟩ := hp
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' (hf.comp_aestronglyMeasurable hm)
    (hp.mono fun a ha => hC _ ha)

end Top

section Average
variable [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : α → X}

theorem CompactParam.continuous_integral [TopologicalSpace Z] [FirstCountableTopology Z]
    [LocallyCompactSpace Z] (hp : CompactParam μ p) {f : Z → X → F}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z => ∫ a, f z (p a) ∂μ) := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨hm,K,hK,hp⟩ := hp
  have hk : ∀ᵐ x ∂μ.map p, x ∈ K := (ae_map_iff hm.aemeasurable hK.measurableSet).2 hp
  have hs := continuous_parametric_integral_of_continuous (μ := μ.map p) hf hK
  rw [restrict_eq_self_of_ae_mem hk] at hs
  apply hs.congr
  intro z
  have h : Continuous (f z) := hf.comp (continuous_const.prodMk continuous_id)
  exact integral_map hm.aemeasurable h.aestronglyMeasurable

theorem CompactParam.smooth_integral [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hp : CompactParam μ p) {f : Z → X → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z => ∫ a, f z (p a) ∂μ) := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨hm,K,hK,hp⟩ := hp
  have hk : ∀ᵐ x ∂μ.map p, x ∈ K := (ae_map_iff hm.aemeasurable hK.measurableSet).2 hp
  have he : ContDiffOn ℝ ∞ (fun z => ∫ x in K, f z x ∂μ.map p) univ :=
    hf.contDiffOn.parametric_integral isOpen_univ hK Subset.rfl (measure_ne_top _ _)
  rw [restrict_eq_self_of_ae_mem hk] at he
  apply contDiffOn_univ.mp
  apply he.congr
  intro z _
  have h : Continuous (f z) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  exact (integral_map hm.aemeasurable h.aestronglyMeasurable).symm

end Average

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem input_param (h : IsStress τ A) : CompactParam τ (fun x => (x, A x)) := by
  refine ⟨aestronglyMeasurable_id.prodMk h.2.2.1,
    sphere (0 : Amb n) (Real.sqrt n) ×ˢ closedBall (0 : End n) 1,
    (isCompact_sphere _ _).prod (isCompact_closedBall _ _), ?_⟩
  filter_upwards [h.2.1,h.2.2.2.1] with x hx hA
  exact ⟨by simpa [mem_sphere] using hx, by simpa [mem_closedBall] using admissible_norm_le hA⟩

theorem round_param (n : ℕ) : CompactParam (round n) (fun x => x) :=
  ⟨aestronglyMeasurable_id, sphere (0 : Amb n) (Real.sqrt n), isCompact_sphere _ _,
    (round_support n).mono fun x hx => by simpa only [mem_sphere, dist_zero_right] using hx⟩

theorem op_param (n : ℕ) : CompactParam (H n) (op (n := n)) :=
  ⟨(continuous_op n).aestronglyMeasurable, range op, isCompact_range (continuous_op n),
    ae_of_all _ (fun U => mem_range_self U)⟩

end YauGap.Smoothing
