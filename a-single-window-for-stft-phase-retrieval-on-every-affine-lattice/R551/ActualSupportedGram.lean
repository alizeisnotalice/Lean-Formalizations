module
public import R551.ActualSTFT
public import R551.GramTheorem
public import R551.FactorMatrix
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ENNReal

abbrev SupportHilbert {d : ℕ} (K : Set (Space d)) :=
  Lp ℂ 2 (volume.restrict K)

theorem memLp_translated {d : ℕ} {w : Space d → ℂ}
    (hw : MemLp w 2 volume) (x : Space d) : MemLp (fun t => w (t-x)) 2 volume := by
  simpa [Function.comp_def,sub_eq_add_neg] using
    hw.comp_measurePreserving (measurePreserving_add_right volume (-x))

def actualSampleFunction {d : ℕ} (w : Space d → ℂ) (z : Space d × Space d) :=
  fun t => star (w (t-z.1)*angularModulation z.2 t)

theorem sample_memLp {d : ℕ} {w : Space d → ℂ} (hw : MemLp w 2 volume)
    (z : Space d × Space d) : MemLp (actualSampleFunction w z) 2 volume := by
  have ht := memLp_translated hw z.1
  apply ht.norm.mono
  · exact Complex.continuous_conj.comp_aestronglyMeasurable
      (ht.aestronglyMeasurable.mul (angularModulation_continuous _).aestronglyMeasurable)
  · filter_upwards with t
    simp [actualSampleFunction,norm_mul,angularModulation_norm]

def supportedSample {d : ℕ} (K : Set (Space d)) (w : Space d → ℂ) (hw : MemLp w 2 volume)
    (z : Space d × Space d) : SupportHilbert K :=
  ((sample_memLp hw z).restrict K).toLp _

def supportedSTFT {d : ℕ} (K : Set (Space d)) (w : Space d → ℂ) (f : SupportHilbert K)
    (z : Space d × Space d) :=
  ∫ t, f t * w (t-z.1)*angularModulation z.2 t ∂(volume.restrict K)

theorem supported_stft_inner {d : ℕ} (K : Set (Space d)) (w : Space d → ℂ)
    (hw : MemLp w 2 volume) (f : SupportHilbert K) (z : Space d × Space d) :
    ⟪supportedSample K w hw z,f⟫_ℂ = supportedSTFT K w f z := by
  rw [MeasureTheory.L2.inner_def]
  unfold supportedSTFT
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp ((sample_memLp hw z).restrict K)] with t ht
  change supportedSample K w hw z t = actualSampleFunction w z t at ht
  rw [ht]
  simp [actualSampleFunction,RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm]

def supportedRetrieval {d : ℕ} (K : Set (Space d)) (w : Space d→ℂ)
    (z : ℕ → Space d × Space d) : Prop :=
  ∀ f g : SupportHilbert K, (∀ j, ‖supportedSTFT K w f (z j)‖=‖supportedSTFT K w g (z j)‖) →
    ∃ c : ℂ, ‖c‖=1 ∧ f=c • g

theorem supportedRetrieval_iff {d : ℕ} (K : Set (Space d)) (w : Space d→ℂ)
    (hw : MemLp w 2 volume) (z : ℕ → Space d × Space d) :
    supportedRetrieval K w z ↔ RetrievesPhase (fun j => supportedSample K w hw (z j)) := by
  simp only [supportedRetrieval,RetrievesPhase,supported_stft_inner]

/-- The exact finite Gram matrix hierarchy for the actual restricted-volume
Lebesgue signal space, with genuinely shifted and modulated sample vectors. -/
theorem literal_supported_gram {d : ℕ} (K : Set (Space d)) (w : Space d→ℂ)
    (hw : MemLp w 2 volume) (e : HilbertBasis ℕ ℂ (SupportHilbert K))
    (z : ℕ → Space d × Space d) :
    (supportedRetrieval K w z ↔ ∀ m : ℕ, 0<m → ∃ N≥m,
      gramValue e (fun j => supportedSample K w hw (z j)) m N (1/(N:ℝ)) < 1/(m:ℝ)) ∧
    (supportedRetrieval K w z → ∀ m : ℕ,
      Tendsto (fun N : ℕ => gramValue e (fun j => supportedSample K w hw (z j)) m N
        (1/(N:ℝ))) atTop (𝓝 0)) := by
  rw [supportedRetrieval_iff K w hw z]
  exact ⟨gram_hierarchy e _,fun hh m => gramValue_tendsto_zero hh e m⟩

theorem supportedRetrieval_null {d : ℕ} {K : Set (Space d)} (hK : volume K=0)
    (w : Space d→ℂ) (z : ℕ→Space d×Space d) : supportedRetrieval K w z := by
  have hm : volume.restrict K=0 := by
    rw [Measure.restrict_eq_zero]
    exact hK
  intro f g _
  refine ⟨1,norm_one,?_⟩
  rw [one_smul]
  apply Lp.ext
  simp [hm,Filter.EventuallyEq,Filter.eventually_bot]

end R551
