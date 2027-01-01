module
public import Gap.Core.Smoothing.Averages

/-! # Simultaneous smooth densities of the averaged mass and matrix measure -/

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ContDiff
namespace YauGap.Smoothing
variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

abbrev DataPoint (n : ℕ) := (Amb n × End n) × End n

def scalarFun (k : ℕ) (y : Amb n) (p : DataPoint n) : ℝ :=
  scalarK k p.1.1 y p.2

def tensorFun (k : ℕ) (y : Amb n) (p : DataPoint n) : End n :=
  tensorK k p.1.1 y p.2 p.1.2

theorem smooth_scalarFun (n k : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (scalarFun (n := n) k)) :=
  smooth_scalarK k contDiff_snd.fst.fst contDiff_fst contDiff_snd.snd

theorem smooth_tensorFun (n k : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (tensorFun (n := n) k)) :=
  smooth_tensorK k contDiff_snd.fst.fst contDiff_fst contDiff_snd.snd contDiff_snd.fst.snd

def sample (A : Amb n → End n) (t : Amb n × Orth n) : DataPoint n :=
  ((t.1, A t.1), op t.2)

theorem sample_param (h : IsStress τ A) :
    CompactParam (τ.prod (H n)) (sample A) := by
  have := h.1
  exact (input_param h).prod (op_param n)

def rawMass (τ : Measure (Amb n)) (k : ℕ) (y : Amb n) : ℝ :=
  ∫ t, scalarK k t.1 y (op t.2) ∂τ.prod (H n)

def rawTensor (τ : Measure (Amb n)) (A : Amb n → End n) (k : ℕ) (y : Amb n) : End n :=
  ∫ t, tensorK k t.1 y (op t.2) (A t.1) ∂τ.prod (H n)

theorem smooth_rawMass (h : IsStress τ A) (k : ℕ) : ContDiff ℝ ∞ (rawMass τ k) := by
  have := h.1
  exact (sample_param h).smooth_integral (smooth_scalarFun n k)

theorem smooth_rawTensor (h : IsStress τ A) (k : ℕ) :
    ContDiff ℝ ∞ (rawTensor τ A k) := by
  have := h.1
  exact (sample_param h).smooth_integral (smooth_tensorFun n k)

theorem rawMass_nonneg (τ : Measure (Amb n)) (k : ℕ) (y : Amb n) : 0 ≤ rawMass τ k y :=
  integral_nonneg (fun _ => scalarK_nonneg _ _ _ _)

theorem continuous_slice {X Z F : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace F] {G : Z → X → F} (hg : Continuous (Function.uncurry G)) (z : Z) :
    Continuous (G z) := hg.comp (continuous_const.prodMk continuous_id)

theorem raw_cone (h : IsStress τ A) (k : ℕ) {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
    Cone y (rawMass τ k y) (rawTensor τ A k y) := by
  have := h.1
  have hp : Continuous (scalarFun k y) :=
    continuous_slice (smooth_scalarFun n k).continuous y
  have ht : Continuous (tensorFun k y) :=
    continuous_slice (smooth_tensorFun n k).continuous y
  refine Cone.integral ((sample_param h).integrable hp) ((sample_param h).integrable ht) ?_
  filter_upwards [quasiMeasurePreserving_fst.ae h.2.1,
    quasiMeasurePreserving_fst.ae h.2.2.2.1] with t hx hA
  exact kernel_cone k t.2 hA (hx.trans hy.symm)

end YauGap.Smoothing
