module

public import Gap.Geometry.WeakRotationPairHeat
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Joint Borel heat pairing and variable-endpoint time integrals on physical representatives -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery ProbabilityTheory
open scoped InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def physicalRotationHeatPair (K : TensorRotationGroup n → E →L[ℝ] E)
    (hn : 0 < n) (l : ℝ) (u v : Amb n → E) : ℝ :=
  ∫ g,∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n ∂tensorHeatLaw n hn (Real.toNNReal l)

def physicalRotationTimePair (K : TensorRotationGroup n → E →L[ℝ] E)
    (hn : 0 < n) (a b : ℝ) (u v : Amb n → E) : ℝ :=
  ∫ g,∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n ∂rotationTimeMixture hn a b

theorem physicalRotationHeatPair_borel (K : TensorRotationGroup n → E →L[ℝ] E)
    (hK : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2))
    (hn : 0 < n) {Y : Type*} [MeasurableSpace Y] {u v : Y → Amb n → E}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun q : Y × ℝ => physicalRotationHeatPair K hn q.2 (u q.1) (v q.1)) := by
  let F (y : Y × TensorRotationGroup n) (x : Amb n) :=
    ⟪u y.1 x,K y.2 (v y.1 ((y.2 : End n) x))⟫_ℝ
  have hU : Measurable (fun q : (Y × TensorRotationGroup n) × Amb n => u q.1.1 q.2) :=
    hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (fun q : (Y × TensorRotationGroup n) × Amb n => (q.1.2 : End n) q.2) := by
    have hP : Continuous (fun q : TensorRotationGroup n × Amb n => (q.1 : End n) q.2) :=
      (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
    exact hP.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable (fun q : (Y × TensorRotationGroup n) × Amb n => v q.1.1 ((q.1.2 : End n) q.2)) :=
    hv.comp ((measurable_fst.comp measurable_fst).prodMk hG)
  have hK' := hK.comp ((measurable_snd.comp measurable_fst).prodMk hV)
  have hF : Measurable (Function.uncurry F) :=
    ((continuous_fst.inner continuous_snd).measurable : Measurable (fun q : E × E => ⟪q.1,q.2⟫_ℝ)).comp
      (hU.prodMk hK')
  have hI : Measurable (fun y : Y × TensorRotationGroup n => ∫ x,F y x ∂round n) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  let κ : Kernel (Y × ℝ) (TensorRotationGroup n) :=
    (rotationTimeKernel n hn).comap (Prod.snd : Y × ℝ → ℝ) measurable_snd
  have hInt : Measurable (fun z : (Y × ℝ) × TensorRotationGroup n => ∫ x,F (z.1.1,z.2) x ∂round n) :=
    hI.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hInt.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem physicalRotationTimePair_borel (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (hn : 0 < n) {Y : Type*} [MeasurableSpace Y] {u v : Y → Amb n → E}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b) (hab : ∀ y,a y ≤ b y)
    (hu₂ : ∀ y,MemLp (u y) 2 (round n)) (hv₂ : ∀ y,MemLp (v y) 2 (round n)) :
    Measurable (fun y => physicalRotationTimePair K hn (a y) (b y) (u y) (v y)) := by
  let S := {q : Y × ℝ | q.2 ∈ Ioc (a q.1) (b q.1)}
  have hS : MeasurableSet S := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hF := physicalRotationHeatPair_borel K hMeas hn hu hv
  have hI : Measurable (fun y => ∫ r,S.indicator (fun q => physicalRotationHeatPair K hn q.2 (u q.1) (v q.1)) (y,r)) :=
    (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have heq : (fun y => ∫ r,S.indicator (fun q => physicalRotationHeatPair K hn q.2 (u q.1) (v q.1)) (y,r)) =
      fun y => physicalRotationTimePair K hn (a y) (b y) (u y) (v y) := by
    funext y
    let U := (hu₂ y).toLp (u y)
    let V := (hv₂ y).toLp (v y)
    have hU := (hu₂ y).coeFn_toLp
    have hV := (hv₂ y).coeFn_toLp
    have hPair := weakRotationVolumePair_interval hn (hab y) K hMeas hK U V
    rw [weakRotationVolumePair_eq K hMeas hK _ hU hV] at hPair
    have hPairHeat (r : ℝ) : weakRotationVolumePair K hMeas hK
        (tensorHeatLaw n hn (Real.toNNReal r)) U V = physicalRotationHeatPair K hn r (u y) (v y) :=
      weakRotationVolumePair_eq K hMeas hK _ hU hV
    simp_rw [hPairHeat] at hPair
    rw [intervalIntegral.integral_of_le (hab y),← integral_indicator measurableSet_Ioc] at hPair
    have he (r : ℝ) : S.indicator (fun q => physicalRotationHeatPair K hn q.2 (u q.1) (v q.1)) (y,r) =
        (Ioc (a y) (b y)).indicator (fun r => physicalRotationHeatPair K hn r (u y) (v y)) r := by
      by_cases hR : r ∈ Ioc (a y) (b y)
      · rw [indicator_of_mem (show (y,r) ∈ S from hR),indicator_of_mem hR]
      · rw [indicator_of_notMem (show (y,r) ∉ S from hR),indicator_of_notMem hR]
    rw [integral_congr_ae (ae_of_all _ he)]
    exact hPair.symm
  exact heq ▸ hI

end YauGap.Geometry
