module

public import Gap.Angular.PhysicalCurlGraph
public import Gap.Angular.MixedAngularHeatIdentity

/-! # Actual volume charges and derivatives as continuous functions of a weak first jet -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

abbrev AngularVolumeJet (n : ℕ) :=
  Lp ℝ 2 (round n) × Lp (Amb n) 2 (round n)

def angularScalarFiber (ρ : Amb n → ℝ) (x : Amb n) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (ρ x)

def angularGradientFiber (ρ : Amb n → ℝ) (x : Amb n) : Amb n →L[ℝ] Amb n :=
  ρ x • ContinuousLinearMap.id ℝ (Amb n)

def angularValueFiber (ρ : Amb n → ℝ) (x : Amb n) : ℝ →L[ℝ] Amb n :=
  ContinuousLinearMap.toSpanSingleton ℝ (gradS ρ x)

def angularTensorFiber (ρ : Amb n → ℝ) (A : Amb n → End n) (x : Amb n) : ℝ →L[ℝ] TensorCoordinates n :=
  ContinuousLinearMap.toSpanSingleton ℝ (ρ x • tensorCoordinates (complement A x))

def angularCurrentFiber (ρ : Amb n → ℝ) (A : Amb n → End n) (x : Amb n) : Amb n →L[ℝ] Amb n :=
  ρ x • A x

def angularCurlValueFiber (A : Amb n → End n) (x : Amb n) : ℝ →L[ℝ] RankThree n :=
  ContinuousLinearMap.toSpanSingleton ℝ (roundCurlRankThree (complement A) x)

def angularScalarSource (h : SmoothPair ρ A) (j : AngularVolumeJet n) : Lp ℝ 2 (round n) :=
  roundContinuousFiber (angularScalarFiber ρ)
    ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := ℝ)).continuous.comp h.1.continuous) j.1

def angularGradientSource (h : SmoothPair ρ A) (j : AngularVolumeJet n) : Lp (Amb n) 2 (round n) :=
  roundContinuousFiber (angularGradientFiber ρ) (h.1.continuous.smul continuous_const) j.2+
    roundContinuousFiber (angularValueFiber ρ)
      ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := Amb n)).continuous.comp
        (contDiff_gradS h.1).continuous) j.1

def angularTensorSource (h : SmoothPair ρ A) (j : AngularVolumeJet n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  roundContinuousFiber (angularTensorFiber ρ A)
    ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
      (h.1.continuous.smul ((tensorCoordinatesCLM n).continuous.comp (continuous_complement h.2.1.continuous)))) j.1

def angularCurrentSource (h : SmoothPair ρ A) (j : AngularVolumeJet n) :
    Lp (Amb n) 2 (round n) :=
  roundContinuousFiber (angularCurrentFiber ρ A) (h.1.continuous.smul h.2.1.continuous) j.2

def angularCurlSource (h : SmoothPair ρ A) (j : AngularVolumeJet n) :
    Lp (RankThree n) 2 (round n) :=
  roundContinuousFiber (angularCurlValueFiber A)
    ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := RankThree n)).continuous.comp
      (roundCurlRankThree_contDiff (contDiff_proj.sub h.2.1)).continuous) (angularScalarSource h j)+
    roundContinuousFiber (fun x => wedgeFirstCLM (complement A x))
      (wedgeFirstCLM_continuous.comp (continuous_complement h.2.1.continuous)) (angularGradientSource h j)

theorem angularScalarSource_continuous (h : SmoothPair ρ A) :
    Continuous (angularScalarSource h) := by
  unfold angularScalarSource
  exact (ContinuousLinearMap.continuous _).comp continuous_fst

theorem angularGradientSource_continuous (h : SmoothPair ρ A) :
    Continuous (angularGradientSource h) := by
  unfold angularGradientSource
  exact ((ContinuousLinearMap.continuous _).comp continuous_snd).add
    ((ContinuousLinearMap.continuous _).comp continuous_fst)

theorem angularTensorSource_continuous (h : SmoothPair ρ A) :
    Continuous (angularTensorSource h) := by
  unfold angularTensorSource
  exact (ContinuousLinearMap.continuous _).comp continuous_fst

theorem angularCurrentSource_continuous (h : SmoothPair ρ A) :
    Continuous (angularCurrentSource h) := by
  unfold angularCurrentSource
  exact (ContinuousLinearMap.continuous _).comp continuous_snd

theorem angularCurlSource_continuous (h : SmoothPair ρ A) :
    Continuous (angularCurlSource h) := by
  unfold angularCurlSource
  exact ((ContinuousLinearMap.continuous _).comp (angularScalarSource_continuous h)).add
    ((ContinuousLinearMap.continuous _).comp (angularGradientSource_continuous h))

end YauGap.Geometry
