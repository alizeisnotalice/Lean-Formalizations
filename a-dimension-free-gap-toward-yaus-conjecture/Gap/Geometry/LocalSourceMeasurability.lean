module

public import Gap.Geometry.LocalJetsMeasurable

/-! # Actual centralized charge and its differentiated sources are Borel -/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {X : Type*} [MeasurableSpace X]
  {g : X → Amb n → ℝ} {P : X → Amb n → End n} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem gradS_parameter_measurable (hm : Measurable (Function.uncurry g))
    (hd : ∀ r, ContDiff ℝ ∞ (g r)) :
    Measurable (fun q : X × Amb n => gradS (g q.1) q.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply RankOne.coordinates_measurable
  intro i
  have he (q : X × Amb n) :
      (gradS (g q.1) q.2) i = fderiv ℝ (g q.1) q.2 (proj q.2 (e i)) := by
    change (e.repr (gradS (g q.1) q.2)) i = _
    rw [e.repr_apply_apply, real_inner_comm]
    change ⟪proj q.2 (gradient (g q.1) q.2), e i⟫_ℝ = _
    rw [proj_inner_swap]
    exact inner_gradient_left
  simp_rw [he]
  exact measurable_parameter_derivative hm measurable_fst measurable_snd
    ((continuous_proj.clm_apply (continuous_const (y := e i))).measurable.comp measurable_snd)
    (fun q => (hd q.1).differentiable (by simp) q.2)

theorem charge_gradient_measurable (pair : SmoothPair ρ A) (hm : Measurable (Function.uncurry g))
    (hd : ∀ r, ContDiff ℝ ∞ (g r)) :
    Measurable (fun q : X × Amb n => chargeGradientSource ρ A (g q.1) q.2) := by
  let ev : End n × Amb n → Amb n := fun p => p.1 p.2
  have hev : Continuous ev := continuous_fst.clm_apply continuous_snd
  exact (pair.1.continuous.measurable.comp measurable_snd).smul (hev.measurable.comp
    ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk (gradS_parameter_measurable hm hd)))

theorem normal_charge_measurable (pair : SmoothPair ρ A) (hm : Measurable (Function.uncurry g)) :
    Measurable (fun q : X × Amb n => normalChargeTensor ρ A (g q.1) q.2) :=
  ((pair.1.continuous.measurable.comp measurable_snd).mul hm).smul
    ((continuous_complement pair.2.1.continuous).measurable.comp measurable_snd)

theorem curvature_source_measurable (hm : Measurable (Function.uncurry P)) :
    Measurable (fun q : X × Amb n => tensorCurvatureSource (P q.1) q.2) := by
  let tr := ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have ht := tr.continuous.measurable.comp hm
  exact (measurable_const (a := (n : ℝ)⁻¹)).smul
    (((measurable_const (a := ((n:ℝ)+1))).smul hm).sub
      (ht.smul (continuous_proj.measurable.comp measurable_snd)))

theorem covDTensor_parameter_measurable (hm : Measurable (Function.uncurry P))
    (hd : ∀ r, ContDiff ℝ ∞ (P r)) (a : Amb n) :
    Measurable (fun q : X × Amb n => covDTensor (P q.1) q.2 a) := by
  let hp := continuous_proj.measurable.comp (measurable_snd : Measurable (Prod.snd : X × Amb n → Amb n))
  have hD := measurable_parameter_derivative hm measurable_fst measurable_snd
    ((continuous_proj.clm_apply (continuous_const (y := a))).measurable.comp measurable_snd)
    (fun q => (hd q.1).differentiable (by simp) q.2)
  exact hp.mul (hD.mul hp)

theorem tensor_curl_source_measurable (hm : Measurable (Function.uncurry P))
    (hd : ∀ r, ContDiff ℝ ∞ (P r)) :
    Measurable (fun q : X × Amb n => roundCurlRankThree (P q.1) q.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply RankOne.coordinates_measurable
  rintro ⟨i,j,k⟩
  have he (q : X × Amb n) :
      roundCurlRankThree (P q.1) q.2 (i,j,k) =
      ⟪e j,covDTensor (P q.1) q.2 (e i) (e k)⟫_ℝ -
      ⟪e i,covDTensor (P q.1) q.2 (e j) (e k)⟫_ℝ := by
    rw [← rankThreePair_e (roundCurlRankThree (P q.1) q.2) i j k]
    obtain ⟨L,hL⟩ := rankThreePair_linear_const (e i) (e j) (e k)
    rw [roundCurlRankThree,← hL,map_sub,hL,hL,rankThreeSwap12_pair,
      covariantRankThree_pair,covariantRankThree_pair]
  simp_rw [he]
  let u (b : Amb n) := ((innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ (Amb n) (e k))).continuous.measurable
  exact ((u (e j)).comp (covDTensor_parameter_measurable hm hd (e i))).sub
    ((u (e i)).comp (covDTensor_parameter_measurable hm hd (e j)))

end YauGap.Geometry
