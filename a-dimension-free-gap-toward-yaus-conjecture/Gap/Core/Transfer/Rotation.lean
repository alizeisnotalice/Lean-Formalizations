module
public import Gap.Core.Transfer.Mixing

/-! # Preservation of the current bound by the spherical rotation heat -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem rotation_ae (hn : 0 < n) (t : NNReal) {P : Amb n → Prop}
    (h : ∀ᵐ y ∂round n, P y) : ∀ᵐ x ∂round n, ∀ᵐ g : TensorRotationGroup n ∂tensorHeatLaw n hn t, P ((g : End n) x) :=
  Measure.ae_ae_of_ae_prod ((rotation_marginal hn t).quasiMeasurePreserving.ae h)

theorem vector_pair (hn : 0 < n) (t : NNReal) {Y : Amb n → Amb n}
    (hY : Continuous Y) (x v : Amb n) :
    ⟪vectorRotationHeat hn t Y x,v⟫_ℝ =
      ∫ g : TensorRotationGroup n, ⟪Y ((g : End n) x),(g : End n) v⟫_ℝ ∂tensorHeatLaw n hn t := by
  have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hS : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  have hC : Continuous (fun g => rotateVector g Y x) :=
    hS.clm_apply (hY.comp (hG.clm_apply continuous_const))
  have hi := hC.integrable_of_hasCompactSupport (μ := tensorHeatLaw n hn t)
    (HasCompactSupport.of_compactSpace _)
  rw [real_inner_comm]
  change innerSL ℝ v (∫ g, rotateVector g Y x ∂tensorHeatLaw n hn t) = _
  rw [← (innerSL ℝ v).integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    let G := Unitary.linearIsometryEquiv g
    change ⟪v,G.symm (Y (G x))⟫_ℝ = ⟪Y (G x),G v⟫_ℝ
    rw [← G.inner_map_map, G.apply_symm_apply, real_inner_comm]

theorem Fisher.rotate (hn : 0 < n) (t : NNReal) {J : Amb n → ℝ}
    (hU : ContDiff ℝ ∞ U) (hJ : Fisher U J) (hi : Integrable J (round n)) :
    Fisher (tensorRotationHeat hn t U) (scalarRotationHeat hn t J) := by
  have h1 := rotation_ae hn t hJ.positive
  have h2 := rotation_ae hn t hJ.nonneg
  have h3 := rotation_ae hn t hJ.bound
  have hi' := ((rotation_marginal hn t).integrable_comp_of_integrable hi).prod_right_ae
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h1] with x hx
    intro v
    rw [real_inner_comm,tensorRotationHeat_pair hn t hU.continuous]
    apply integral_nonneg_of_ae
    filter_upwards [hx] with g hg
    rw [real_inner_comm]
    exact hg _
  · exact h2.mono fun _ hx => integral_nonneg_of_ae hx
  · filter_upwards [h1,h2,h3,hi'] with x hx hy hz hi
    intro v
    have hd := (contDiff_divTensor hU).continuous
    rw [divTensor_rotationHeat hn t hU,vector_pair hn t hd,real_inner_comm v,
      tensorRotationHeat_pair hn t hU.continuous,scalarRotationHeat]
    have hg : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
    have gx := hg.clm_apply (continuous_const (y := x))
    have gv := hg.clm_apply (continuous_const (y := v))
    refine average_cs ?_ hi ?_ ?_
    · exact (gv.inner ((hU.continuous.comp gx).clm_apply gv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((hd.comp gx).inner gv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · filter_upwards [hx,hy,hz] with g ha hb hc
      rw [real_inner_comm (U _ _)]
      exact ⟨ha _,hb,hc _⟩

end YauGap.Transfer
