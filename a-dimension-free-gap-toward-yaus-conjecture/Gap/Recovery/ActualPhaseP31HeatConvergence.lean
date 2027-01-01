module
public import Gap.Recovery.ActualPhaseP31BorelTensorL2
public import Gap.Recovery.ActualPhaseP31GreenReadout

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem actual_tensor_heat_sq_convergence (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : ℕ→Amb n→End n} {U : Amb n→End n}
    (hV : ∀ j,Measurable (V j)) (hU : Measurable U)
    (hVL : ∀ j,MemLp (fun x=>Geometry.tensorCoordinates (V j x)) 2 (round n))
    (hUL : MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n))
    (hLim : Tendsto (fun j=>∫ x,‖Geometry.tensorCoordinates (V j x)-Geometry.tensorCoordinates (U x)‖^2∂round n) atTop (𝓝 0)) :
    Tendsto (fun j=>∫ x,‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal (V j) x)-
      Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal U x)‖^2∂round n) atTop (𝓝 0) := by
  apply squeeze_zero (g := fun j=>∫ x,‖Geometry.tensorCoordinates (V j x)-Geometry.tensorCoordinates (U x)‖^2∂round n)
  · exact fun _=>integral_nonneg fun _=>sq_nonneg _
  · intro j
    have hD : MemLp (fun x=>Geometry.tensorCoordinates ((V j-U) x)) 2 (round n) :=
      ((hVL j).sub hUL).ae_eq (ae_of_all _ fun x=>by simp only [Pi.sub_apply,map_sub])
    have h := actual_tensor_heat_L2_cost hn hl ((hV j).sub hU) hD
    have he : (∫ x,‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal (V j-U) x)‖^2∂round n)=
        ∫ x,‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal (V j) x)-
          Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal U x)‖^2∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [actual_tensor_heat_sub hn hl (hV j) hU ((hVL j).integrable (by norm_num))
        (hUL.integrable (by norm_num)) hx,map_sub]
    rw [he] at h
    simpa only [Pi.sub_apply,map_sub] using h
  · exact hLim

theorem actual_vector_heat_sq_convergence (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : ℕ→Amb n→Amb n} {U : Amb n→Amb n}
    (hV : ∀ j,Measurable (V j)) (hU : Measurable U)
    (hVL : ∀ j,MemLp (V j) 2 (round n)) (hUL : MemLp U 2 (round n))
    (hLim : Tendsto (fun j=>∫ x,‖V j x-U x‖^2∂round n) atTop (𝓝 0)) :
    Tendsto (fun j=>∫ x,‖vectorRotationHeat hn l.toNNReal (V j) x-
      vectorRotationHeat hn l.toNNReal U x‖^2∂round n) atTop (𝓝 0) := by
  apply squeeze_zero (g := fun j=>∫ x,‖V j x-U x‖^2∂round n)
  · exact fun _=>integral_nonneg fun _=>sq_nonneg _
  · intro j
    have h := actual_vector_heat_L2_cost hn hl ((hV j).sub hU) ((hVL j).sub hUL)
    have he : (∫ x,‖vectorRotationHeat hn l.toNNReal (V j-U) x‖^2∂round n)=
        ∫ x,‖vectorRotationHeat hn l.toNNReal (V j) x-vectorRotationHeat hn l.toNNReal U x‖^2∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [actual_vector_heat_sub hn hl (hV j) hU ((hVL j).integrable (by norm_num))
        (hUL.integrable (by norm_num)) hx]
    rw [he] at h
    exact h
  · exact hLim

theorem actual_round_inner_tendsto_left
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : ℕ→Amb n→E} {U Z : Amb n→E}
    (hV : ∀ j,MemLp (V j) 2 (round n)) (hU : MemLp U 2 (round n))
    (hZ : MemLp Z 2 (round n))
    (hLim : Tendsto (fun j=>∫ x,‖V j x-U x‖^2∂round n) atTop (𝓝 0)) :
    Tendsto (fun j=>∫ x,⟪V j x,Z x⟫_ℝ∂round n) atTop
      (𝓝 (∫ x,⟪U x,Z x⟫_ℝ∂round n)) := by
  have h := (tendsto_toLp_of_norm_sq_difference hV hU hLim).inner (𝕜:=ℝ)
    (tendsto_const_nhds (x:=hZ.toLp Z))
  have he {V : Amb n→E} (hV : MemLp V 2 (round n)) :
      ⟪hV.toLp V,hZ.toLp Z⟫_ℝ=∫ x,⟪V x,Z x⟫_ℝ∂round n := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp,hZ.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [he hU] at h
  exact h.congr fun j=>he (hV j)

end YauGap.Recovery
