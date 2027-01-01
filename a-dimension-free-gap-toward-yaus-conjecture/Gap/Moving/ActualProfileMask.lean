module

public import Gap.Moving.ActualCentralProfileBand
public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Core.Comparison.Replacement

@[expose] public noncomputable section

open MeasureTheory Set Filter Function

namespace YauGap.Moving

open YauGap.Comparison

set_option maxHeartbeats 2200000 in
/-- The actual primitive cutoff is a jointly Borel mask on the true
enlarged central band, and is exactly one throughout the original band. -/
theorem actual_profile_moving_mask {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ F : ℝ → Amb n → ℝ, MovingMask B 1 F ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
        F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s) ∧
        (x ∈ centralBand c C s B.scale t → F t x = 1) := by
  let h := actualCentralProfile c C
  obtain ⟨V,hV,hV₀⟩ := actual_primitive_value_gradient_measurable hn B.p pair B.hs B.hε B.hb
    B.hM B.u B.q B.hq B.hq₀ B.hu T B.hTU
  let F (t : ℝ) (x : Amb n) := h ((V (t,x)).1/s)
  have hP : Measurable h := (movingCentralProfile_smooth _ _ _ _).continuous.measurable
  have hF : Measurable (uncurry F) := hP.comp (hV.fst.div_const _)
  have he (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      F t x = h (scalePrimitive B.scale t x/s) := by
    unfold F Band.scale
    rw [hV₀ t ht x hx]
  have hSmall (t : ℝ) (ht : t ∈ Ioc 0 T) : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    have hC := hc.trans_le hcc
    calc
      _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*t^48) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
      _ = (768*C)*Real.exp 1920000*(2^52:ℝ)*t^48 := by ring
      _ ≤ 1 := (B.small ht).2
  have hBand (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (x ∈ centralBand c C s B.scale t → F t x = 1) ∧
        (0 < F t x → x ∈ B.central t) := by
    rw [he t ht x hx]
    exact actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq
      B.hq₀ B.hu ht.1 (B.small ht).1 hc hcc (hSmall t ht) hx
  have hmAt (t : ℝ) (ht : t ∈ Ioc 0 T) : MaskAt (B.central t) 1 (F t) := by
    have hProd : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hFM₀ : Measurable ((uncurry F) ∘ (fun x : Amb n => (t,x))) := hF.comp hProd
    have hFM : Measurable (F t) := hFM₀
    have hBd (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : F t x ∈ Icc (0:ℝ) 1 := by
      rw [he t ht x hx]
      exact movingCentralProfile_bounds (c/192) (c/96) (4*C) (8*C) _
    refine ⟨zero_le_one,hFM,fun x hx => (hBd x hx).1,fun x hx => (hBd x hx).2,?_⟩
    intro x hx hxc
    have hF₀ : 0 ≤ F t x := (hBd x hx).1
    have hF₁ : ¬ 0 < F t x := fun hp => hxc ((hBand t ht x hx).2 hp)
    exact le_antisymm (le_of_not_gt hF₁) hF₀
  have hm : MovingMask B 1 F := ⟨hF,hmAt⟩
  refine ⟨F,hm,?_⟩
  intro t ht x hx
  exact ⟨he t ht x hx,(hBand t ht x hx).1⟩

end YauGap.Moving
