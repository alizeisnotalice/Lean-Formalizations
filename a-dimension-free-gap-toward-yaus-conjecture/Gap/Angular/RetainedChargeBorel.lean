module

public import Gap.Angular.ActualHighCutoffBorel
public import Gap.Core.Comparison.Density

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison YauGap.Selection

/-- Joint Borel representative of the exact retained cutoff source. -/
theorem actual_retained_charge_borel {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) (hW : Charge W) :
    ∃ H : ℝ → Amb n → ℝ, Measurable (Function.uncurry H) ∧
      ∀ t ∈ Ioc 0 T, Charge (H t) ∧
        ∀ x, ‖x‖ = Real.sqrt n → H t x = (1-sharpHighMovingCutoff s t (B.scale t) x)*W x := by
  obtain ⟨U,_,hUm,_,hU⟩ := actual_high_cutoff_borel hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
  let H t x := U t x*W x
  have hHm : Measurable (Function.uncurry H) := hUm.mul (hW.meas.comp measurable_snd)
  refine ⟨H,hHm,?_⟩
  intro t ht
  have htU : t < ε^2/32 := by linarith only [ht.1,(B.small ht).1]
  have he (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H t x = (1-sharpHighMovingCutoff s t (B.scale t) x)*W x := by
    unfold H
    rw [(hU t ⟨ht.1,htU⟩ x hx).1]
    rfl
  obtain ⟨K,hK⟩ := hW.bdd
  have hb (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      1-sharpHighMovingCutoff s t (B.scale t) x ∈ Icc (0:ℝ) 1 := by
    have hc := sharpHighScalarCutoff_mem_Icc (s/t^18) (B.scale t x)
    exact ⟨sub_nonneg.mpr hc.2,sub_le_self _ hc.1⟩
  refine ⟨⟨hHm.comp ((measurable_const (a := t)).prodMk measurable_id),⟨K,?_⟩,?_⟩,he⟩
  · intro x hx
    rw [he x hx,abs_mul,abs_of_nonneg (hb x hx).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x hx).2).trans (hK x hx)
  · intro x hx
    rw [he x hx]
    exact mul_nonneg (hb x hx).1 (hW.pos x hx)

end YauGap.Geometry
