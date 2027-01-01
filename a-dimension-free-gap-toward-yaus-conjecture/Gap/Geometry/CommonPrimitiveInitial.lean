module

public import Gap.Geometry.CommonScaleInitial
public import Gap.Angular.CommonPrimitiveComparison

/-! # The lower-time boundary for a common cumulative cutoff -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_primitive_initial_linear (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) :
    ∃ L > 0, ∀ t > 0, 2*t ≤ S.U → ∀ x, ‖x‖ = Real.sqrt n → scalePrimitive S.scale t x ≤ L*t := by
  obtain ⟨L,hL,hv⟩ := actual_common_scale_initial_linear S hs
  refine ⟨L,hL,?_⟩
  intro t ht htU x hx
  have hInt := (actual_common_primitive_bounds S hs ht htU hx).1
  have hc : IntegrableOn (fun _ : ℝ => L) (Ioo (0:ℝ) t) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h := setIntegral_mono_on hInt hc measurableSet_Ioo (fun l hl => (div_le_iff₀ hl.1).2 (hv l hl.1 x hx))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,sub_zero,max_eq_left ht.le,mul_comm] at h
  exact h

/-- Both a positive-level cutoff and any product containing it have a zero
lower-time boundary uniformly over the physical sphere. -/
theorem actual_common_primitive_cutoff_initial_zero (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) (hh : ∀ r < a, h r = 0) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, ∀ x, ‖x‖ = Real.sqrt n → h (scalePrimitive S.scale t x/s) = 0 := by
  obtain ⟨L,hL,hV⟩ := actual_common_primitive_initial_linear S hs
  let δ := min (S.U/2) (a*s/(2*L))
  have hδ : 0 < δ := lt_min (half_pos S.U_pos) (div_pos (mul_pos ha hs) (mul_pos (by norm_num) hL))
  refine ⟨δ,hδ,?_⟩
  intro t ht x hx
  have hTU : 2*t ≤ S.U := by
    have h := ht.2.trans (min_le_left (S.U/2) (a*s/(2*L)))
    linarith only [h]
  have htd := ht.2.trans (min_le_right (S.U/2) (a*s/(2*L)))
  have hLt := mul_le_mul_of_nonneg_left htd hL.le
  have he : L*(a*s/(2*L)) = a*s/2 := by field_simp
  rw [he] at hLt
  exact hh _ ((div_lt_iff₀ hs).2 (((hV t ht.1 hTU x hx).trans hLt).trans_lt (half_lt_self (mul_pos ha hs))))

end YauGap.Geometry
