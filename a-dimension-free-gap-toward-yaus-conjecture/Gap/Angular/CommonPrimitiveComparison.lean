module

public import Gap.Angular.ActualCommonPrimitiveHOne
public import Gap.Endpoint.ActualCommonOverlap

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The actual common scalar primitive always dominates its terminal scale
with the exact numerical lower factor. At active terminal points its
upper bound has the exact dimension-free factor four. -/
theorem actual_common_primitive_bounds (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    IntegrableOn (fun l ↦ Q.scale l x/l) (Ioo 0 t) ∧
    Q.scale t x/96 ≤ scalePrimitive Q.scale t x ∧
      (Q.scale t x ≤ scaleCeiling s t/(2^52 : ℝ) → scalePrimitive Q.scale t x ≤ 4*Q.scale t x) := by
  let v l := Q.scale l x
  let F l := v l/l
  have htU' : t < Q.U := by linarith only [ht,htU]
  have hP (l : ℝ) (hl : l ∈ Ioc 0 t) := Q.temporal hs hx hl.1
    ((mul_le_mul_of_nonneg_left hl.2 (by norm_num : (0:ℝ) ≤ 2)).trans htU)
  have hD (l : ℝ) (hl : l ∈ Ioc 0 t) : DifferentiableAt ℝ (fun r ↦ Real.log (v r)) l :=
    ((Q.scale_hasDerivAt hs hx hl.1 (hl.2.trans_lt htU')).log (hP l hl).1.ne').differentiableAt
  obtain ⟨hm,hPos,_,B,hB,hBv⟩ := Q.density_measurable_bounded hs hx
  let K := (96/95 : ℝ)*max (2*B) (s/Q.U^49)
  have hK (l : ℝ) (hl : 0 < l) : v l ≤ K*l :=
    movingScale_linear_bound_of_bounded_density hs Q.U_pos hB hl hm hPos hBv
  have hFI : IntegrableOn F (Ioo 0 t) := by
    have hC : ContinuousOn F (Ioo 0 t) := by
      intro l hl
      exact ((Q.scale_hasDerivAt hs hx hl.1 (hl.2.trans htU')).continuousAt.div continuousAt_id hl.1.ne').continuousWithinAt
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := K)).mono'
      (hC.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with l hl
    change ‖v l/l‖ ≤ K
    rw [Real.norm_of_nonneg (div_nonneg (hP l ⟨hl.1,hl.2.le⟩).1.le hl.1.le)]
    exact (div_le_iff₀ hl.1).2 (hK l hl.1)
  refine ⟨hFI,?_,?_⟩
  · let P l := (v t/t^96)*l^95
    have hPi : IntegrableOn P (Ioo 0 t) :=
      (continuous_const.mul (continuous_id.pow _)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hPi' : (∫ l in Ioo 0 t,P l) = v t/96 := by
      rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le ht.le]
      dsimp only [P]
      rw [intervalIntegral.integral_const_mul,integral_pow]
      norm_num
      field_simp [ht.ne']
    have hh := setIntegral_mono_on hPi hFI measurableSet_Ioo (fun l hl ↦ ?_)
    · rw [hPi'] at hh
      exact hh
    · have hLo := scale_power_lower (v := v) (a := 96) hl.1 hl.2.le fun r hr ↦ by
        have hmem : r ∈ Ioc 0 t := ⟨hl.1.trans_le hr.1,hr.2⟩
        exact ⟨(hP r hmem).1,hD r hmem,(hP r hmem).2.1.2⟩
      calc
        P l = v t*(l/t)^(96:ℝ)/l := by
          rw [show (96:ℝ) = (96:ℕ) by rfl,Real.rpow_natCast,div_pow]
          dsimp [P]
          field_simp [hl.1.ne',ht.ne']
        _ ≤ F l := div_le_div_of_nonneg_right hLo hl.1.le
  · intro hSmall
    have he := Q.scale_small_earlier hs hx htU hSmall
    exact (scale_primitive_comparison ht (v := v) (fun l hl ↦ by
      have hh := hP l hl
      exact ⟨hh.1,hD l hl,(show (1/4:ℝ) ≤ 49/100 by norm_num).trans ((hh.2.2 (he l hl)).1),
        hh.2.1.2⟩)).2.2

/-- A compact amplitude cutoff in the actual dimensionless primitive is
supported, together with its derivative, in a fixed central common band. -/
theorem actual_common_primitive_cutoff_support (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t a b : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) (ha : 0 < a) (hab : a ≤ b)
    (hCen : (a/4)*s ≤ scaleCeiling s t/(2^52 : ℝ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupp : ∀ r, r ∉ Icc a b → f r = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hxS : x ∉ centralBand (a/4) (96*b) s Q.scale t) :
    let V := scalePrimitive Q.scale t x/s
    f V = 0 ∧ deriv f V = 0 := by
  let V := scalePrimitive Q.scale t x/s
  have hB := actual_common_primitive_bounds Q hs ht htU hx
  have hV : V ∉ Icc a b := by
    intro hV
    apply hxS
    change (a/4)*s ≤ Q.scale t x ∧ Q.scale t x ≤ (96*b)*s
    constructor
    · by_contra! hlt
      have hUpper := hB.2.2 (hlt.le.trans hCen)
      have hd := (le_div_iff₀ hs).mp hV.1
      linarith only [hUpper,hd,hlt]
    · have hd := (div_le_iff₀ hs).mp hV.2
      linarith only [hB.2.1,hd]
  refine ⟨hSupp V hV,?_⟩
  have ho : ∀ᶠ r in 𝓝 V, r ∉ Icc a b := isClosed_Icc.isOpen_compl.mem_nhds hV
  have he : f =ᶠ[𝓝 V] fun _ ↦ (0:ℝ) := ho.mono fun r hr ↦ hSupp r hr
  rw [he.deriv_eq,deriv_const]

end YauGap.Geometry
