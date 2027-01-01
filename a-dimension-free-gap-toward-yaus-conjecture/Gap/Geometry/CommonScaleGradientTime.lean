module

public import Gap.Endpoint.CommonAveragedSpatial

/-! # Time dependence of the actual spatial gradient of a common scale -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_scale_gradient_formula (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t ≤ S.U) (x : Amb n) :
    gradS (S.scale t) x =
      (96*t^96) • (∫ l in t..S.U,gradS (fun y => activeSaturation s S.raw l y/l^97) x) := by
  let G l (y : Amb n) := activeSaturation s S.raw l y/l^97
  let β := ∫ l in Ioi S.U,scaleCeiling s l/l^97
  have hJ := S.cutoff_jets hs ht
  change gradS (S.scale t) x = (96*t^96) • (∫ l in t..S.U,gradS (G l) x)
  rw [S.scale_formula hs ht htU]
  exact (round_time_integral_affine (g := G) htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
    (96*t^96) β x).1

set_option maxHeartbeats 900000 in
theorem actual_common_scale_gradient_continuousAt (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t < S.U) (x : Amb n) :
    ContinuousAt (fun l => gradS (S.scale l) x) t := by
  let G l (y : Amb n) := activeSaturation s S.raw l y/l^97
  let F l := gradS (G l) x
  let I := Icc (t/2) S.U
  have hI : t/2 ≤ S.U := (half_le_self ht.le).trans htU.le
  have hJ := S.cutoff_jets hs (half_pos ht)
  have hJf : ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ I) := hJ.2.2.1
  let L := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  let j (l : ℝ) := (x,l)
  have hmap : MapsTo j I (univ ×ˢ I) := fun l hl => ⟨mem_univ x,hl⟩
  have hJc : Continuous j := continuous_const.prodMk continuous_id
  have hFc : ContinuousOn F I := by
    have hc := hJf.comp hJc.continuousOn hmap
    change ContinuousOn (fun l => fderiv ℝ (G l) x) I at hc
    change ContinuousOn (fun l => proj x (L (fderiv ℝ (G l) x))) I
    exact (proj x).continuous.comp_continuousOn (L.continuous.comp_continuousOn hc)
  let F₀ := IccExtend hI (fun l : I => F l)
  have hF₀ : Continuous F₀ := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hFc)
  have hFormula : (fun r : ℝ => (96*r^96) • (∫ l in r..S.U,F₀ l)) =ᶠ[𝓝 t] fun r => gradS (S.scale r) x := by
    filter_upwards [lt_mem_nhds (half_lt_self ht),gt_mem_nhds htU] with r hrl hru
    have h₀ := actual_common_scale_gradient_formula S hs ((half_pos ht).trans hrl) hru.le x
    change _ = gradS (S.scale r) x
    rw [h₀]
    apply congrArg (fun z : Amb n => (96*r^96) • z)
    apply intervalIntegral.integral_congr
    intro l hl
    rw [uIcc_of_le hru.le] at hl
    exact IccExtend_of_mem _ _ ⟨hrl.le.trans hl.1,hl.2⟩
  have hR := ((hasDerivAt_pow 96 t).const_mul 96).smul
    (intervalIntegral.integral_hasStrictDerivAt_left (hF₀.intervalIntegrable t S.U)
      (hF₀.stronglyMeasurableAtFilter _ _) hF₀.continuousAt).hasDerivAt
  exact (hR.congr_of_eventuallyEq hFormula.symm).continuousAt

end YauGap.Geometry
