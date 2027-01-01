module
public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.ActualFarBandHeat
public import Gap.Moving.ActualBandHeatLong
public import Gap.Moving.HighBandPowers
public import Gap.Endpoint.CommonLawMassBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_log_scale_time_drift (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) (hlU : 2*l ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := Q.scale
    (-48 : ℝ)*Real.log (l/t) ≤ Real.log (v l x)-Real.log (v t x) ∧
      Real.log (v l x)-Real.log (v t x) ≤ 96*Real.log (l/t) := by
  let v := Q.scale
  let f := fun r => v r x
  have hpos (r : ℝ) (hr : r ∈ Icc t l) : 0 < r := ht.trans_le hr.1
  have htwo (r : ℝ) (hr : r ∈ Icc t l) : 2*r ≤ Q.U :=
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans hlU
  have htemp (r : ℝ) (hr : r ∈ Icc t l) :=
    Q.temporal hs hx (hpos r hr) (htwo r hr)
  have hD (r : ℝ) (hr : r ∈ Icc t l) : DifferentiableAt ℝ (fun w => Real.log (f w)) r := by
    have hrU : r < Q.U := by linarith only [htwo r hr,hpos r hr]
    have hh := Q.scale_hasDerivAt hs hx (hpos r hr) hrU
    change HasDerivAt f _ r at hh
    exact (hh.log (htemp r hr).1.ne').differentiableAt
  have hTp : 0 < f t := (htemp t ⟨le_rfl,htl⟩).1
  have hLp : 0 < f l := (htemp l ⟨htl,le_rfl⟩).1
  have htl₀ : 0 < t/l := div_pos ht (ht.trans_le htl)
  have hU := scale_power_upper (v := f) (a := -48) ht htl
    (fun r hr => ⟨(htemp r hr).1,hD r hr,(htemp r hr).2.1.1⟩)
  have hL := scale_power_lower (v := f) (a := 96) ht htl
    (fun r hr => ⟨(htemp r hr).1,hD r hr,(htemp r hr).2.1.2⟩)
  have hUlog := (Real.log_le_log_iff hTp (mul_pos hLp (Real.rpow_pos_of_pos htl₀ _))).mpr hU
  have hLlog := (Real.log_le_log_iff (mul_pos hLp (Real.rpow_pos_of_pos htl₀ _)) hTp).mpr hL
  rw [Real.log_mul hLp.ne' (Real.rpow_pos_of_pos htl₀ _).ne',Real.log_rpow htl₀] at hUlog hLlog
  have he : Real.log (t/l) = -Real.log (l/t) := by
    rw [Real.log_div ht.ne' (ht.trans_le htl).ne',Real.log_div (ht.trans_le htl).ne' ht.ne']
    ring
  rw [he] at hUlog hLlog
  change (-48 : ℝ)*Real.log (l/t) ≤ Real.log (f l)-Real.log (f t) ∧ _
  exact ⟨by linarith only [hUlog],by linarith only [hLlog]⟩

end YauGap.Geometry
