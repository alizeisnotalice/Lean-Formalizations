module

public import Gap.Selection.MovingHeatLevel
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Endpoint.CommonSpatialJets

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Endpoint YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
variable {s : ℝ} {ι : Type*}

theorem common_scale_log_certificate (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {r : ℝ} (hr : 0 < r) (hrU : 2*r ≤ Q.U) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |(Real.log (Q.scale r x)-Real.log s)-g x| ≤ 1 ∧ ‖gradS g x‖ ≤ 174/Real.sqrt r := by
  let v := Q.scale r
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hrU' : r ≤ Q.U := by linarith only [hr,hrU]
  have hSp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := Q.spatial hs hr hrU' hy
  obtain ⟨x,hx⟩ := (round_support n).exists
  have hS : S.Nonempty := ⟨x,(mem_sphere_zero_iff_norm).2 hx⟩
  have hv : Continuous v := (hSp x hx).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (Q.temporal hs
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,mem_sphere,dist_zero_right] using hy₀) hr hrU).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,mem_sphere,dist_zero_right] using hy)
  obtain ⟨G,hG,hjg⟩ := exists_smooth_log_approx hn hr hm (v := v) hmp
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun d hd => Q.smooth_approx hs hr hrU' hd) zero_lt_one
  refine ⟨fun x => G x - Real.log s,hG.sub contDiff_const,fun y hy => ⟨?_,?_⟩⟩
  · convert (hjg y hy).1 using 2
    ring
  · have he : gradS (fun x => G x - Real.log s) y = gradS G y := by
      unfold gradS gradient
      rw [show (fun x => G x - Real.log s) = G - (fun _ => Real.log s) by rfl]
      rw [fderiv_sub (hG.differentiable (by simp) y) (differentiableAt_const (Real.log s)),fderiv_const_apply]
      simp
    rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [div_pow,Real.sq_sqrt hr.le]
    exact (hjg y hy).2.1.trans (div_le_div_of_nonneg_right (by norm_num) hr.le)

theorem common_scale_log_time_drift (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) (hlU : 2*l ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    -48*Real.log (l/t) ≤ Real.log (Q.scale l x)-Real.log (Q.scale t x) ∧
    Real.log (Q.scale l x)-Real.log (Q.scale t x) ≤ 96*Real.log (l/t) := by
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

theorem common_scale_log_occupation (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {T : ℝ} (hTU : 2*T ≤ Q.U) (j : ℤ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
    volume {r : ℝ | Real.exp r ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (Q.scale (Real.exp r) x)-Real.log s ∧
      Real.log (Q.scale (Real.exp r) x)-Real.log s < ((j:ℝ)+1)*Real.log 2} ≤
    ENNReal.ofReal (8*Real.log 2+Real.log (2^53)/48) := by
  let v := Q.scale
  let c₀ := Real.exp ((j:ℝ)*Real.log 2)
  let C₀ := Real.exp (((j:ℝ)+1)*Real.log 2)
  have hc : 0 < c₀ := Real.exp_pos _
  have hC : 0 < C₀ := Real.exp_pos _
  have hCC : C₀ = 2*c₀ := by
    unfold C₀ c₀
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  have hCC' : c₀ ≤ C₀ := by
    rw [hCC]
    linarith only [hc]
  have h := Q.log_band_length hs hx hc hCC' hTU
  let S := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (v (Real.exp a) x)-Real.log s ∧
      Real.log (v (Real.exp a) x)-Real.log s < ((j:ℝ)+1)*Real.log 2}
  change volume S ≤ _
  have hSub : S ⊆ {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s} := by
    intro a ha
    have ht : 0 < Real.exp a := Real.exp_pos _
    have htU : 2*Real.exp a ≤ Q.U := by linarith only [ha.1,hTU]
    have hv : 0 < v (Real.exp a) x :=
      (Q.temporal hs hx ht htU).1
    have hV := Real.exp_log hv
    have hS := Real.exp_log hs
    have h₁ := Real.exp_le_exp.mpr ha.2.1
    have h₂ := Real.exp_le_exp.mpr ha.2.2.le
    rw [Real.exp_sub,hV,hS] at h₁ h₂
    exact ⟨ha.1,(le_div_iff₀ hs).1 h₁,(div_le_iff₀ hs).1 h₂⟩
  change volume {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s}
    ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)+Real.log ((2^52)*C₀/c₀)/48) at h
  rw [hCC,show 2*c₀/c₀ = 2 by field_simp [hc.ne'],
    show (2:ℝ)^52*(2*c₀)/c₀ = 2^53 by rw [pow_succ]; field_simp [hc.ne']] at h
  rw [hCC] at hSub
  exact (measure_mono hSub).trans h

/-- The moving logarithmic profile is the one built from all the actual
positive common sources of Section 8. -/
def commonMovingHeatLevel (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    MovingHeatLevel n where
  limit := Q.U
  level t x := Real.log (Q.scale t x)-Real.log s
  measurable_level := (Real.measurable_log.comp (Q.scale_joint_measurable hs.le)).sub measurable_const
  approx := fun _ hr hrU => common_scale_log_certificate Q hs hr hrU
  drift := fun _ ht _ htr hrU _ hx => by
    obtain ⟨h₁,h₂⟩ := common_scale_log_time_drift Q hs ht htr hrU hx
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  occupation := fun _ hT j x hx => common_scale_log_occupation Q hs hT j x hx

end YauGap.Selection
