module

public import Gap.Geometry.HeatTraceBounds
public import Gap.Geometry.CorrectedClassicalDivergence
public import Gap.Recovery.RoundHeatSemigroup

/-! # Composition and integration on the physical round sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Recovery

theorem round_eq_on_sphere_of_ae {n : ℕ} (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hEq : f =ᵐ[round n] g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) : f x = g x := by
  by_contra he
  let U := {z : Amb n | f z ≠ g z}
  have hU : IsOpen U := isOpen_ne_fun hf hg
  have hp := round_open_pos hn hx hU (show x ∈ U from he)
  have hm : round n U = 0 := by
    rw [← ae_iff]
    exact hEq.mono fun _ hz => hz
  exact hp.ne' hm

theorem heatApply_sub {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : 0 < t) (x : Amb n) :
    heatApply K t (fun z => f z - g z) x = heatApply K t f x - heatApply K t g x := by
  have hRound := isotropic_round_stress hn
  have hC : Continuous (K t x) := (hK.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [heatApply, ite_eq_right ht.ne', mul_sub]
  exact integral_sub (hRound.integrable (hC.mul hf)) (hRound.integrable (hC.mul hg))

theorem round_heatKernel_semigroup_smooth {n : ℕ} (hn : 0 < n)
    {K : RoundKernel n} (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    heatApply K (t+s) f x = heatApply K t (heatApply K s f) x := by
  have hu := hK.2.2.2 f hf
  have h₂ := hK.2.2.2 (heatApply K s f) (hu.2.1 s hs)
  exact round_eq_on_sphere_of_ae hn (hu.2.1 (t+s) (add_pos ht hs)).continuous
    (h₂.2.1 t ht).continuous (round_heatKernel_semigroup_smooth_ae hn hK hLap hf hs ht.le) hx

theorem heat_trace_compose {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    heatApply K t (fun y => f y - heatApply K t f y) x =
      heatApply K t f x - heatApply K (2 * t) f x := by
  rw [heatApply_sub hn hK hf.continuous ((hK.2.2.2 f hf).2.1 t ht).continuous ht,
    two_mul, round_heatKernel_semigroup_smooth hn hK hLap hf ht ht hx]

theorem integral_heatApply_eq_density {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}
    (hA : IsStress τ A) {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    (∫ x, heatApply K t f x ∂τ) =
      ∫ y, (∫ x, K t x y ∂τ) * f y ∂round n := by
  let : IsProbabilityMeasure τ := hA.1
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have hτS : ∀ᵐ x ∂τ, x ∈ S := hA.2.1.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hωS : ∀ᵐ x ∂round n, x ∈ S :=
    (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hSup : ∀ᵐ p ∂τ.prod (round n), p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hS)).mpr
      (hτS.mono fun x hx => hωS.mono fun y hy => show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  have hC : Continuous (fun p : Amb n × Amb n => K t p.1 p.2 * f p.2) :=
    (hK.1 t ht).continuous.mul (hf.comp continuous_snd)
  have hSc : IsCompact S := isCompact_sphere _ _
  have hPair := hC.continuousOn.integrableOn_compact (μ := τ.prod (round n)) (hSc.prod hSc)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSup] at hPair
  simp only [heatApply, ite_eq_right ht.ne']
  rw [integral_integral_swap hPair]
  simp_rw [integral_mul_const]

end YauGap.Geometry
