module
public import Gap.Recovery.ActualPhaseCenterPairBounds
public import Gap.Recovery.WeakSourceHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Comparison Heat InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2200000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phaseCenterEnergyDensity_nonneg (h : SmoothPair ρ A)
    {m G : Amb n→ℝ} (hG : Charge G) (d : Amb n→Amb n) :
    ∀ᵐ x ∂round n,0≤phaseCenterEnergyDensity ρ A m G d x := by
  filter_upwards [round_support n] with x hx
  exact mul_nonneg (mul_nonneg (h.2.2.2 x hx).1.le (div_nonneg (sq_nonneg _) (hG.pos x hx)))
    ((h.2.2.2 x hx).2.1.2.2.1 _)

/-- The true sampled energy density is physical L² with the actual
bounded multiplier and reciprocal restricted weight. Row constants
are only needed for integrability, not for the later uniform bounds. -/
theorem phaseCenterEnergyDensity_memLp (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Charge G)
    {d : Amb n→Amb n} (hd : Measurable d)
    {M N B : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hMb : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hNb : ∀ x,‖x‖=Real.sqrt n→|m x/G x|≤N)
    (hDb : ∀ x,‖x‖=Real.sqrt n→‖d x‖≤B) :
    MemLp (phaseCenterEnergyDensity ρ A m G d) 2 (round n) := by
  have h0 := phaseCenterEnergyDensity_nonneg (m:=m) h hG d
  refine MemLp.of_bound (phaseCenterEnergyDensity_measurable h hm hG.meas hd).aestronglyMeasurable
    (p.upper*(M*N)*B^2) ?_
  filter_upwards [round_support n,h0] with x hx hx0
  rw [Real.norm_eq_abs,abs_of_nonneg hx0]
  have hA := (h.2.2.2 x hx).2.1
  have hP₀ : 0≤p.upper := (h.2.2.2 x hx).1.le.trans (p.le_upper x hx)
  have hR : m x^2/G x≤M*N := by
    rw [show m x^2/G x=m x*(m x/G x) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hMb x hx) (hNb x hx) (abs_nonneg _) hM
  exact mul_le_mul (mul_le_mul (p.le_upper x hx) hR
    (div_nonneg (sq_nonneg _) (hG.pos x hx)) hP₀)
    ((hA.2.2.2.1 _).trans (pow_le_pow_left₀ (norm_nonneg _) (hDb x hx) 2))
    (hA.2.2.1 _) (mul_nonneg hP₀ (mul_nonneg hM hN))

/-- Exact self-adjoint integral of the genuine scalar energy heat over
any measurable bad-center set. -/
theorem phaseCenterEnergy_heat_set_integral (hn : 0<n) {l : ℝ} (hl : 0<l)
    {F : Amb n→ℝ} (hF : MemLp F 2 (round n))
    {D : Set (Amb n)} (hD : MeasurableSet D) :
    (∫ x in D,heatApply (kernel n) l F x ∂round n)=
      ∫ x,F x*heatApply (kernel n) l (D.indicator (fun _=>1)) x ∂round n := by
  have hI : MemLp (D.indicator (fun _=>(1:ℝ))) 2 (round n) :=
    (memLp_const (1:ℝ)).indicator hD.nullMeasurableSet
  have hEq := round_heatApply_pair_symm_L2 hn hl hF hI
  rw [← hEq,← integral_indicator hD]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by by_cases hx:x∈D <;> simp [hx]

theorem phaseCenterEnergy_heat_mass (hn : 0<n) {l : ℝ} (hl : 0<l)
    {F : Amb n→ℝ} (hF : MemLp F 2 (round n)) :
    (∫ x,heatApply (kernel n) l F x ∂round n)=∫ x,F x ∂round n := by
  have hI := phaseCenterEnergy_heat_set_integral hn hl hF
    (D:=univ) MeasurableSet.univ
  rw [Measure.restrict_univ,Set.indicator_univ] at hI
  rw [hI]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [round_heat_apply_const hn hl.le hx,mul_one]

/-- Integrating an actual pointwise product-square error uses the
physical volume and no dimension-dependent constant. -/
theorem phase_center_integrated_square {q : Amb n→ℝ} {v E : Amb n→ℝ}
    {a : ℝ} (ha : 0≤a) (hq : AEStronglyMeasurable q (round n)) (hv : MemLp v 2 (round n))
    (hE : Integrable E (round n)) (hE0 : ∀ᵐ x ∂round n,0≤E x)
    (hPoint : ∀ᵐ x ∂round n,q x^2≤v x^2*E x*a) :
    |∫ x,q x ∂round n|^2≤a*(∫ x,v x^2 ∂round n)*(∫ x,E x ∂round n) := by
  have h := good_center_replacement_bound (round n) (η:=a) (s:=1) (t:=1)
    ha (by norm_num) (by norm_num) hq hv hE hE0
    (R:=fun _=>a) (ae_of_all _ fun _=>by simp) hPoint
  simp only [mul_one,div_one] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs) 2).trans h

end YauGap.Recovery
