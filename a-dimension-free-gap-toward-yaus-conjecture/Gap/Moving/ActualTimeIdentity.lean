module

public import Gap.Moving.ActualScoreAngleBudget
public import Gap.Moving.ActualPrimitiveGradient
public import Gap.Moving.MovingBivector

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The exact error in the moving time identity after keeping only the
truncated normal heat contribution of the single positive weight. -/
def movingBivectorError (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (W : Amb n → ℝ) (v : ℝ → Amb n → ℝ) (t L : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) :
    Amb n ⊗[ℝ] Amb n :=
  lineComplement e (sphereBivector n x (gradS (v t) x))-averagedWeakNormal n τ A W t L x e

set_option maxRecDepth 3500 in
set_option maxHeartbeats 850000 in
/-- The true moving derivative satisfies (W:18), and its derivative
in (W:19) is the derivative of the physical primitive at fixed line. -/
theorem actual_moving_time_identity (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1)
    {h h' : ℝ → ℝ} :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let V := fun l => scalePrimitive v l x
    let f := fun l => v l x
    let F := fun l => lineComplement e (sphereBivector n x (scalePrimitiveGradient v l x))
    let Fdot := lineComplement e (sphereBivector n x (gradS (v t) x))
    let r := Real.log t
    let H := h (V t/s)
    let D := t*deriv f t-v t x/8
    let J := ∫ l in Ioc t L, movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x e
    let E := movingBivectorError n τ A W v t L x e
    let I := J+8*‖E‖^2/(v t x)
    v t x ≤ C₀*s → HasDerivAt h (h' (V t/s)) (V t/s) →
      0 < D ∧ ‖Fdot‖^2 ≤ I*D ∧
      H*I+(h' (V t/s)/s)*‖F t‖^2 =
        H*(I-‖Fdot‖^2/D)+H/D*‖Fdot-(D/(v t x)) • F t‖^2+
          deriv (fun l => h (V (Real.exp l)/s)*‖F (Real.exp l)‖^2/f (Real.exp l)) r+
            (1/8)*H*‖F t‖^2/(v t x) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let V := fun l => scalePrimitive v l x
  let f := fun l => v l x
  let F := fun l => lineComplement e (sphereBivector n x (scalePrimitiveGradient v l x))
  let Fdot := lineComplement e (sphereBivector n x (gradS (v t) x))
  let r := Real.log t
  let H := h (V t/s)
  let D := t*deriv f t-v t x/8
  let J := ∫ l in Ioc t L, movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x e
  let E := movingBivectorError n τ A W v t L x e
  let I := J+8*‖E‖^2/(v t x)
  have hE : Real.exp r = t := Real.exp_log ht
  change v t x ≤ C₀*s → HasDerivAt h (h' (V t/s)) (V t/s) → 0 < D ∧ ‖Fdot‖^2 ≤ I*D ∧ _
  intro hv hh₁
  have hv₀ : 0 < v t x := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
  have hJB := actual_normal_angle_average hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htL hL htU hCut htSmall hSmall hx he hv
  let R := averagedWeakNormal n τ A W t L x e
  let β := t*deriv f t-v t x/4
  change 0 ≤ J ∧ 0 ≤ β ∧ ‖R‖^2 ≤ J*β at hJB
  have hD : β+v t x/8 = D := by dsimp only [D,β]; ring
  have hD₀ : 0 < D := hD ▸ add_pos_of_nonneg_of_pos hJB.2.1 (div_pos hv₀ (by norm_num))
  have hFdot : R+E = Fdot := by dsimp only [E,movingBivectorError,R,Fdot]; abel
  have hSq := moving_score_with_error (E := E) hJB.1 hJB.2.1 hv₀ hJB.2.2
  rw [hD,hFdot] at hSq
  refine ⟨hD₀,hSq,?_⟩
  have her := Real.hasDerivAt_exp r
  have hfD : HasDerivAt f (deriv f t) t :=
    (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht
      (by linarith only [ht,htU]) hx).differentiableAt.hasDerivAt
  have hLv := (actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htU hCut htSmall hSmall hx hv t ⟨ht,htL.trans hL⟩).1
  have hVI := (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx hLv).2.1
  let g := fun l => f l/l
  have hVI' : IntervalIntegrable g volume 0 t := by
    have hVI'' : IntegrableOn g (Ioc 0 t) := by
      change Integrable g (volume.restrict (Ioc 0 t))
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact hVI
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hVI''
  have htc : t < ε^2/32 := by linarith only [ht,htU]
  have hg (l : ℝ) (hl : l ∈ Ioo 0 (ε^2/32)) : ContinuousAt g l := by
    have hd := (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu hl.1 hl.2 hx).continuousAt
    change ContinuousAt f l at hd
    exact hd.div continuousAt_id hl.1.ne'
  have hVd₀ := intervalIntegral.integral_hasDerivAt_right hVI'
    (ContinuousAt.stronglyMeasurableAtFilter (s := Ioo 0 (ε^2/32)) isOpen_Ioo hg t ⟨ht,htc⟩)
    (hg t ⟨ht,htc⟩)
  have hVd : HasDerivAt V (f t/t) t := by
    apply hVd₀.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with l hl
    change scalePrimitive v l x = _
    rw [intervalIntegral.integral_of_le hl.le,scalePrimitive,restrict_Ioo_eq_restrict_Ioc]
  have hFd : HasDerivAt F (t⁻¹ • Fdot) t :=
    moving_primitive_bivector_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx e
  have hfv := (show HasDerivAt f (deriv f t) (Real.exp r) by rw [hE]; exact hfD).comp r her
  have hVv := (show HasDerivAt V (f t/t) (Real.exp r) by rw [hE]; exact hVd).comp r her
  have hFv := (show HasDerivAt F (t⁻¹ • Fdot) (Real.exp r) by rw [hE]; exact hFd).scomp r her
  have hfv' : HasDerivAt (fun l => f (Real.exp l)) (t*deriv f t) r := by
    simpa only [Function.comp_def,hE,mul_comm (deriv f t) t] using hfv
  have hVrate : (f t/t)*Real.exp r = v t x := by rw [hE,div_mul_cancel₀ _ ht.ne']
  have hVv' : HasDerivAt (fun l => V (Real.exp l)) (v t x) r := by
    simpa only [Function.comp_def,hVrate] using hVv
  have hFrate : Real.exp r • (t⁻¹ • Fdot) = Fdot := by
    rw [hE,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have hFv' : HasDerivAt (fun l => F (Real.exp l)) Fdot r := by
    simpa only [Function.comp_def,hFrate] using hFv
  have hh : HasDerivAt h (h' (V (Real.exp r)/s)) (V (Real.exp r)/s) := by
    rw [hE]
    exact hh₁
  have hvv : f (Real.exp r) ≠ 0 := by rw [hE]; exact hv₀.ne'
  have hbb : t*deriv f t-(1/4 : ℝ)/2*f (Real.exp r) ≠ 0 := by
    rw [hE,show (1/4:ℝ)/2=1/8 by norm_num]
    have hE' : t*deriv f t-(1/8 : ℝ)*f t = D := by dsimp only [D,f]; ring
    exact hE'.symm ▸ hD₀.ne'
  have hVv'' : HasDerivAt (fun l => V (Real.exp l)) (f (Real.exp r)) r := by
    rw [hE]
    exact hVv'
  have hId := moving_time_identity (r := r) (v := fun l => f (Real.exp l))
    (V := fun l => V (Real.exp l)) (M := fun l => F (Real.exp l)) (I := I)
    hs.ne' hvv hbb hfv' hVv'' hh hFv'
  dsimp only at hId
  rw [hE,show (1/4:ℝ)/2=1/8 by norm_num] at hId
  have hDin : t*deriv f t-(1/8 : ℝ)*v t x = D := by dsimp only [D]; ring
  change H*I+(h' (V t/s)/s)*‖F t‖^2 = _
  change _ = H*(I-‖Fdot‖^2/(t*deriv f t-(1/8 : ℝ)*v t x))+
    H/(t*deriv f t-(1/8 : ℝ)*v t x)*‖Fdot-((t*deriv f t-(1/8 : ℝ)*v t x)/(v t x)) • F t‖^2+_+_ at hId
  rwa [hDin] at hId

end YauGap.Moving
