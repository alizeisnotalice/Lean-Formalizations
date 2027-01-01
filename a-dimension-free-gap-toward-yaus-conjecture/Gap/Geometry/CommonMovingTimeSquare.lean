module

public import Gap.Geometry.CommonPrimitiveTimeDerivative
public import Gap.Moving.TimeAbsorption

/-! # Exact common-scale completion of the time square -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_time_square (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hAct : S.scale t x ≤ scaleCeiling s t/(2^52 : ℝ))
    (e : Amb n ⊗[ℝ] Amb n) (f : ℝ → ℝ) {I : ℝ}
    (hf : DifferentiableAt ℝ f (scalePrimitive S.scale t x/s)) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let r := Real.log t
    let v u := S.scale (Real.exp u) x
    let V u := scalePrimitive S.scale (Real.exp u) x
    let M u := L (scalePrimitiveGradient S.scale (Real.exp u) x)
    let D := L (gradS (S.scale t) x)
    let b := 96*(v r-saturatedScale s S.U heatCutoff S.density t x)-(49/200 : ℝ)*v r
    let H := f (V r/s)
    0 < b ∧ b ≤ 96*v r ∧
    H*I+(deriv f (V r/s)/s)*‖M r‖^2 =
      H*(I-‖D‖^2/b)+H/b*‖D-(b/v r) • M r‖^2+
      deriv (fun u => f (V u/s)*‖M u‖^2/v u) r+(49/200 : ℝ)*H*‖M r‖^2/v r := by
  intro L r v V M D b H
  have hE : Real.exp r = t := Real.exp_log ht
  have hVE : v r = S.scale t x := congrArg (fun t => S.scale t x) hE
  have htU' : t < S.U := by linarith only [ht,htU]
  have hT := S.temporal hs hx ht htU
  have hv₀ : 0 < v r := hVE ▸ hT.1
  have hdLog := ((S.scale_hasDerivAt hs hx ht htU').log hT.1.ne').deriv
  have hRate : t*deriv (fun u => Real.log (S.scale u x)) t =
      96*(S.scale t x-saturatedScale s S.U heatCutoff S.density t x)/(S.scale t x) := by
    rw [hdLog,mul_div_assoc]
    field_simp [ht.ne',hT.1.ne']
  have hLo := (hT.2.2 hAct).1
  have hHi := hT.2.1.2
  rw [hRate] at hLo hHi
  have hLo' := (le_div_iff₀ hT.1).mp hLo
  have hHi' := (div_le_iff₀ hT.1).mp hHi
  have hb : 0 < b := by
    dsimp only [b]
    rw [hVE]
    linarith only [hLo',hT.1]
  have hbHi : b ≤ 96*v r := by
    dsimp only [b]
    rw [hVE]
    linarith only [hHi',hT.1]
  refine ⟨hb,hbHi,?_⟩
  obtain ⟨hv',hV',hM'⟩ := actual_common_primitive_log_derivatives S hs ht htU hx e
  have hf' : HasDerivAt f (deriv f (V r/s)) (V r/s) := by
    apply DifferentiableAt.hasDerivAt
    simpa only [V,hE] using hf
  have hvd : HasDerivAt v (96*(v r-saturatedScale s S.U heatCutoff S.density t x)) r := by
    rw [hVE]
    exact hv'
  have hVd : HasDerivAt V (v r) r := by rw [hVE]; exact hV'
  have hbb : 96*(v r-saturatedScale s S.U heatCutoff S.density t x)-(49/100 : ℝ)/2*v r ≠ 0 := by
    norm_num only [show (49/100:ℝ)/2 = 49/200 by norm_num]
    exact hb.ne'
  have h := moving_time_identity (growth := (49/100 : ℝ)) (I := I) hs.ne' hv₀.ne' hbb hvd hVd hf' hM'
  simpa only [show (49/100:ℝ)/2 = 49/200 by norm_num] using h

/-- The same numerical constant controls the projected derivative and
angle at the larger common growth exponent. -/
theorem actual_common_time_square_dominates (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hAct : S.scale t x ≤ scaleCeiling s t/(2^52 : ℝ))
    (e : Amb n ⊗[ℝ] Amb n) (f : ℝ → ℝ) {I : ℝ}
    (hf : DifferentiableAt ℝ f (scalePrimitive S.scale t x/s))
    (hf₀ : 0 ≤ f (scalePrimitive S.scale t x/s)) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let r := Real.log t
    let v u := S.scale (Real.exp u) x
    let V u := scalePrimitive S.scale (Real.exp u) x
    let M u := L (scalePrimitiveGradient S.scale (Real.exp u) x)
    let D := L (gradS (S.scale t) x)
    let b := 96*(v r-saturatedScale s S.U heatCutoff S.density t x)-(49/200 : ℝ)*v r
    let H := f (V r/s)
    ‖D‖^2 ≤ I*b →
    (1/1600 : ℝ)*H*(I+‖M r‖^2/(v r))+
      deriv (fun u => f (V u/s)*‖M u‖^2/v u) r ≤ H*I+(deriv f (V r/s)/s)*‖M r‖^2 := by
  intro L r v V M D b H hScore
  have hE : Real.exp r = t := Real.exp_log ht
  have hp : 0 < v r := by
    change 0 < S.scale (Real.exp r) x
    rw [hE]
    exact (S.temporal hs hx ht htU).1
  have hf' : 0 ≤ H := by simpa only [H,V,hE] using hf₀
  obtain ⟨hb,hbHi,hId⟩ := actual_common_time_square S hs ht htU hx hAct e f (I := I) hf
  have hI : ‖D‖^2/b ≤ I := (div_le_iff₀ hb).2 hScore
  have hDom := moving_time_square_absorption (M := M r) hp hb hbHi hf' hI
  have hCoeff : (1/8:ℝ)*H*‖M r‖^2/v r ≤ (49/200:ℝ)*H*‖M r‖^2/v r := by
    simp only [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hf' (div_nonneg (sq_nonneg _) hp.le))
  linarith only [hId,hDom,hCoeff]

end YauGap.Geometry
