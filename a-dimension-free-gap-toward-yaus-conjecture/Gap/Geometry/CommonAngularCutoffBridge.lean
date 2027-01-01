module

public import Gap.Geometry.CommonAngularCutoffPoint
public import Gap.Geometry.CommonRotationalAngleLog
public import Gap.Angular.ActualCommonHighCutoffBorel

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 1500000 in
/-- Actual log-time full angle versus the capped W20 boundary, with
both real integrability facts and the quantitative discarded mass. -/
theorem common_angular_cutoff_log_bridge {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) (B : Transport.Range X c C T)
    (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ X.U)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T 1 F)
    (hProfile : ∃ a : ℝ, ∀ w ≤ a, ∀ x, ‖x‖ = Real.sqrt n → F (Real.exp w) x = 0)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {P : ℝ} (hP : 0 ≤ P) (hMass : (X.law univ).toReal ≤ P) :
    let H t x := (1-sharpHighMovingCutoff s t (X.scale t) x)*W x
    let I f t l := RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) (f ∘ radial n)
    let g w := ∫ z in Ioi (1:ℝ), (96/z^97)*I W (Real.exp w) (z*Real.exp w)
    let g' w := ∫ z in Ioi (1:ℝ), (96/z^97)*I (H (Real.exp w)) (Real.exp w)
      (min (z*Real.exp w) (cutoffTime (Real.exp w)))
    let O := Iic (Real.log T)
    let D := commonCutoffNearCoeff (C)+angularCutoffFarCoeff (C)
    IntegrableOn g O ∧ IntegrableOn g' O ∧
      (∫ w in O,g w) ≤ (∫ w in O,g' w)+D*s*P*(T^7/7) := by
  let τ := weighted ρ
  let χ t := sharpHighMovingCutoff s t (X.scale t)
  let H t x := (1-χ t x)*W x
  let I f t l := RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) (f ∘ radial n)
  let g w := ∫ z in Ioi (1:ℝ), (96/z^97)*I W (Real.exp w) (z*Real.exp w)
  let g' w := ∫ z in Ioi (1:ℝ), (96/z^97)*I (H (Real.exp w)) (Real.exp w) (min (z*Real.exp w) (cutoffTime (Real.exp w)))
  let O := Iic (Real.log T)
  let D := commonCutoffNearCoeff (C)+angularCutoffFarCoeff (C)
  have hC := B.hc.trans_le B.hcc
  have hD : 0 ≤ D := by unfold D commonCutoffNearCoeff angularCutoffFarCoeff bandHeatConstant; positivity
  have hMass' : ((raw (ρ*W)) univ).toReal ≤ P := hLaw.symm ▸ hMass
  have hHd (t : ℝ) (ht : t ∈ Ioc 0 T) := common_cutoff_charges X B.hs ht.1 hW hLaw
  obtain ⟨U,_,hUm,_,hU⟩ := actual_common_high_cutoff_borel X B.hs
  let H₀ t x := U t x*W x
  have hH₀m : Measurable (Function.uncurry H₀) := hUm.mul (hW.meas.comp measurable_snd)
  have hH₀E (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H₀ t x = H t x := by
    have htU : t < X.U := by linarith only [ht.1,(B.time ht).1]
    unfold H₀ H χ
    rw [(hU t ⟨ht.1,htU⟩ x hx).1]
  have hH₀ (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (H₀ t) := by
    have hh : Charge (H t) := (hHd t ht).2.1
    obtain ⟨L,hL⟩ := hh.bdd
    refine ⟨hH₀m.comp ((measurable_const (a := t)).prodMk measurable_id),⟨L,?_⟩,?_⟩
    · intro x hx
      rw [hH₀E t ht x hx]
      exact hL x hx
    · intro x hx
      rw [hH₀E t ht x hx]
      exact hh.pos x hx
  have hH₀P (t : ℝ) (ht : t ∈ Ioc 0 T) : ((raw (ρ*H₀ t)) univ).toReal ≤ P := by
    have hμ : raw (ρ*H₀ t) ≤ raw (ρ*W) := withDensity_mono ((round_support n).mono fun x hx => by
      change ENNReal.ofReal (ρ x*H₀ t x) ≤ ENNReal.ofReal (ρ x*W x)
      rw [hH₀E t ht x hx]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hW.pos x hx) (sub_le_self _ (sharpHighScalarCutoff_mem_Icc _ _).1))
        (pair.2.2.2 x hx).1.le))
    let : IsFiniteMeasure (raw (ρ*W)) := ((rho_charge p pair).mul hW).finite
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hμ univ) ).trans hMass'
  let Q (t z : ℝ) : ℝ := z*t
  let Q' (t z : ℝ) : ℝ := min (z*t) (cutoffTime t)
  have hQ : Measurable (Function.uncurry Q) := measurable_snd.mul measurable_fst
  have hQ' : Measurable (Function.uncurry Q') := hQ.min (measurable_fst.pow_const (11/12:ℝ))
  have hQge (t : ℝ) (ht : t ∈ Ioc 0 T) (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : t ≤ Q t z := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hz.le ht.1.le)
  have hQ'ge (t : ℝ) (ht : t ∈ Ioc 0 T) (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : t ≤ Q' t z :=
    le_min (hQge t ht z hz) (cutoffTime_ge ht.1 (ht.2.trans hT₁))
  obtain ⟨hFull,hFullI⟩ := common_angular_pareto_log_integrable X B m hProfile hW hLaw
    (H := fun _ => W) (fun _ _ => hW) (hW.meas.comp measurable_snd) hP (fun _ _ => hMass') hQ hQge
  obtain ⟨hCap,hCapI⟩ := common_angular_pareto_log_integrable X B m hProfile hW hLaw
    hH₀ hH₀m hP hH₀P hQ' hQ'ge
  have hHrad (t : ℝ) (ht : t ∈ Ioc 0 T) : H₀ t ∘ radial n = H t ∘ radial n :=
    funext (fun x => hH₀E t ht (radial n x) (norm_radial x))
  have hEq (w : ℝ) (hw : w ∈ O) :
      (∫ z in Ioi (1:ℝ), (96/z^97)*I (H₀ (Real.exp w)) (Real.exp w) (Q' (Real.exp w) z)) = g' w := by
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    unfold I g'
    rw [hHrad _ ht]
  have hCapI' : IntegrableOn g' O := hCapI.congr ((ae_restrict_mem measurableSet_Iic).mono hEq)
  refine ⟨hFullI,hCapI',?_⟩
  have hEcost (w : ℝ) (hw : w ∈ O) : g w ≤ g' w+D*s*P*(Real.exp w)^7 := by
    let t := Real.exp w
    have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    have ht₁ := ht.2.trans hT₁
    have hLogT : Real.log t ≤ Real.log T := Real.log_le_log ht.1 ht.2
    have hNg : (10^9:ℝ)*((8:ℕ)+1) ≤ -Real.log t := by norm_num at hN ⊢; linarith only [hN,hLogT]
    have hLogg : Real.log (C) ≤ 3*(-Real.log t) := by linarith only [hLog,hLogT]
    have hCutg : 2*cutoffTime t ≤ X.U :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : 0 ≤ (11/12:ℝ))) (by norm_num)).trans hCut
    have hBridge := common_angular_cutoff_at_time X B ht ht₁ hCutg hNg hLogg (m.mask _ ht) hW hLaw hP hMass
    have hCapE := (hCap w hw).2
    change ENNReal.ofReal (∫ z in Ioi (1:ℝ),(96/z^97)*I (H₀ t) t (Q' t z)) =
      movingPareto (fun z => ENNReal.ofReal (I (H₀ t) t (Q' t z))) at hCapE
    rw [hEq w hw] at hCapE
    unfold I at hCapE
    rw [hHrad t ht] at hCapE
    have hFullE : ENNReal.ofReal (g w) = movingPareto (fun z => ENNReal.ofReal (I W t (z*t))) := (hFull w hw).2
    have hCapE' : ENNReal.ofReal (g' w) =
        movingPareto (fun z => ENNReal.ofReal (I (H t) t (min (z*t) (cutoffTime t)))) := hCapE
    change movingPareto (fun z => ENNReal.ofReal (I W t (z*t))) ≤
      movingPareto (fun z => ENNReal.ofReal (I (H t) t (min (z*t) (cutoffTime t))))+
        ENNReal.ofReal (D*s*P*t^7) at hBridge
    have hCp : 0 ≤ g' w := (hEq w hw) ▸ (hCap w hw).1
    have hErr : 0 ≤ D*s*P*t^7 := by have := B.hs; have := ht.1; positivity
    rw [← hFullE,← hCapE',← ENNReal.ofReal_add hCp hErr] at hBridge
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hCp hErr)).1 hBridge
  let A₀ w := D*s*P*(Real.exp w)^7
  have heExp : (fun w : ℝ => (Real.exp w)^7) = fun w => Real.exp (7*w) :=
    funext fun w => by simpa using (Real.exp_natCast_mul 7 w).symm
  have hA₀ : IntegrableOn A₀ O := by
    unfold A₀ O
    simp_rw [show ∀ w : ℝ, (Real.exp w)^7 = Real.exp (7*w) from congrFun heExp]
    exact (integrableOn_exp_mul_Iic (a := 7) (by norm_num) (Real.log T)).const_mul _
  have hA := integral_mono_ae hFullI (hCapI'.add hA₀) ((ae_restrict_mem measurableSet_Iic).mono hEcost)
  change (∫ w in O,g w) ≤ ∫ w in O,g' w+A₀ w at hA
  rw [integral_add hCapI' hA₀] at hA
  refine hA.trans_eq (congrArg ((∫ w in O,g' w) + ·) ?_)
  unfold A₀ O
  have heT : Real.exp (7*Real.log T) = T^7 := by
    have he := congrFun heExp (Real.log T)
    rwa [Real.exp_log B.hT,eq_comm] at he
  rw [integral_const_mul,heExp,integral_exp_mul_Iic (by norm_num : (0:ℝ) < 7),heT]

end YauGap.Geometry
