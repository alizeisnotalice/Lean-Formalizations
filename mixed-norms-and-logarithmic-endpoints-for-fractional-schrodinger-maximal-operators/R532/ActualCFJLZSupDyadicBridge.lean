module
public import R532.ActualCFJLZIntervalSup

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval

theorem actualIntervalSup_le_of_all (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b:ℝ)(z:Plane){B:ℝ}(hB:0 ≤ B)
    (hAll:∀c d,a ≤ c → c ≤ d → d ≤ b → physicalIntervalAmplitude φ h z c d ≤ B):
    actualIntervalSup φ h a b z ≤ B :=by
  let S:=⨆p:intervalEndpoints a b,ENNReal.ofReal (physicalIntervalAmplitude φ h z p.1.1 p.1.2)
  have hS:S ≤ ENNReal.ofReal B:=iSup_le (fun p=>ENNReal.ofReal_le_ofReal (hAll p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq (ENNReal.toReal_ofReal hB)

/-- The actual interval supremum is measurable and is controlled by
the one selected dyadic interval, exactly as used before (2.18). -/
theorem actualSup_dyadic_choice (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEn:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b ε:ℝ}(hab:a<b)(hε:0<ε)(hε2:ε<1/2):
    ∃code:Plane → ℕ,Measurable code ∧
      ∀z,let n:=(Nat.unpair (code z)).1
      let k:=(Nat.unpair (code z)).2
      let w:=dyadicWidth a b n
      let P:=physicalDyadicAmplitude φ h a b z n k
      let Cε:=2/(1-(1/2:ℝ)^ε)
      k<2^n ∧
      actualIntervalSup φ h a b z ≤ Cε*(b-a)^ε*P/w^ε ∧
      P ≤ (B/(2*Real.pi))*w^(1/2:ℝ) ∧
      (∀c d,a ≤ c → c ≤ d → d ≤ b → physicalIntervalAmplitude φ h z c d ≤ Cε*(d-c)^ε*P/w^ε) :=by
  obtain ⟨code,hm,hChoice⟩:=actual_physical_dyadic_maximum φ h hφ hh hLp hB hEn hab hε hε2
  refine ⟨code,hm,?_⟩
  intro z
  dsimp
  let n:=(Nat.unpair (code z)).1
  let k:=(Nat.unpair (code z)).2
  let w:=dyadicWidth a b n
  let P:=physicalDyadicAmplitude φ h a b z n k
  let Cε:=2/(1-(1/2:ℝ)^ε)
  have hw:0<w:=dyadicWidth_pos hab n
  have hP:0 ≤ P:=norm_nonneg _
  have hC:0<Cε:=div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hε))
  have hAll:∀c d,a ≤ c → c ≤ d → d ≤ b → physicalIntervalAmplitude φ h z c d ≤ Cε*(d-c)^ε*P/w^ε:=by
    intro c d hc hcd hd
    rcases hcd.eq_or_lt with rfl|hlt
    · unfold physicalIntervalAmplitude
      rw [Set.Ico_self, setIntegral_empty,norm_zero]
      positivity
    · have HH:=(hChoice z).2 c d hc hlt hd
      apply HH.trans_eq
      unfold Cε
      ring
  refine ⟨(hChoice z).1,?_,?_,hAll⟩
  · apply actualIntervalSup_le_of_all
    · positivity [hC,hP,hw]
    · intro c d hc hcd hd
      apply (hAll c d hc hcd hd).trans
      have hup:d-c ≤ b-a:=by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hcd) hup hε.le) hC.le) hP)
        (Real.rpow_nonneg hw.le _)
  · have H:=frequencyIntegral_L2 (physicalPhaseDensity_memLp φ h hφ hh hLp z)
      (div_nonneg hB (by positivity [Real.pi_pos])) (physicalPhaseDensity_energy φ h hB hEn z)
      (show a+(k:ℝ)*w ≤ a+((k:ℝ)+1)*w by linarith only [hw])
    rw [show (a+((k:ℝ)+1)*w)-(a+(k:ℝ)*w)=w by ring] at H
    exact H

/-- Literal smooth multiplier version of (2.13), retaining the true
frequency density and normalized physical interval supremum. -/
theorem actual_stieltjes_interval (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEn:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b:ℝ}(hab:a ≤ b)(z:Plane)(m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(hmb:m b=0):
    ‖∫ξ in a..b,m ξ*physicalPhaseDensity φ h z ξ‖  ≤ 
      4*actualIntervalSup φ h a b z*(∫ξ in a..b,‖deriv m ξ‖) :=by
  apply stieltjes_complex_bound hab ENNReal.toReal_nonneg _ m
    (physicalPhaseIntervalIntegrable φ h hφ hh hLp z a b) hm hmb
  intro x hx
  rw [intervalIntegral.integral_of_le hx.1,←integral_Ico_eq_integral_Ioc]
  exact actualIntervalSup_ge φ h hφ hh hLp hB hEn hab le_rfl hx.1 hx.2 z

end R532.CFJLZSelection
