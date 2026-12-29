module
public import R532.Gliding.RecurrenceFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem glideJitterRpow_measurable (β:ℝ):Measurable (fun x:ℝ=>|x| ^(-β)):=by
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  apply continuous_abs.continuousOn.rpow_const
  intro x hx;exact Or.inl (abs_ne_zero.mpr hx)

theorem glideCellTest_joint_measurable (β:ℝ)(m:ℕ)(n:ℤ)(U:ℝ):
    Measurable (fun p:(ℤ→ℝ)×ℝ=>glideCellTest β m n p.2 U p.1):=by
  unfold glideCellTest glideJitterRandomTest glideJitterRealTest glideJitterPhase
  apply Finset.measurable_fun_prod
  intro i hi
  apply glideRecurrenceTest_smooth.continuous.measurable.comp
  refine measurable_const.mul ?_
  apply (glideJitterRpow_measurable β).comp
  exact (measurable_snd.sub measurable_const).sub ((measurable_pi_apply i.val).comp measurable_fst)

def glideCellBadYs (β:ℝ)(m:ℕ)(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ)(z:ℤ→ℝ):Set ℝ:=
  {y∈Set.Icc (1/4:ℝ) (3/4)|z∈glideCellBad β m n y T U}

def glideCellBadJoint (β:ℝ)(m:ℕ)(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ):Set ((ℤ→ℝ)×ℝ):=
  {p|p.2∈glideCellBadYs β m n T U p.1}

theorem glideCellBadJoint_measurable (β:ℝ)(m:ℕ)(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ):
    MeasurableSet (glideCellBadJoint β m n T U):=by
  have he:glideCellBadJoint β m n T U=
      Prod.snd ⁻¹' Set.Icc (1/4:ℝ) (3/4) ∩ ⋂t:T,{p|glideCellTest β m n p.2 (U t) p.1=0}:=by
    ext p;simp [glideCellBadJoint,glideCellBadYs,glideCellBad]
  rw [he]
  exact (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.iInter (fun t=>(measurableSet_singleton (0:ℝ)).preimage (glideCellTest_joint_measurable β m n _)))

theorem glideCellBadYs_measurable (β:ℝ)(m:ℕ)(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ)(z:ℤ→ℝ):
    MeasurableSet (glideCellBadYs β m n T U z):=
  measurable_prodMk_left (glideCellBadJoint_measurable β m n T U)

theorem glideCellBadYs_measure_measurable (β:ℝ)(m:ℕ)(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ):
    Measurable (fun z=>volume (glideCellBadYs β m n T U z)):=
  measurable_measure_prodMk_left (glideCellBadJoint_measurable β m n T U)

theorem glideCellBadYs_mean {β:ℝ}{m:ℕ}(n:ℤ)(T:Finset ℚ)(U:ℚ→ℝ){ε:ℝ}(hε:0≤ε)
    (hProb:∀y∈Set.Icc (1/4:ℝ) (3/4),(glideGlobalJitterLaw (glideCellBad β m n y T U)).toReal≤ε):
    (∫⁻ z,volume (glideCellBadYs β m n T U z)∂glideGlobalJitterLaw)≤ENNReal.ofReal (ε/2):=by
  let B:=glideCellBadJoint β m n T U
  have hBM:MeasurableSet B:=glideCellBadJoint_measurable β m n T U
  have hE:(∫⁻ z,volume (glideCellBadYs β m n T U z)∂glideGlobalJitterLaw)=
      (∫⁻ y,glideGlobalJitterLaw ((fun z=>(z,y)) ⁻¹' B)∂volume):=by
    change (∫⁻ z,volume ((fun y=>(z,y)) ⁻¹' B)∂glideGlobalJitterLaw)=_
    rw [← Measure.prod_apply hBM,Measure.prod_apply_symm hBM]
  rw [hE]
  have hB:∀y,glideGlobalJitterLaw ((fun z=>(z,y)) ⁻¹' B)≤
      (Set.Icc (1/4:ℝ) (3/4)).indicator (fun _=>ENNReal.ofReal ε) y:=by
    intro y
    by_cases hy:y∈Set.Icc (1/4:ℝ) (3/4)
    · rw [indicator_of_mem hy]
      have he:((fun z=>(z,y)) ⁻¹' B)=glideCellBad β m n y T U:=by
        ext z
        change (y∈Set.Icc (1/4:ℝ) (3/4) ∧ z∈glideCellBad β m n y T U) ↔ _
        rw [and_iff_right hy]
      rw [he]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).mpr (hProb y hy)
    · rw [indicator_of_notMem hy]
      have he:((fun z=>(z,y)) ⁻¹' B)=∅:=by
        ext z
        change (y∈Set.Icc (1/4:ℝ) (3/4) ∧ z∈glideCellBad β m n y T U) ↔ z∈∅
        simp only [hy,false_and,Set.mem_empty_iff_false]
      simp [he]
  calc
    _ ≤ ∫⁻ y,(Set.Icc (1/4:ℝ) (3/4)).indicator (fun _=>ENNReal.ofReal ε) y∂volume:=lintegral_mono hB
    _ = _:=by rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,show (3/4:ℝ)-1/4=1/2 by norm_num,← ENNReal.ofReal_mul hε];congr 1;ring

/-- Fubini selects one actual realization for all desired cells, retaining
the same common finite rational times. The total unsuccessful half-cell
length in y coordinates is as small a fraction of the cell count as desired. -/
theorem glideCell_select_jitter {β:ℝ}{m:ℕ}(T:Finset ℚ)(U:ℚ→ℝ)
    (C:Finset ℤ){ε:ℝ}(hε:0<ε)
    (hProb:∀n∈C,∀y∈Set.Icc (1/4:ℝ) (3/4),
      (glideGlobalJitterLaw (glideCellBad β m n y T U)).toReal≤ε):
    ∃z:ℤ→ℝ,(∀i,z i∈glideJitterInterval) ∧
      (∑n∈C,volume (glideCellBadYs β m n T U z))≤ENNReal.ofReal ε*(C.card:ℝ≥0∞):=by
  by_cases hC:C.Nonempty
  · let F: (ℤ→ℝ)→ℝ≥0∞:=fun z=>∑n∈C,volume (glideCellBadYs β m n T U z)
    let K:ℝ≥0∞:=ENNReal.ofReal ε*(C.card:ℝ≥0∞)
    have hMean:∫⁻ z,F z∂glideGlobalJitterLaw ≤ ENNReal.ofReal (ε/2)*(C.card:ℝ≥0∞):=by
      unfold F
      rw [lintegral_finsetSum C (fun n _=>glideCellBadYs_measure_measurable β m n T U)]
      calc
        _ ≤ ∑_n∈C,ENNReal.ofReal (ε/2):=Finset.sum_le_sum (fun n hn=>glideCellBadYs_mean n T U hε.le (hProb n hn))
        _ = _:=by simp [nsmul_eq_mul,mul_comm]
    have hStrict:ENNReal.ofReal (ε/2)*(C.card:ℝ≥0∞)<K:=by
      unfold K
      rw [mul_comm, mul_comm (ENNReal.ofReal ε)]
      exact ENNReal.mul_lt_mul_right (a:=(C.card:ℝ≥0∞)) (by exact_mod_cast hC.card_pos.ne') (by simp) ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))
    have H:∃z,(∀i,z i∈glideJitterInterval)∧F z≤K:=by
      by_contra! h
      have hAE:∀ᵐ z∂glideGlobalJitterLaw,K≤F z:=glideGlobalJitterLaw_ae.mono (fun z hz=>(h z hz).le)
      have hI:K≤∫⁻ z,F z∂glideGlobalJitterLaw:=by
        have H:=lintegral_mono_ae hAE
        simpa using H
      exact (not_le_of_gt hStrict) (hI.trans hMean)
    exact H
  · have he:C=∅:=not_nonempty_iff_eq_empty.mp hC
    exact ⟨fun _=>0,fun _=>⟨by norm_num,by norm_num⟩,by simp [he]⟩

end
end R532
