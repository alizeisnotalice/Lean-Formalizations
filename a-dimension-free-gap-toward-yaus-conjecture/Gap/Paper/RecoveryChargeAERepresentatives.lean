module
public import Gap.Recovery.RecoveryForwardBudgets
public import Gap.Paper.PositiveTraceWeak

@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace Classical

variable {n:ℕ}

/-- At a fixed smooth input, original central ratio control and bounded
positive common reference density imply the required physical L2 charge.
No extra pointwise bound on the signed charge. -/
theorem recovery_charge_ratio_memLp (hn:0<n){ρ g V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)(hg:Measurable g)
    {M:ℝ}(hM:0≤M)(hV:∀ᵐx∂weighted ρ,V x∈Icc 0 M)
    (hZero:∀ᵐx∂weighted ρ,V x=0→g x=0)
    (hRatio:Integrable (fun x=>g x^2/V x) (weighted ρ)):
    MemLp (ρ*g) 2 (round n):=by
  have hG:Integrable (fun x=>g x^2) (weighted ρ):=by
    apply (hRatio.const_mul M).mono' (hg.pow_const 2).aestronglyMeasurable
    filter_upwards [hV,hZero] with x hx hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases hx.1.eq_or_lt with h|h
    · simp [hz h.symm]
    · rw [←mul_div_assoc,le_div_iff₀ h]
      simpa only [mul_comm M] using mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (g x))
  have hP:Integrable (ρ*(fun x=>g x^2)) (round n):=integrable_densityTimes pair hG
  have hR:Integrable (fun x=>(ρ x*g x)^2) (round n):=by
    apply (hP.const_mul p.upper).mono' ((pair.1.continuous.measurable.mul hg).pow_const 2).aestronglyMeasurable
    filter_upwards [round_support n] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hp:0≤ρ x:=(pair.2.2.2 x hx).1.le
    have hU:=p.le_upper x hx
    change (ρ x*g x)^2≤p.upper*(ρ x*(g x)^2)
    rw [mul_pow,show p.upper*(ρ x*(g x)^2)=(p.upper*ρ x)*(g x)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by rw [pow_two];exact mul_le_mul_of_nonneg_right hU hp) (sq_nonneg _)
  exact (memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul hg).aestronglyMeasurable).mpr hR

/-- Exact AE-in-time completion of the original signed charge:
a single measurable good-time set, unchanged g at every space point
outside a null set of times. Off that set, the charge is zero. -/
theorem recovery_charge_good_times {ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
    (L:RecoveryGradientList n ι)(hn:0<n){A:Amb n→End n}
    (p:RoundDensityBounds L.ρ)(pair:SmoothPair L.ρ A)
    (g V:ι→ℝ→Amb n→ℝ)(hgm:∀i,Measurable (Function.uncurry (g i)))
    {D B M:ℝ}(hM:0≤M)(hForward:L.ForwardChargeData g V D B)
    (hV:∀i∈L.indices,∀ᵐt∂logTime L.T,∀ᵐx∂weighted L.ρ,V i t x∈Icc 0 M):
    ∃ E:ι→Set ℝ, (∀i,MeasurableSet (E i)) ∧
      (∀i∈L.indices,∀ᵐt∂logTime L.T,t∈E i) ∧
      let g' i t x:=if t∈E i then g i t x else 0
      (∀i,Measurable (Function.uncurry (g' i))) ∧
      (∀i t,MemLp (fun x=>L.ρ x*g' i t x) 2 (round n)) ∧
      (∀i∈L.indices,∀ᵐt∂logTime L.T,∀x,g' i t x=g i t x):=by
  classical
  have hAE(i:ι)(hi:i∈L.indices):∀ᵐt∂logTime L.T,
      MemLp (fun x=>L.ρ x*g i t x) 2 (round n):=by
    filter_upwards [hV i hi,hForward.charge i hi] with t hv ht
    exact recovery_charge_ratio_memLp hn p pair (Measurable.of_uncurry_left (hgm i)) hM hv ht.2.2.1 ht.2.2.2
  have hGood(i:ι)(hi:i∈L.indices):∃E:Set ℝ,MeasurableSet E ∧
      (∀ᵐt∂logTime L.T,t∈E)∧∀t∈E,MemLp (fun x=>L.ρ x*g i t x) 2 (round n):=by
    let S:={t:ℝ|¬MemLp (fun x=>L.ρ x*g i t x) 2 (round n)}
    have hNull:logTime L.T S=0:=ae_iff.mp (hAE i hi)
    obtain ⟨U,hSU,hUM,hUN⟩:=exists_measurable_superset_of_null hNull
    refine ⟨Uᶜ,hUM.compl,?_,?_⟩
    · rw [ae_iff]
      simpa only [mem_compl_iff,not_not,Set.setOf_mem_eq] using hUN
    · intro t ht
      by_contra h
      exact ht (hSU h)
  choose E hEM hEA hEP using hGood
  let E₀(i:ι):Set ℝ:=if hi:i∈L.indices then E i hi else ∅
  have hEe(i:ι)(hi:i∈L.indices):E₀ i=E i hi:=dif_pos hi
  refine ⟨E₀,?_,?_,?_⟩
  · intro i
    by_cases hi:i∈L.indices
    · rw [hEe i hi];exact hEM i hi
    · simp [E₀,hi]
  · intro i hi
    rw [hEe i hi];exact hEA i hi
  intro g'
  have hMeas(i:ι):Measurable (Function.uncurry (g' i)):=by
    have hB:MeasurableSet (E₀ i):=by
      by_cases hi:i∈L.indices
      · rw [hEe i hi];exact hEM i hi
      · simp [E₀,hi]
    change Measurable (fun q:ℝ×Amb n=>if q.1∈E₀ i then g i q.1 q.2 else 0)
    exact (hgm i).ite (measurable_fst hB) measurable_const
  refine ⟨hMeas,?_,?_⟩
  · intro i t
    by_cases ht:t∈E₀ i
    · have hi:i∈L.indices:=by by_contra h;simpa [E₀,h] using ht
      have ht₀:=ht
      rw [hEe i hi] at ht
      simpa only [g',ite_eq_left ht₀] using hEP i hi t ht
    · have he:(fun x=>L.ρ x*g' i t x)=fun _=>0:=by funext x;simp [g',ht]
      rw [he];exact MemLp.zero
  · intro i hi
    filter_upwards [hEA i hi] with t ht
    intro x
    change (if t∈E₀ i then g i t x else 0)=g i t x
    exact if_pos ((hEe i hi).symm ▸ ht)

end YauGap.Paper
