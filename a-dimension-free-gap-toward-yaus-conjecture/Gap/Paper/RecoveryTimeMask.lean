module
public import Gap.Paper.RecoveryChargeAERepresentatives
public import Gap.Recovery.IntegrableRowChargeRecovery
public import Gap.Recovery.VolumeHOneClosed

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology Classical

variable {n:ℕ}{ι:Type*} 

def recoveryTimeMask {V:Type*}[Zero V](E:ι→Set ℝ)(g:ι→ℝ→Amb n→V):ι→ℝ→Amb n→V:=
  fun i t x=>if t∈E i then g i t x else 0

theorem recoveryTimeMask_eq {V:Type*}[Zero V](E:ι→Set ℝ)(g:ι→ℝ→Amb n→V)
    (i:ι){t:ℝ}(ht:t∈E i):recoveryTimeMask E g i t=g i t:=by
  funext x;simp [recoveryTimeMask,ht]

theorem recoveryTimeMask_zero {V:Type*}[Zero V](E:ι→Set ℝ)(g:ι→ℝ→Amb n→V)
    (i:ι){t:ℝ}(ht:t∉E i):recoveryTimeMask E g i t=(fun _=>0):=by
  funext x;simp [recoveryTimeMask,ht]

theorem recoveryTimeMask_measurable {V:Type*}[Zero V][MeasurableSpace V]
    (E:ι→Set ℝ)(hE:∀i,MeasurableSet (E i))(g:ι→ℝ→Amb n→V)
    (hg:∀i,Measurable (Function.uncurry (g i)))(i:ι):
    Measurable (Function.uncurry (recoveryTimeMask E g i)):=by
  change Measurable (fun q:ℝ×Amb n=>if q.1∈E i then g i q.1 q.2 else 0)
  exact (hg i).ite (measurable_fst (hE i)) measurable_const

theorem recoveryTimeMask_volume {ψ:ι→ℝ→Amb n→ℝ}{dψ:ι→ℝ→Amb n→Amb n}
    (E:ι→Set ℝ)(h:∀i t,t∈E i→VolumeHOne (ψ i t) (dψ i t))(i:ι)(t:ℝ):
    VolumeHOne (recoveryTimeMask E ψ i t) (recoveryTimeMask E dψ i t):=by
  by_cases ht:t∈E i
  · rw [recoveryTimeMask_eq E ψ i ht,recoveryTimeMask_eq E dψ i ht]
    exact h i t ht
  · rw [recoveryTimeMask_zero E ψ i ht,recoveryTimeMask_zero E dψ i ht]
    refine ⟨MemLp.zero,MemLp.zero,(fun _ _=>0),(fun _=>contDiff_const),?_,?_⟩
    · simpa using tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop)
    · simp [gradS]

theorem recoveryTimeMask_memLp (L:RecoveryGradientList n ι)
    {g:ι→ℝ→Amb n→ℝ}(E:ι→Set ℝ)
    (h:∀i t,t∈E i→MemLp (fun x=>L.ρ x*g i t x) 2 (round n))(i:ι)(t:ℝ):
    MemLp (fun x=>L.ρ x*recoveryTimeMask E g i t x) 2 (round n):=by
  by_cases ht:t∈E i
  · rw [recoveryTimeMask_eq E g i ht];exact h i t ht
  · simp only [recoveryTimeMask_zero E g i ht,mul_zero];exact MemLp.zero

theorem recovery_good_time_sets (L:RecoveryGradientList n ι)(P:ι→ℝ→Prop)
    (h:∀i∈L.indices,∀ᵐt∂logTime L.T,P i t):
    ∃E:ι→Set ℝ,(∀i,MeasurableSet (E i))∧
      (∀i∈L.indices,∀ᵐt∂logTime L.T,t∈E i)∧∀i t,t∈E i→P i t:=by
  classical
  have hGood(i:ι)(hi:i∈L.indices):∃E:Set ℝ,MeasurableSet E ∧
      (∀ᵐt∂logTime L.T,t∈E)∧∀t∈E,P i t:=by
    let S:={t:ℝ|¬P i t}
    have hNull:logTime L.T S=0:=ae_iff.mp (h i hi)
    obtain ⟨U,hSU,hUM,hUN⟩:=exists_measurable_superset_of_null hNull
    refine ⟨Uᶜ,hUM.compl,?_,?_⟩
    · rw [ae_iff]
      simpa only [mem_compl_iff,not_not,Set.setOf_mem_eq] using hUN
    · intro t ht
      by_contra he
      exact ht (hSU he)
  choose E hEM hEA hEP using hGood
  let E₀ (i:ι):Set ℝ:=if hi:i∈L.indices then E i hi else ∅
  refine ⟨E₀,?_,?_,?_⟩
  · intro i
    by_cases hi:i∈L.indices
    · simpa [E₀,hi] using hEM i hi
    · simp [E₀,hi]
  · intro i hi
    simpa [E₀,hi] using hEA i hi
  · intro i t ht
    by_cases hi:i∈L.indices
    · exact hEP i hi t (by simpa [E₀,hi] using ht)
    · simp [E₀,hi] at ht

end YauGap.Recovery
