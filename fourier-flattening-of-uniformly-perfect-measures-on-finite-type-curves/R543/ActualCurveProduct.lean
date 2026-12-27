module

public import R543.ActualTransverseMeasure
public import R543.ActualPerturbedProduct

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def curveSum {d n:ℕ}(g:ℝ→EVec d)(z:Fin n→ℝ):EVec d :=∑i:Fin n,g (z i)

theorem curveSum_measurable {d n:ℕ}(g:ℝ→EVec d)(hg:Measurable g):Measurable (curveSum (n:=n) g):=
  Finset.measurable_sum _ (fun i _=>hg.comp (measurable_pi_apply i))

theorem curveSum_cons {d n:ℕ}(g:ℝ→EVec d)(x:ℝ)(z:Fin n→ℝ):
    curveSum g ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm (x,z))=
      g x+curveSum g z :=by
  unfold curveSum
  rw [Fin.sum_univ_succAbove _ (0:Fin (n+1))]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- The physical independent product pushforward is literally the
measure convolution power, including subprobabilities. -/
theorem curveSum_map_power {d:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](g:ℝ→EVec d)(hg:Measurable g)(n:ℕ):
    (Measure.pi (fun _:Fin n=>μ)).map (curveSum g)=measurePower (μ.map g) n :=by
  induction n with
  | zero =>
    have h:curveSum (n:=0) g=fun _=>0:=by funext z;simp [curveSum]
    rw [h,Measure.map_const,Measure.pi_univ]
    simp [measurePower]
  | succ n ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
    let τ:=Measure.pi (fun _:Fin n=>μ)
    have hEq:Measure.map e.symm (μ.prod τ)=Measure.pi (fun _:Fin (n+1)=>μ):=
      ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm e).map_eq
    rw [←hEq,Measure.map_map (curveSum_measurable g hg) e.symm.measurable]
    have he:(curveSum g ∘ e.symm)=(fun p:EVec d×EVec d=>p.1+p.2) ∘ (fun p:ℝ×(Fin n→ℝ)=>(g p.1,curveSum g p.2)):=by
      funext p
      exact curveSum_cons g p.1 p.2
    have hp:Measurable (fun p:ℝ×(Fin n→ℝ)=>(g p.1,curveSum g p.2)):=
      (hg.comp measurable_fst).prodMk ((curveSum_measurable g hg).comp measurable_snd)
    rw [he,←Measure.map_map (by fun_prop) hp]
    have hh: (μ.prod τ).map (fun p:ℝ×(Fin n→ℝ)=>(g p.1,curveSum g p.2)) =
      (μ.map g).prod (τ.map (curveSum g)):=(Measure.map_prod_map μ τ hg (curveSum_measurable g hg)).symm
    rw [hh,show τ.map (curveSum g)=measurePower (μ.map g) n from ih,measurePower]
    exact Measure.conv_comm _ _

theorem productMeasure_mono {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ ν:Measure X}{ρ τ:Measure Y}[IsFiniteMeasure ρ][IsFiniteMeasure τ](h:μ≤ν)(h':ρ≤τ):
    μ.prod ρ≤ν.prod τ :=by
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.prod_apply hs,Measure.prod_apply hs]
  exact lintegral_mono' h (fun x=>h' _)

theorem repeatedPi_mono {μ ν:Measure ℝ}[IsFiniteMeasure μ][IsFiniteMeasure ν](h:μ≤ν)(n:ℕ):
    Measure.pi (fun _:Fin n=>μ)≤Measure.pi (fun _:Fin n=>ν) :=by
  induction n with
  | zero =>
    have hμ:Measure.pi (fun _:Fin 0=>μ) univ=1:=by rw [Measure.pi_univ];simp
    have hν:Measure.pi (fun _:Fin 0=>ν) univ=1:=by rw [Measure.pi_univ];simp
    haveI:Subsingleton (Fin 0→ℝ):=inferInstance
    apply Measure.le_iff.mpr
    intro S hS
    by_cases hN:S.Nonempty
    · obtain ⟨x,hx⟩:=hN
      have he:S=univ:=eq_univ_of_forall fun y=>Subsingleton.elim y x ▸ hx
      rw [he,hμ,hν]
    · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty,measure_empty]
  | succ n ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
    have hμ:Measure.map e.symm (μ.prod (Measure.pi (fun _:Fin n=>μ)))=Measure.pi (fun _:Fin (n+1)=>μ):=
      ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm e).map_eq
    have hν:Measure.map e.symm (ν.prod (Measure.pi (fun _:Fin n=>ν)))=Measure.pi (fun _:Fin (n+1)=>ν):=
      ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>ν) 0).symm e).map_eq
    rw [←hμ,←hν]
    exact Measure.map_mono (productMeasure_mono h ih) e.symm.measurable

theorem repeatedPi_supported {μ:Measure ℝ}[IsFiniteMeasure μ](S:Set ℝ)(hS:MeasurableSet S)
    (hs:μ Sᶜ=0)(n:ℕ):
    (Measure.pi (fun _:Fin n=>μ)) {z|∀i,z i∈S}ᶜ=0 :=by
  have hme:MeasurableSet (Set.univ.pi (fun _:Fin n=>S)):=MeasurableSet.univ_pi (fun _=>hS)
  have he:μ S=μ univ:=by rw [←measure_add_measure_compl hS,hs,add_zero]
  have hEq:(Measure.pi (fun _:Fin n=>μ)) (Set.univ.pi fun _:Fin n=>S)=
      (Measure.pi (fun _:Fin n=>μ)) univ :=by
    rw [Measure.pi_pi,Measure.pi_univ,he]
  have hh:=measure_add_measure_compl (μ:=Measure.pi (fun _:Fin n=>μ)) hme
  rw [hEq] at hh
  have hzero := (ENNReal.add_right_inj (measure_ne_top _ _)).mp (hh.trans (add_zero _).symm)
  have he':Set.univ.pi (fun _:Fin n=>S)={z|∀i,z i∈S}:=by ext z;simp
  rwa [he'] at hzero

end
end R543.Actual
