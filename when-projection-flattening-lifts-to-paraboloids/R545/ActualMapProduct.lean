module

public import R543.ActualGroupedPrinciple

@[expose] public section

namespace R545.Actual

open MeasureTheory Set Metric R543.GroupedConvolution R543.Actual
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def mapSum {d n p:ℕ}(g:EVec p→EVec d)(z:Fin n→EVec p):EVec d :=∑i:Fin n,g (z i)

theorem mapSum_measurable {d n p:ℕ}(g:EVec p→EVec d)(hg:Measurable g):Measurable (mapSum (n:=n) g):=
  Finset.measurable_sum _ (fun i _=>hg.comp (measurable_pi_apply i))

theorem mapSum_cons {d n p:ℕ}(g:EVec p→EVec d)(x:EVec p)(z:Fin n→EVec p):
    mapSum g ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>EVec p) 0).symm (x,z))=
      g x+mapSum g z :=by
  unfold mapSum
  rw [Fin.sum_univ_succAbove _ (0:Fin (n+1))]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- The physical independent product pushforward is literally the
measure convolution power, including subprobabilities. -/
theorem mapSum_map_power {d p:ℕ}(μ:Measure (EVec p))[IsFiniteMeasure μ](g:EVec p→EVec d)(hg:Measurable g)(n:ℕ):
    (Measure.pi (fun _:Fin n=>μ)).map (mapSum g)=measurePower (μ.map g) n :=by
  induction n with
  | zero =>
    have h:mapSum (n:=0) g=fun _=>0:=by funext z;simp [mapSum]
    rw [h,Measure.map_const,Measure.pi_univ]
    simp [measurePower]
  | succ n ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>EVec p) 0
    let τ:=Measure.pi (fun _:Fin n=>μ)
    have hEq:Measure.map e.symm (μ.prod τ)=Measure.pi (fun _:Fin (n+1)=>μ):=
      ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm e).map_eq
    rw [←hEq,Measure.map_map (mapSum_measurable g hg) e.symm.measurable]
    have he:(mapSum g ∘ e.symm)=(fun p:EVec d×EVec d=>p.1+p.2) ∘ (fun p:EVec p×(Fin n→EVec p)=>(g p.1,mapSum g p.2)):=by
      funext p
      exact mapSum_cons g p.1 p.2
    have hp:Measurable (fun p:EVec p×(Fin n→EVec p)=>(g p.1,mapSum g p.2)):=
      (hg.comp measurable_fst).prodMk ((mapSum_measurable g hg).comp measurable_snd)
    rw [he,←Measure.map_map (by fun_prop) hp]
    have hh: (μ.prod τ).map (fun p:EVec p×(Fin n→EVec p)=>(g p.1,mapSum g p.2)) =
      (μ.map g).prod (τ.map (mapSum g)):=(Measure.map_prod_map μ τ hg (mapSum_measurable g hg)).symm
    rw [hh,show τ.map (mapSum g)=measurePower (μ.map g) n from ih,measurePower]
    exact Measure.conv_comm _ _

theorem mapProduct_supported {p:ℕ}{μ:Measure (EVec p)}[IsFiniteMeasure μ](S:Set (EVec p))(hS:MeasurableSet S)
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
end R545.Actual
