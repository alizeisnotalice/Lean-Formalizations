module
public import R532.ActualAnnularWeightedColor

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

/-- Actual integration of the broad/narrow/one-error pointwise
decomposition on countably many disjoint measurable cells. -/
theorem annular_weighted_receiver {ι:Type*}[Countable ι]
    (U V:ι→Set ℝ)(hU:∀i,MeasurableSet (U i))(hV:∀i,MeasurableSet (V i))
    (hVU:∀i,V i⊆U i)(hdis:Pairwise (Disjoint on U))
    (F N W:ℝ→ℝ)(B R:ι→ℝ→ℝ)
    (hF:IntegrableOn (fun u=>F u*W u) (⋃i,U i))
    (hN:IntegrableOn (fun u=>N u*W u) (⋃i,U i))
    (hW:Measurable W)(hW0:∀u,0≤W u)(Wmax k:ℝ)(hWmax:0≤Wmax)
    (hWB:∀u,W u≤Wmax)(hk:0≤k)
    (hR:∀i,IntegrableOn (R i) (U i))(hR0:∀i u,0≤R i u)
    (hRB:∀i,IntegrableOn (fun u=>B i u*W u) (V i))
    (hRS:Summable (fun i=>∫u in U i,R i u))
    (hBS:Summable (fun i=>∫u in V i,B i u*W u))
    (hP:∀i u,u∈U i→F u≤(V i).indicator (B i) u+N u+k*R i u):
    ∫u in ⋃i,U i,F u*W u≤
      (∑'i,∫u in V i,B i u*W u)+(∫u in ⋃i,U i,N u*W u)+k*Wmax*(∑'i,∫u in U i,R i u):=by
  have hSU(i:ι):U i⊆⋃i,U i:=subset_iUnion U i
  have hNS:=hasSum_integral_iUnion hU hdis hN
  have hFS:=hasSum_integral_iUnion hU hdis hF
  have hI(i:ι):IntegrableOn (fun u=>R i u*W u) (U i):=by
    apply ((hR i).const_mul Wmax).mono' ((hR i).aestronglyMeasurable.mul hW.aestronglyMeasurable)
    exact ae_of_all _ fun u=>by
      change ‖R i u*W u‖≤Wmax*R i u
      rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hR0 i u) (hW0 u))]
      change R i u*W u≤Wmax*R i u
      rw[mul_comm Wmax]
      exact mul_le_mul_of_nonneg_left (hWB u) (hR0 i u)
  have hIB(i:ι):IntegrableOn (fun u=>(V i).indicator (B i) u*W u) (U i):=by
    have he:(fun u=>(V i).indicator (B i) u*W u)=(V i).indicator (fun u=>B i u*W u):=by
      funext u
      by_cases h:u∈V i <;> simp[h]
    rw[he]
    exact ((integrable_indicator_iff (hV i)).mpr (hRB i)).integrableOn
  have hRI(i:ι):∫u in U i,R i u*W u≤Wmax*(∫u in U i,R i u):=by
    rw[←integral_const_mul]
    exact integral_mono_ae (hI i) ((hR i).const_mul _) (ae_of_all _ fun u=>by
      change R i u*W u≤Wmax*R i u
      rw[mul_comm Wmax];exact mul_le_mul_of_nonneg_left (hWB u) (hR0 i u))
  have hBI(i:ι):∫u in U i,(V i).indicator (B i) u*W u=∫u in V i,B i u*W u:=by
    have he:(fun u=>(V i).indicator (B i) u*W u)=(V i).indicator (fun u=>B i u*W u):=by
      funext u
      by_cases h:u∈V i <;> simp[h]
    rw[he,integral_indicator (hV i),Measure.restrict_restrict (hV i),inter_eq_left.mpr (hVU i)]
  have hCell(i:ι):∫u in U i,F u*W u≤
      (∫u in V i,B i u*W u)+(∫u in U i,N u*W u)+k*Wmax*(∫u in U i,R i u):=by
    have HI:=((hIB i).add (hN.mono_set (hSU i))).add ((hI i).const_mul k)
    have H:=setIntegral_mono_on (hF.mono_set (hSU i)) HI (hU i) (fun u hu=>by
      have H:=mul_le_mul_of_nonneg_right (hP i u hu) (hW0 u)
      dsimp
      linarith)
    change (∫u in U i,F u*W u)≤∫u in U i,((V i).indicator (B i) u*W u+N u*W u)+k*(R i u*W u) at H
    have he:(∫u in U i,((V i).indicator (B i) u*W u+N u*W u)+k*(R i u*W u))=
        (∫u in U i,(V i).indicator (B i) u*W u)+(∫u in U i,N u*W u)+k*(∫u in U i,R i u*W u):=by
      have H1:=integral_add ((hIB i).add (hN.mono_set (hSU i))) ((hI i).const_mul k)
      have H2:=integral_add (hIB i) (hN.mono_set (hSU i))
      change (∫u in U i,((V i).indicator (B i) u*W u+N u*W u)+k*(R i u*W u))=
        (∫u in U i,(V i).indicator (B i) u*W u+N u*W u)+∫u in U i,k*(R i u*W u) at H1
      change (∫u in U i,(V i).indicator (B i) u*W u+N u*W u)=
        (∫u in U i,(V i).indicator (B i) u*W u)+(∫u in U i,N u*W u) at H2
      rw[H1,H2,integral_const_mul]
    rw[he,hBI] at H
    exact H.trans (by nlinarith[mul_le_mul_of_nonneg_left (hRI i) hk])
  have hRHS:Summable (fun i=>(∫u in V i,B i u*W u)+(∫u in U i,N u*W u)+k*Wmax*(∫u in U i,R i u)):=
    (hBS.add hNS.summable).add (hRS.mul_left _)
  have H:=hFS.summable.tsum_le_tsum hCell hRHS
  rw[hFS.tsum_eq,(hBS.add hNS.summable).tsum_add (hRS.mul_left _),hBS.tsum_add hNS.summable,hNS.tsum_eq,tsum_mul_left] at H
  exact H
end
end R532
