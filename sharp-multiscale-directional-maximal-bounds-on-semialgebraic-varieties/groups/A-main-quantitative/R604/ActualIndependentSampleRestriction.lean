module
public import R604.ActualDyadicDifferenceMajorant

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Restriction to any injectively selected finite indexed coordinates
of an independent probability sample remains a genuine independent
product, with no replacement or repeated coordinate. -/
theorem measurePreserving_injective_sample {ι κ Ω:Type*}[Fintype ι][Fintype κ][MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ](e:ι→κ)(he:Function.Injective e):
    MeasurePreserving (fun x:κ→Ω=>fun i=>x (e i))
      (Measure.pi (fun _:κ=>μ)) (Measure.pi (fun _:ι=>μ)):=by
  have hm:Measurable (fun x:κ→Ω=>fun i=>x (e i)):=Measurable.of_eval (fun i=>measurable_pi_apply (e i))
  refine ⟨hm,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  let T:κ→Set Ω:=fun k=>if h:∃i,e i=k then S (Classical.choose h) else Set.univ
  have hT:∀i,T (e i)=S i:=by
    intro i
    have h:∃j,e j=e i:=⟨i,rfl⟩
    unfold T
    rw [dif_pos h,he (Classical.choose_spec h)]
  have hOut:∀k∉(Finset.univ:Finset ι).image e,T k=Set.univ:=by
    intro k hk
    unfold T
    rw [dif_neg]
    rintro ⟨i,hi⟩
    exact hk (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have hPre:(fun x:κ→Ω=>fun i=>x (e i)) ⁻¹' (Set.univ.pi S)=Set.univ.pi T:=by
    ext x
    simp only [mem_preimage,mem_univ_pi]
    constructor
    · intro H k
      by_cases h:∃i,e i=k
      · obtain ⟨i,rfl⟩:=h
        rw [hT];exact H i
      · rw [show T k=Set.univ from dif_neg h];exact Set.mem_univ _
    · intro H i
      simpa only [hT] using H (e i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),hPre,Measure.pi_pi]
  calc
    _=∏k∈(Finset.univ:Finset ι).image e,μ (T k):=by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro k _ hk
      rw [hOut k hk,measure_univ]
    _=∏i:ι,μ (T (e i)):=by rw [Finset.prod_image (fun i _ j _ hij=>he hij)]
    _=_:=by simp_rw [hT]

def samplePrefix {Ω:Type*}{N r:ℕ}(h:r≤N)(x:Fin N→Ω):Fin r→Ω:=
  fun i=>x ⟨i.val,i.isLt.trans_le h⟩

theorem measurePreserving_samplePrefix {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {N r:ℕ}(h:r≤N):
    MeasurePreserving (samplePrefix h) (Measure.pi (fun _:Fin N=>μ)) (Measure.pi (fun _:Fin r=>μ)):=
  measurePreserving_injective_sample μ (fun i:Fin r=>(⟨i.val,i.isLt.trans_le h⟩:Fin N)) (fun _ _ h=>Fin.ext (congrArg (fun i:Fin N=>i.val) h))

def samplePair {Ω:Type*}{N r:ℕ}(h:r+r≤N)(x:Fin N→Ω):
    (Fin r→Ω)×(Fin r→Ω):=
  (fun i=>x ⟨i.val,by have := i.isLt;omega⟩,fun i=>x ⟨r+i.val,by have := i.isLt;omega⟩)

theorem measurePreserving_samplePair {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {N r:ℕ}(h:r+r≤N):
    MeasurePreserving (samplePair h) (Measure.pi (fun _:Fin N=>μ))
      ((Measure.pi (fun _:Fin r=>μ)).prod (Measure.pi (fun _:Fin r=>μ))) :=by
  let e:Fin r⊕Fin r→Fin N:=fun i=>⟨(finSumFinEquiv i).val,(finSumFinEquiv i).isLt.trans_le h⟩
  have he:Function.Injective e:=by
    intro i j hij
    apply finSumFinEquiv.injective
    exact Fin.ext (congrArg (fun k:Fin N=>k.val) hij)
  have H:=measurePreserving_injective_sample μ e he
  have H':=measurePreserving_sumPiEquivProdPi (fun _:Fin r⊕Fin r=>μ)
  convert H'.comp H using 1
  funext x
  ext j <;> rfl

end
end R604
