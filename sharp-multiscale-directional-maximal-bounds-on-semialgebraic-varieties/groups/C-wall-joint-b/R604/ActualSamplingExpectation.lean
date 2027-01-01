module
public import R604.ActualSamplingMinProbability

@[expose] public section
namespace R604
open Set MeasureTheory Filter Function
open scoped ENNReal
noncomputable section

def sampleFreshStrict {Ω:Type*} {r:ℕ} (d:Ω→ℝ) (R:Fin r→Ω):Set Ω:=
  {x|∀i:Fin r,d x<d (R i)}

theorem actual_sample_fresh_expectation {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {r:ℕ} {d:Ω→ℝ} (hd:Measurable d):
    (∫⁻R:Fin r→Ω,μ (sampleFreshStrict d R) ∂Measure.pi (fun _=>μ))≤((r+1:ℕ):ℝ≥0∞)⁻¹:=by
  let e:Ω×(Fin r→Ω)≃ᵐ(Fin (r+1)→Ω):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (r+1)=>Ω) 0).symm
  let ν:Measure (Fin r→Ω):=Measure.pi (fun _=>μ)
  let ν':Measure (Fin (r+1)→Ω):=Measure.pi (fun _=>μ)
  have he:MeasurePreserving e (μ.prod ν) ν':=
    (measurePreserving_piFinSuccAbove (fun _:Fin (r+1)=>μ) 0).symm _
  have h0:∀p:Ω×(Fin r→Ω),e p 0=p.1:=by intro p;simp [e]
  have hS:∀p:Ω×(Fin r→Ω),∀i:Fin r,e p i.succ=p.2 i:=by
    intro p i
    have H:(0:Fin (r+1)).succAbove i=i.succ:=congrFun Fin.succAbove_zero i
    rw [←H]
    simp [e]
  let S:Set (Ω×(Fin r→Ω)):={p|p.1∈sampleFreshStrict d p.2}
  have hPre:e ⁻¹' uniqueSampleMin d (0:Fin (r+1))=S:=by
    ext p
    change e p∈uniqueSampleMin d 0 ↔ p.1∈sampleFreshStrict d p.2
    constructor
    · intro hp i
      have H:=hp i.succ (Fin.succ_ne_zero _)
      simpa [h0,hS] using H
    · intro hp i hi
      obtain ⟨j,rfl⟩:=Fin.exists_succ_eq_of_ne_zero hi
      simpa [h0,hS] using hp j
  have hm:MeasurableSet S:=hPre ▸ (uniqueSampleMin_measurable hd 0).preimage he.measurable
  have H:=congrArg (fun ν:Measure (Fin (r+1)→Ω)=>ν (uniqueSampleMin d (0:Fin (r+1)))) he.map_eq
  rw [Measure.map_apply he.measurable (uniqueSampleMin_measurable hd 0),hPre,Measure.prod_apply_symm hm] at H
  have hEq:(∫⁻R:Fin r→Ω,μ (sampleFreshStrict d R)∂ν)=ν' (uniqueSampleMin d (0:Fin (r+1))):=H
  exact hEq.trans_le (actual_unique_sample_min_probability μ hd 0)

end
end R604
