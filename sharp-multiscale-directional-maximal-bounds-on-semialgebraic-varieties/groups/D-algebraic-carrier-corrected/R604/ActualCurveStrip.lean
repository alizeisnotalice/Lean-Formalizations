module
public import R604.ActualLowerArbitraryN
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
noncomputable section

def curveStrip (a b d c:ℝ):Set (Ambient 2):=
  {x|a<x 0 ∧ x 0<b ∧ |x (Fin.succ (0:Fin 1))-c*x 0|<d*x 0}

theorem curveStrip_measurable (a b d c:ℝ):MeasurableSet (curveStrip a b d c):=by
  have he:curveStrip a b d c={x:Ambient 2|a<x 0}∩{x:Ambient 2|x 0<b}∩
      {x:Ambient 2| |x (Fin.succ (0:Fin 1))-c*x 0|<d*x 0}:=by ext x;simp [curveStrip,and_assoc]
  rw [he]
  exact ((measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_const)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

/-- Exact variable-width strip integration, by actual product Haar Fubini. -/
theorem curveStrip_lintegral {a b d c:ℝ} (ha:0≤a) (hd:0<d)
    {w:ℝ→ℝ≥0∞} (hw:Measurable w):
    (∫⁻x in curveStrip a b d c,w (x 0) ∂volume)=
      ∫⁻s in Ioo a b,w s*ENNReal.ofReal (2*d*s) ∂volume := by
  let E:=curveStrip a b d c
  let e:=axisSliceEquiv 1
  have hE:MeasurableSet E:=curveStrip_measurable _ _ _ _
  rw [←lintegral_indicator hE]
  rw [←(axisSliceEquiv_measurePreserving 1).lintegral_comp_emb e.measurableEmbedding]
  change ∫⁻p, (E.indicator (fun x=>w (x 0))) (e p) ∂((volume:Measure ℝ).prod (volume:Measure (Fin 1→ℝ)))=_
  have hMeas:Measurable (fun p:ℝ×(Fin 1→ℝ)=>(E.indicator (fun x=>w (x 0))) (e p)):=
    ((hw.comp (by fun_prop)).indicator hE).comp e.measurable
  rw [lintegral_prod _ hMeas.aemeasurable,←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs:s∈Ioo a b
  · rw [indicator_of_mem hs]
    have hs0:0<s:=ha.trans_lt hs.1
    let B:Set (Fin 1→ℝ):=Set.pi univ (fun _:Fin 1=>Ioo (c*s-d*s) (c*s+d*s))
    have hB:MeasurableSet B:=MeasurableSet.pi countable_univ (fun _ _=>measurableSet_Ioo)
    have hEq:∀z:Fin 1→ℝ,e (s,z)∈E ↔ z∈B:=by
      intro z
      simp only [E,curveStrip,mem_setOf_eq,e,axisSliceEquiv_zero,axisSliceEquiv_succ,Set.mem_pi,mem_univ,true_implies,mem_Ioo]
      rw [and_iff_right hs.1,and_iff_right hs.2]
      constructor
      · intro h i _
        have i0:i=0:=Subsingleton.elim _ _
        subst i
        have H:=abs_lt.mp h
        change c*s-d*s<z 0 ∧ z 0<c*s+d*s
        constructor <;> linarith [H.1,H.2]
      · intro h
        have Hz:z 0∈Ioo (c*s-d*s) (c*s+d*s):=h 0 (mem_univ _)
        exact abs_lt.mpr ⟨by linarith [Hz.1],by linarith [Hz.2]⟩
    have heq:(fun z=>(E.indicator (fun x=>w (x 0))) (e (s,z)))=B.indicator (fun _=>w s):=by
      funext z
      by_cases hz:z∈B
      · rw [indicator_of_mem ((hEq z).mpr hz),indicator_of_mem hz]
        rw [show e (s,z) 0=s from axisSliceEquiv_zero _ _ _]
      · rw [indicator_of_notMem (fun H=>hz ((hEq z).mp H)),indicator_of_notMem hz]
    rw [heq,lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]
    change w s*(Measure.pi fun _:Fin 1=>(volume:Measure ℝ)) B=_
    rw [Measure.pi_pi]
    simp [Real.volume_Ioo,show c*s+d*s-(c*s-d*s)=2*d*s by ring]
  · rw [indicator_of_notMem hs]
    have hEq:∀z:Fin 1→ℝ,e (s,z)∉E:=by
      intro z H
      apply hs
      exact ⟨by simpa [E,curveStrip,e,axisSliceEquiv_zero] using H.1,
        by simpa [E,curveStrip,e,axisSliceEquiv_zero] using H.2.1⟩
    simp_rw [indicator_of_notMem (hEq _)]
    simp

theorem curveStrip_disjoint {m:ℕ} (hm:0<m) {a b d:ℝ} (ha:0≤a) (hd:0<d)
    (hsmall:2*d≤1/(m:ℝ)):
    Pairwise (fun q q':Fin 1→Fin m=>Disjoint (curveStrip a b d (gridSlope q 0))
      (curveStrip a b d (gridSlope q' 0))) :=by
  intro q q' h
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i,hi⟩:=gridSlope_separated hm h
  have hi0:i=0:=Subsingleton.elim _ _
  subst i
  have hs:0<x 0:=ha.trans_lt hx.1
  have hA:=hx.2.2
  have hB:=hx'.2.2
  have H:=abs_sub (x (Fin.succ (0:Fin 1))-gridSlope q' 0*x 0)
      (x (Fin.succ (0:Fin 1))-gridSlope q 0*x 0)
  rw [show x (Fin.succ (0:Fin 1))-gridSlope q' 0*x 0-
      (x (Fin.succ (0:Fin 1))-gridSlope q 0*x 0)=(gridSlope q 0-gridSlope q' 0)*x 0 by ring,
      abs_mul,abs_of_pos hs] at H
  have hC:=mul_le_mul_of_nonneg_right (hsmall.trans hi) hs.le
  nlinarith

theorem curveStrips_lintegral {m:ℕ} (hm:0<m) {a b d:ℝ} (ha:0≤a) (hd:0<d)
    (hsmall:2*d≤1/(m:ℝ)) (G:Finset (Fin 1→Fin m)) {w:ℝ→ℝ≥0∞} (hw:Measurable w):
    (∫⁻x in ⋃q∈G,curveStrip a b d (gridSlope q 0),w (x 0) ∂volume)=
      (G.card:ℝ≥0∞)*(∫⁻s in Ioo a b,w s*ENNReal.ofReal (2*d*s) ∂volume):=by
  rw [lintegral_biUnion_finset (fun _ _ _ _ h=>curveStrip_disjoint hm ha hd hsmall h) (fun q _=>curveStrip_measurable _ _ _ _)]
  simp_rw [curveStrip_lintegral ha hd hw]
  rw [Finset.sum_const,nsmul_eq_mul]

end
end R604
