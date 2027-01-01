module
public import R604.ActualJointKernelUniform

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

theorem linePositiveBox_neg_radius {n:ℕ} (v:Ambient n) (r:ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g) (x:Ambient n):
    linePositiveBox v (-r) g x=linePositiveBox v r g x:=by
  unfold linePositiveBox
  congr 1
  rw [←lintegral_indicator measurableSet_Icc,←lintegral_indicator measurableSet_Icc]
  let F:ℝ→ℝ≥0∞:=fun t=>(Icc (-1:ℝ) 1).indicator (fun t=>g (x-(r*t) • v)) t
  have hF:Measurable F:=(hg.comp (by fun_prop)).indicator measurableSet_Icc
  calc
    _=∫⁻t,F (-t)∂volume:=by
      apply lintegral_congr
      intro t
      have ht:t∈Icc (-1:ℝ) 1 ↔ -t∈Icc (-1:ℝ) 1:=by
        simp only [mem_Icc];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      by_cases h:t∈Icc (-1:ℝ) 1
      · rw [indicator_of_mem h,show F (-t)=g (x-(r*(-t)) • v) by exact indicator_of_mem (ht.mp h) _]
        rw [neg_mul,mul_neg]
      · rw [indicator_of_notMem h,show F (-t)=0 by exact indicator_of_notMem (fun H=>h (ht.mpr H)) _]
    _=∫⁻t,F t ∂volume:=(volume:Measure ℝ).measurePreserving_neg.lintegral_comp hF

theorem linePositiveBox_abs_radius {n:ℕ} (v:Ambient n) (r:ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g) (x:Ambient n):
    linePositiveBox v r g x=linePositiveBox v |r| g x:=by
  by_cases hr:0≤r
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr),linePositiveBox_neg_radius v r hg]

theorem groupPositiveBox_abs_radius {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g) (x:Ambient n):
    groupPositiveBox v r g x=groupPositiveBox v (fun i=>|r i|) g x:=by
  induction s generalizing x with
  | zero=>simp only [groupPositiveBox_empty]
  | succ s ih=>
    rw [groupPositiveBox_succ v r hg,groupPositiveBox_succ v (fun i=>|r i|) hg]
    have H:groupPositiveBox (fun i:Fin s=>v i.succ) (fun i:Fin s=>r i.succ) g=
       groupPositiveBox (fun i:Fin s=>v i.succ) (fun i:Fin s=>|r i.succ|) g:=by
      funext y
      exact ih _ _ y
    rw [H,linePositiveBox_abs_radius _ _ (groupPositiveBox_measurable _ _ hg)]

theorem groupPositiveBox_scaled {n s:ℕ} (v:Fin s→Ambient n) (a r:Fin s→ℝ)
    (g:Ambient n→ℝ≥0∞) (x:Ambient n):
    groupPositiveBox (fun i=>a i • v i) r g x=groupPositiveBox v (fun i=>a i*r i) g x:=by
  unfold groupPositiveBox
  congr 1
  apply lintegral_congr
  intro t
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul]
  congr 1
  ring

end
end R604
