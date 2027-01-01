module
public import R604.ActualGroupProduct

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def groupMajorant (n:ℕ) : (s:ℕ)→(Fin s→Ambient (n+1))→
    (Ambient (n+1)→ℝ≥0∞)→Ambient (n+1)→ℝ≥0∞
  | 0,_,g=>g
  | s+1,v,g=>groupLineMajorant n (v 0) (groupMajorant n s (fun i=>v i.succ) g)

theorem groupMajorant_measurable (n s:ℕ) (v:Fin s→Ambient (n+1))
    {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g):Measurable (groupMajorant n s v g):=by
  induction s with
  | zero=>exact hg
  | succ s ih =>
    change Measurable (groupLineMajorant n (v 0) (groupMajorant n s (fun i=>v i.succ) g))
    exact groupLineMajorant_measurable n _ (ih _)

theorem groupMajorant_strong (n s:ℕ) (v:Fin s→Ambient (n+1))
    {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g) (hFin:(∫⁻x,g x^2 ∂volume)≠⊤):
    (∫⁻x,(groupMajorant n s v g x)^2 ∂volume)≤(24:ℝ≥0∞)^s*(∫⁻x,g x^2 ∂volume):=by
  induction s with
  | zero=>simp [groupMajorant]
  | succ s ih=>
    let G:=groupMajorant n s (fun i=>v i.succ) g
    have hG:=groupMajorant_measurable n s (fun i=>v i.succ) hg
    have hI:=ih (fun i=>v i.succ)
    have hGf:(∫⁻x,G x^2 ∂volume)≠⊤:=ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hFin) hI
    change (∫⁻x,(groupLineMajorant n (v 0) G x)^2 ∂volume)≤_
    exact (groupLineMajorant_strong n (v 0) hG hGf).trans
      ((mul_le_mul' le_rfl hI).trans_eq (by rw [pow_succ];ac_rfl))

theorem groupPositiveBox_le_majorant (n s:ℕ) (v:Fin s→Ambient (n+1))
    (r:Fin s→ℝ) (hr:∀i,0<r i) {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g)
    (x:Ambient (n+1)):
    groupPositiveBox v r g x≤groupMajorant n s v g x:=by
  induction s generalizing x with
  | zero=>rw [groupPositiveBox_empty];exact le_rfl
  | succ s ih=>
    rw [groupPositiveBox_succ v r hg]
    let G:=groupMajorant n s (fun i=>v i.succ) g
    have hG:=groupMajorant_measurable n s (fun i=>v i.succ) hg
    have hTail:∀y,groupPositiveBox (fun i:Fin s=>v i.succ) (fun i=>r i.succ) g y≤G y:=
      fun y=>ih _ _ (fun i=>hr i.succ) y
    refine (show linePositiveBox (v 0) (r 0)
      (groupPositiveBox (fun i:Fin s=>v i.succ) (fun i=>r i.succ) g) x≤linePositiveBox (v 0) (r 0) G x from ?_).trans
      (linePositiveBox_le_majorant n (v 0) (hr 0) hG x)
    unfold linePositiveBox
    exact ENNReal.div_le_div (lintegral_mono (fun t=>hTail _)) le_rfl

theorem hardGroup_singleton_le (n s:ℕ) (v:Fin s→Ambient (n+1))
    (f:Ambient (n+1)→ℂ) (hf:Measurable f) (x:Ambient (n+1)):
    (⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal (groupAverage v r f x))≤
      groupMajorant n s v (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  exact (hardGroupAverage_le_positiveBox v r f hf x).trans
    (groupPositiveBox_le_majorant n s v r hr hf.norm.ennreal_ofReal x)

theorem hardGroup_finite_strong_measurable {α:Type*} (n s:ℕ) (E:Finset α)
    (V:α→Fin s→Ambient (n+1)) (f:Ambient (n+1)→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    (∫⁻x,(groupMaximal E V f x)^2 ∂volume)≤
      (E.card:ℝ≥0∞)*(24:ℝ≥0∞)^s*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  let g:=fun y=>ENNReal.ofReal ‖f y‖
  have hg:Measurable g:=hf.norm.ennreal_ofReal
  have hInt:(∫⁻y,g y^2 ∂volume)=∫⁻y,ENNReal.ofReal (‖f y‖^2) ∂volume:=by
    unfold g
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  have hPt:∀x,(groupMaximal E V f x)^2≤∑z∈E,(groupMajorant n s (V z) g x)^2 :=by
    intro x
    have hM:groupMaximal E V f x≤(∑z∈E,(groupMajorant n s (V z) g x)^2)^(1/2:ℝ):=by
      unfold groupMaximal
      refine iSup_le fun z=>iSup_le fun hz=>?_
      apply (hardGroup_singleton_le n s (V z) f hf x).trans
      have H:=Finset.single_le_sum (f:=fun z=>(groupMajorant n s (V z) g x)^2) (fun _ _=>zero_le) hz
      have H':=ENNReal.rpow_le_rpow H (by norm_num:0≤(1/2:ℝ))
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at H'
      change groupMajorant n s (V z) g x≤_
      simpa using H'
    have H:=ENNReal.rpow_le_rpow hM (by norm_num:0≤(2:ℝ))
    rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at H
    simpa using H
  apply (lintegral_mono hPt).trans
  rw [lintegral_finsetSum' E (fun z _=>(groupMajorant_measurable n s (V z) hg).aemeasurable.pow_const 2)]
  calc _≤∑z∈E,(24:ℝ≥0∞)^s*(∫⁻y,g y^2 ∂volume):=
      Finset.sum_le_sum fun z _=>groupMajorant_strong n s (V z) hg (hInt.symm ▸ hFin)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc,hInt]

end
end R604
