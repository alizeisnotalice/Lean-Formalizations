module
public import R604.ActualLowerProjectiveGrid
public import R604.ActualLineSliceGeometry

@[expose] public section
namespace R604
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section

def cubeSet (n:ℕ) (r:ℝ):Set (Ambient n):={x|∀i:Fin n,|x i|<r}

def cubeTest (n:ℕ) (r:ℝ) (x:Ambient n):ℂ:=(cubeSet n r).indicator (fun _=>1) x

theorem cubeSet_measurable (n:ℕ) (r:ℝ):MeasurableSet (cubeSet n r):=by
  have he:cubeSet n r=⋂i:Fin n,{x:Ambient n| |x i|<r}:=by ext x;simp [cubeSet]
  rw [he]
  exact MeasurableSet.iInter fun i=>measurableSet_lt (by fun_prop) measurable_const

theorem cubeSet_volume (n:ℕ) {r:ℝ} (hr:0<r):
    volume (cubeSet n r)=ENNReal.ofReal (2*r)^n := by
  let e:=MeasurableEquiv.toLp 2 (Fin n→ℝ)
  have he:=PiLp.volume_preserving_toLp (Fin n)
  have hPre:e ⁻¹' cubeSet n r=Set.pi univ (fun _:Fin n=>Ioo (-r) r):=by
    ext x
    simp only [mem_preimage,cubeSet,mem_setOf_eq,mem_pi,mem_univ,true_implies,mem_Ioo]
    exact forall_congr' fun i=>abs_lt
  rw [←he.measure_preimage (cubeSet_measurable n r).nullMeasurableSet]
  change volume (e ⁻¹' cubeSet n r)=_
  rw [hPre]
  change (Measure.pi fun _:Fin n=>(volume:Measure ℝ)) (Set.pi univ (fun _:Fin n=>Ioo (-r) r))=_
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo,show r-(-r)=2*r by ring]

theorem cubeTest_measurable (n:ℕ) (r:ℝ):Measurable (cubeTest n r):=
  measurable_const.indicator (cubeSet_measurable n r)

theorem cubeTest_norm (n:ℕ) (r:ℝ) (x:Ambient n):
    ‖cubeTest n r x‖= (cubeSet n r).indicator (fun _=>1) x:=by
  unfold cubeTest
  by_cases hx:x∈cubeSet n r
  · rw [indicator_of_mem hx,indicator_of_mem hx];norm_num
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero]

theorem cubeTest_lintegral_pow (n:ℕ) {r p:ℝ} (hr:0<r) (hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖cubeTest n r x‖^p) ∂volume)=ENNReal.ofReal (2*r)^n:=by
  have he:(fun x=>ENNReal.ofReal (‖cubeTest n r x‖^p))=
      (cubeSet n r).indicator (fun _=>1):=by
    funext x
    rw [cubeTest_norm]
    by_cases hx:x∈cubeSet n r
    · rw [indicator_of_mem hx,indicator_of_mem hx,Real.one_rpow,ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
  rw [he,lintegral_indicator (cubeSet_measurable n r),lintegral_const,Measure.restrict_apply_univ,one_mul,cubeSet_volume n hr]

def gridOutputBox {k m:ℕ} (q:Fin k→Fin m) (δ:ℝ):Set (Ambient (k+1)):=
  {x| 1<x 0 ∧ x 0<2 ∧ ∀i:Fin k, |x i.succ-x 0*gridSlope q i|<δ}

theorem gridOutputBox_measurable {k m:ℕ} (q:Fin k→Fin m) (δ:ℝ):
    MeasurableSet (gridOutputBox q δ):=by
  have he:gridOutputBox q δ={x:Ambient (k+1)|1<x 0}∩{x:Ambient (k+1)|x 0<2}∩
      ⋂i:Fin k,{x:Ambient (k+1)| |x i.succ-x 0*gridSlope q i|<δ}:=by
    ext x
    simp [gridOutputBox,and_assoc]
  rw [he]
  exact ((measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_lt (by fun_prop) measurable_const)).inter
    (MeasurableSet.iInter fun i=>measurableSet_lt (by fun_prop) measurable_const)

theorem gridOutputBox_volume {k m:ℕ} (q:Fin k→Fin m) {δ:ℝ} (hδ:0<δ):
    volume (gridOutputBox q δ)=ENNReal.ofReal (2*δ)^k:=by
  let e:=axisSliceEquiv k
  have he:=axisSliceEquiv_measurePreserving k
  rw [←he.measure_preimage (gridOutputBox_measurable q δ).nullMeasurableSet]
  let B:=e ⁻¹' gridOutputBox q δ
  have hB:MeasurableSet B:=(gridOutputBox_measurable q δ).preimage e.measurable
  change (volume.prod volume) B=_
  rw [Measure.prod_apply hB]
  have hFiber:∀s:ℝ,Prod.mk s ⁻¹' B=
      if s∈Ioo (1:ℝ) 2 then Set.pi univ (fun i:Fin k=>Ioo (s*gridSlope q i-δ) (s*gridSlope q i+δ)) else ∅ :=by
    intro s
    ext z
    by_cases hs:s∈Ioo (1:ℝ) 2
    · rw [if_pos hs]
      simp only [B,mem_preimage,gridOutputBox,mem_setOf_eq,e,axisSliceEquiv_zero,axisSliceEquiv_succ,mem_pi,mem_univ,true_implies,mem_Ioo]
      constructor
      · rintro ⟨_,_,hh⟩ i
        have H:=abs_lt.mp (hh i)
        constructor <;> linarith [H.1,H.2]
      · intro h
        refine ⟨hs.1,hs.2,fun i=>abs_lt.mpr ⟨?_,?_⟩⟩
        · linarith [(h i).1]
        · linarith [(h i).2]
    · rw [if_neg hs]
      change (e (s,z)∈gridOutputBox q δ) ↔ False
      simp only [gridOutputBox,mem_setOf_eq,e,axisSliceEquiv_zero,axisSliceEquiv_succ,iff_false]
      exact fun h=>hs ⟨h.1,h.2.1⟩
  have hM:∀s:ℝ,volume (Prod.mk s ⁻¹' B)=
      (Ioo (1:ℝ) 2).indicator (fun _=>ENNReal.ofReal (2*δ)^k) s:=by
    intro s
    rw [hFiber]
    by_cases hs:s∈Ioo (1:ℝ) 2
    · rw [if_pos hs,indicator_of_mem hs]
      change (Measure.pi fun _:Fin k=>(volume:Measure ℝ)) (Set.pi univ (fun i:Fin k=>Ioo (s*gridSlope q i-δ) (s*gridSlope q i+δ)))=_
      rw [Measure.pi_pi]
      simp [Real.volume_Ioo,show ∀i:Fin k,s*gridSlope q i+δ-(s*gridSlope q i-δ)=2*δ from fun _=>by ring]
    · rw [if_neg hs,indicator_of_notMem hs,measure_empty]
  simp_rw [hM]
  rw [lintegral_indicator measurableSet_Ioo,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

theorem gridSlope_separated {k m:ℕ} (hm:0<m) {u v:Fin k→Fin m} (huv:u≠v):
    ∃i:Fin k,1/(m:ℝ)≤|gridSlope u i-gridSlope v i|:=by
  classical
  obtain ⟨i,hi⟩:=Function.ne_iff.mp huv
  have hi':(u i).val≠(v i).val:=fun h=>hi (Fin.ext h)
  refine ⟨i,?_⟩
  unfold gridSlope
  rw [←sub_div,abs_div,abs_of_pos (show (0:ℝ)<(m:ℝ) by exact_mod_cast hm)]
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hm)).mpr
  rcases lt_or_gt_of_ne hi' with h|h
  · have hReal:((u i).val:ℝ)+1≤(v i).val:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hReal:((v i).val:ℝ)+1≤(u i).val:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem gridOutputBox_disjoint {k m:ℕ} (hm:0<m) {δ:ℝ} (hδ:0<δ)
    (hsmall:2*δ≤1/(m:ℝ)) :
    Pairwise (fun q q':Fin k→Fin m=>Disjoint (gridOutputBox q δ) (gridOutputBox q' δ)):=by
  intro q q' h
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i,hi⟩:=gridSlope_separated hm h
  have hA:|x i.succ-x 0*gridSlope q i|<δ:=hx.2.2 i
  have hB:|x i.succ-x 0*gridSlope q' i|<δ:=hx'.2.2 i
  have hx0:1<x 0:=hx.1
  have H:=abs_sub (x i.succ-x 0*gridSlope q' i) (x i.succ-x 0*gridSlope q i)
  rw [show x i.succ-x 0*gridSlope q' i-(x i.succ-x 0*gridSlope q i)=x 0*(gridSlope q i-gridSlope q' i) by ring,
    abs_mul,abs_of_pos (by linarith)] at H
  have hC:1/(m:ℝ)≤x 0*|gridSlope q i-gridSlope q' i|:=hi.trans (by
    simpa using mul_le_mul_of_nonneg_right hx0.le (abs_nonneg (gridSlope q i-gridSlope q' i)))
  linarith

theorem gridOutputUnion_volume {k m:ℕ} (hm:0<m) {δ:ℝ} (hδ:0<δ)
    (hsmall:2*δ≤1/(m:ℝ)) (J:Finset (Fin k→Fin m)):
    volume (⋃q∈J,gridOutputBox q δ) = (J.card:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k:=by
  rw [measure_biUnion_finset (fun _ _ _ _ h=>gridOutputBox_disjoint hm hδ hsmall h)
    (fun q _=>gridOutputBox_measurable q δ)]
  simp_rw [gridOutputBox_volume _ hδ]
  rw [Finset.sum_const,nsmul_eq_mul]

end
end R604
