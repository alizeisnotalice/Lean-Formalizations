module
public import R604.ActualWallFiberClosureQE

@[expose] public section
namespace R604
open Set Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact closure of one actual vertical graph under a continuous
extension. This excludes spurious joint-parameter limit vectors at
exceptional base parameters; the fixed y is never varied. -/
theorem actual_wall_closed_fiber_value {m n:ℕ}(A:SAExpr ((m+1)+n))(y:Ambient m)
    {a c s:ℝ}(hac:a<c)(hs:s∈Icc a c)(F:ℝ→Ambient n)(hF:Continuous F)
    (hA:∀t:ℝ,∀w:Ambient n,A.holds (concatAmbient (concatAmbient y (scalarPoint t)) w)↔t∈Ioo a c∧w=F t)
    (v:Ambient n):
    (∀ε:ℝ,0<ε→∃t:ℝ,∃w:Ambient n,A.holds (concatAmbient (concatAmbient y (scalarPoint t)) w)∧
      |t-s|<ε∧∀i:Fin n,|w i-v i|<ε)↔v=F s:=by
  constructor
  · intro h
    ext i
    by_contra hNe
    have habs:0 < |F s i-v i| :=abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hNe))
    let δ:=|F s i-v i|/3
    have hδ:0<δ:=by exact div_pos habs (by norm_num)
    have hFi:Continuous (fun t:ℝ=>F t i):=(ambientCoordCLM i).continuous.comp hF
    obtain ⟨η,hη,hNear⟩:=Metric.continuousAt_iff.mp hFi.continuousAt δ hδ
    let ε:=min δ η
    obtain ⟨t,w,ht,hε,hWi⟩:=h ε (lt_min hδ hη)
    have hw: w=F t:=(hA t w).mp ht |>.2
    have h1:|F t i-F s i|<δ:=by
      apply hNear
      simpa [Real.dist_eq] using hε.trans_le (min_le_right _ _)
    have h2:|F t i-v i|<δ:=by rw [←hw];exact (hWi i).trans_le (min_le_left _ _)
    have h3:|F s i-v i|≤|F t i-F s i|+|F t i-v i|:=by
      calc
        _=|-(F t i-F s i)+(F t i-v i)|:=by congr 1;ring
        _≤|-(F t i-F s i)|+|F t i-v i|:=abs_add_le _ _
        _=_:=by rw [abs_neg]
    dsimp [δ] at h1 h2
    linarith only [h1,h2,h3,habs]
  · rintro rfl ε hε
    let O: Set ℝ:={t| |t-s|<ε}∩ ⋂i:Fin n,{t| |F t i-F s i|<ε}
    have hO:IsOpen O:=(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_iInter_of_finite (fun i=>isOpen_lt
        (continuous_abs.comp (((ambientCoordCLM i).continuous.comp hF).sub continuous_const)) continuous_const))
    have hSO:s∈O:=by
      refine ⟨by simpa using hε,?_⟩
      apply mem_iInter.mpr;intro i;simpa using hε
    have hSC:s∈closure (Ioo a c):=by rw [closure_Ioo hac.ne];exact hs
    obtain ⟨t,ht⟩:=mem_closure_iff_nhds.mp hSC O (hO.mem_nhds hSO)
    exact ⟨t,F t,(hA t _).mpr ⟨ht.2,rfl⟩,ht.1.1,fun i=>mem_iInter.mp ht.1.2 i⟩

end
end R604
