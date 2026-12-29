module
public import R532.CubicStoppingRefinement
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section
namespace R532
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 6500000

/-- Genuine centered Hardy--Littlewood superlevel set for a
nonnegative integrand. The conclusion uses outer Lebesgue measure,
so no prior measurability of the maximal function is needed. -/
def cubicHLBad (f:ℝ→ℝ≥0∞)(A:ℝ):Set ℝ:=
  {x | ∃r:ℝ,0<r ∧ ENNReal.ofReal A * volume (ball x r) < ∫⁻y in ball x r,f y}

theorem cubicHLBad_measure (f:ℝ→ℝ≥0∞){A:ℝ}(hA:0<A)
    (hFin:(∫⁻y,f y ∂(volume:Measure ℝ))≠⊤):
    volume (cubicHLBad f A) ≤ (ENNReal.ofReal (4/A))*(∫⁻y,f y ∂(volume:Measure ℝ)):=by
  let M:=∫⁻y,f y ∂(volume:Measure ℝ)
  let T:Set (ℝ×ℝ):={p | 0<p.2 ∧ ENNReal.ofReal A * volume (ball p.1 p.2) < ∫⁻y in ball p.1 p.2,f y}
  let R:=M.toReal/(2*A)
  have hR:∀p∈T,p.2 ≤ R:=by
    intro p hp
    have H:ENNReal.ofReal A*volume (ball p.1 p.2) ≤ M:=hp.2.le.trans (by simpa [M] using (lintegral_mono_set (Set.subset_univ (ball p.1 p.2)) : (∫⁻ y in ball p.1 p.2,f y) ≤ ∫⁻y in Set.univ,f y))
    rw [Real.volume_ball,←ENNReal.ofReal_mul hA.le] at H
    have H':A*(2*p.2) ≤ M.toReal:=by
      have hM:=ENNReal.toReal_mono hFin H
      rwa [ENNReal.toReal_ofReal (by positivity [hp.1])] at hM
    unfold R
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨S,hST,hDis,hCover⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement_ball T Prod.fst Prod.snd R hR 4 (by norm_num)
  have hPositive:∀p ∈ S,0<p.2:=fun p hp=>(hST hp).1
  have hSc:S.Countable:=hDis.countable_of_isOpen (fun p hp=>isOpen_ball) (fun p hp=>⟨p.1,mem_ball_self (hPositive p hp)⟩)
  have hSub:cubicHLBad f A⊆⋃p∈S,ball p.1 (4*p.2):=by
    intro x hx
    obtain ⟨r,hr,hBad⟩:=hx
    obtain ⟨p,hp,hP⟩:=hCover (x,r) ⟨hr,hBad⟩
    exact Set.mem_iUnion₂.mpr ⟨p,hp,hP (mem_ball_self hr)⟩
  have hEach:∀p∈S,volume (ball p.1 (4*p.2)) ≤ ENNReal.ofReal (4/A)*(∫⁻y in ball p.1 p.2,f y):=by
    intro p hp
    have H:ENNReal.ofReal A*volume (ball p.1 p.2) ≤ ∫⁻y in ball p.1 p.2,f y:=(hST hp).2.le
    calc
      _ = ENNReal.ofReal (4/A)*(ENNReal.ofReal A*volume (ball p.1 p.2)):=by
        rw [Real.volume_ball,Real.volume_ball,←ENNReal.ofReal_mul hA.le,←ENNReal.ofReal_mul (by positivity:0≤4/A)]
        congr 1
        field_simp [hA.ne'] <;> ring
      _ ≤ _:=by gcongr
  have hTsum:(∑'p:S,∫⁻y in ball p.val.1 p.val.2,f y) ≤ M:=by
    rw [←lintegral_biUnion hSc (fun p hp=>measurableSet_ball) hDis f]
    simpa [M] using (lintegral_mono_set (Set.subset_univ (⋃p∈S,ball p.1 p.2)) : (∫⁻ y in ⋃p∈S,ball p.1 p.2,f y) ≤ ∫⁻y in Set.univ,f y)
  haveI:Countable S:=hSc.to_subtype
  calc
    _ ≤ volume (⋃p∈S,ball p.1 (4*p.2)):=measure_mono hSub
    _ ≤ ∑'p:S,volume (ball p.val.1 (4*p.val.2)):=measure_biUnion_le volume hSc _
    _ ≤ ∑'p:S,ENNReal.ofReal (4/A)*(∫⁻y in ball p.val.1 p.val.2,f y):=ENNReal.tsum_le_tsum (fun p=>hEach p.val p.property)
    _ = ENNReal.ofReal (4/A)*(∑'p:S,∫⁻y in ball p.val.1 p.val.2,f y):=ENNReal.tsum_mul_left
    _ ≤ _:=by gcongr

end
end R532
