module
public import R532.OS29.BranchLocalLinear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
namespace R532.OS29
open Set Filter Finset MeasureTheory
open scoped Classical Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem finite_length_approx {ι:Type*}(a b:ι→ℝ)(hab:∀i,a i≤b i)
    {E:Set ℝ}(hfinite:volume E≠⊤)(hCover:volume E≤∑'i,ENNReal.ofReal (b i-a i))
    {ε:ℝ}(hε:0<ε):
    ∃S:Finset ι,(volume E).toReal≤ε+∑i∈S,(b i-a i):=by
  by_contra! h
  have hE:ε<(volume E).toReal:=by simpa using h ∅
  have hBound: (∑'i,ENNReal.ofReal (b i-a i))≤ENNReal.ofReal ((volume E).toReal-ε):=by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi=>sub_nonneg.mpr (hab i))]
    exact ENNReal.ofReal_le_ofReal (by linarith [h S])
  have hh:volume E≤ENNReal.ofReal ((volume E).toReal-ε):=hCover.trans hBound
  have hlt:ENNReal.ofReal ((volume E).toReal-ε)<volume E:=by
    calc
      _ < ENNReal.ofReal (volume E).toReal := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<(volume E).toReal)).2 (by linarith)
      _ = _:=ENNReal.ofReal_toReal hfinite
  exact not_lt_of_ge hh hlt

theorem excursion_gap_measure {g:ℝ→ℝ}(hg:Continuous g)(h0:(0:ℝ)∈futureContact g):
    (volume (Icc (0:ℝ) 1 \ futureContact g))=
      ∑'p:excursionFamily g,ENNReal.ofReal (p.val.2-p.val.1):=by
  let S:=excursionFamily g
  have hEq:Icc (0:ℝ) 1 \ futureContact g=⋃p:S,Ioo p.val.1 p.val.2:=by
    ext x
    constructor
    · intro hx; obtain ⟨p,hp,hx'⟩:=excursion_covers_gap hg h0 hx.1 hx.2
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,hx'⟩
    · intro hx
      obtain ⟨p,hp⟩:=mem_iUnion.mp hx
      exact ⟨⟨p.prop.1.1.1.trans hp.1.le,hp.2.le.trans p.prop.2.1.1.2⟩,fun h=>
        Set.disjoint_left.mp p.prop.2.2.2 hp h⟩
  letI:Countable S:=excursion_family_countable.to_subtype
  rw [hEq,measure_iUnion]
  · simp only [Real.volume_Ioo,S]
  · intro p q hpq
    exact excursion_family_pairwise p.prop q.prop (fun h=>hpq (Subtype.ext h))
  · intro _; exact measurableSet_Ioo

theorem excursion_finite_approx {g:ℝ→ℝ}(hg:Continuous g)(h0:(0:ℝ)∈futureContact g){ε:ℝ}(hε:0<ε):
    ∃S:Finset (excursionFamily g),(volume (Icc (0:ℝ) 1 \ futureContact g)).toReal≤
      ε+∑p∈S,(p.val.2-p.val.1):=by
  apply finite_length_approx (fun p:excursionFamily g=>p.val.1) (fun p=>p.val.2) (fun p=>p.prop.2.2.1.le) _ _ hε
  · exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono sdiff_subset)
  · rw [excursion_gap_measure hg h0]

end
end R532.OS29
