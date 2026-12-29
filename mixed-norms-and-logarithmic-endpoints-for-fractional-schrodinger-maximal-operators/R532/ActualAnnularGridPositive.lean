module
public import R532.ActualAnnularSquareGrid

@[expose] public section
namespace R532.AnnularGraph
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

abbrev positiveColorCell (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ):Type:=
  {i:ℤ×ℤ//gridColor i=c ∧ 0<volume.real (G.gridCell s i)}

instance (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ):Countable (G.positiveColorCell s c):=inferInstanceAs (Countable {i:ℤ×ℤ//_})

theorem gridCell_subset (G:AnnularGraph E)(s:ℝ)(i:ℤ×ℤ):G.gridCell s i⊆E:=fun _ h=>h.1

theorem gridCell_finite (G:AnnularGraph E)(s:ℝ)(i:ℤ×ℤ)(hVol:volume E≠⊤):
    volume (G.gridCell s i)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono (G.gridCell_subset s i))

/-- All cells of mass zero together have measure zero; this is a
countable grid, not a bounded-output-count assumption. -/
theorem gridCell_zero_union (G:AnnularGraph E)(s:ℝ)(hVol:volume E≠⊤):
    volume (⋃ i:{i:ℤ×ℤ//¬0<volume.real (G.gridCell s i)},G.gridCell s i)=0:=by
  apply le_antisymm _ bot_le
  refine (measure_iUnion_le _).trans_eq ?_
  have he:(fun i:{i:ℤ×ℤ//¬0<volume.real (G.gridCell s i)}=>volume (G.gridCell s i))=fun _=>0:=by
    funext i
    have H:volume.real (G.gridCell s i)=0:=le_antisymm (le_of_not_gt i.2) measureReal_nonneg
    by_contra hne
    have hp:=ENNReal.toReal_pos hne (G.gridCell_finite s i hVol)
    change (volume (G.gridCell s i)).toReal=0 at H
    linarith
  rw[he,tsum_zero]
  rfl

/-- Sum of the positive cell masses over any chosen color has at most
the true physical mass. -/
theorem positiveColor_mass_sum (G:AnnularGraph E)(s:ℝ)(hs:0<s)(c:ℤ×ℤ)
    (hE:MeasurableSet E)(hVol:volume E≠⊤):
    Summable (fun i:G.positiveColorCell s c=>volume.real (G.gridCell s i)) ∧
      (∑' i:G.positiveColorCell s c,volume.real (G.gridCell s i))≤volume.real E:=by
  classical
  let U(i:G.positiveColorCell s c):Set ℝ:=G.gridCell s i
  have hUM:∀i,MeasurableSet (U i):=fun i=>G.gridCell_measurable hE s i
  have hd:Pairwise (Disjoint on U):=by
    intro i j hij
    exact G.gridCell_disjoint s hs i j (fun h=>hij (Subtype.ext h))
  have hUnion:(⋃i,U i)⊆E:=iUnion_subset fun i=>G.gridCell_subset s i
  have hUVol:volume (⋃i,U i)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hUnion)
  have hMass:volume (⋃i,U i)=∑'i,volume (U i):=measure_iUnion hd hUM
  have H:(∑'i,volume (U i))≠⊤:=by rwa[←hMass]
  have hS:=ENNReal.summable_toReal H
  refine ⟨hS,?_⟩
  change (∑' i,(volume (U i)).toReal)≤(volume E).toReal
  rw[←ENNReal.tsum_toReal_eq (fun i:G.positiveColorCell s c=>G.gridCell_finite s i hVol),←hMass]
  exact ENNReal.toReal_mono hVol (measure_mono hUnion)
end
end R532.AnnularGraph
