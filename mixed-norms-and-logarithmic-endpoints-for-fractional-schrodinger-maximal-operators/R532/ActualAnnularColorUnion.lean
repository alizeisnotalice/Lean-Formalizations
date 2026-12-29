module
public import R532.ActualAnnularColorMoments

@[expose] public section
namespace R532.AnnularGraph
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {E:Set ℝ}

def positiveColorUnion (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ):Set ℝ:=
  ⋃i:G.positiveColorCell s c,G.gridCell s i

theorem positiveColorUnion_measurable (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ)(hE:MeasurableSet E):
    MeasurableSet (G.positiveColorUnion s c):=
  MeasurableSet.iUnion (fun i=>G.gridCell_measurable hE s i)

theorem positiveColorUnion_subset (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ):
    G.positiveColorUnion s c⊆E:=iUnion_subset fun i=>G.gridCell_subset s i

theorem positiveColorUnion_integral (G:AnnularGraph E)(s:ℝ)(c:ℤ×ℤ)(hs:0<s)(hE:MeasurableSet E)
    (F:ℝ→ℝ)(hF:IntegrableOn F E):
    HasSum (fun i:G.positiveColorCell s c=>∫u in G.gridCell s i,F u) (∫u in G.positiveColorUnion s c,F u):=
  hasSum_integral_iUnion (fun i=>G.gridCell_measurable hE s i)
    (fun i j hij=>G.gridCell_disjoint s hs i j (fun H=>hij (Subtype.ext H)))
    (hF.mono_set (G.positiveColorUnion_subset s c))

def gridColors:Finset (ℤ×ℤ):=
  ({0,1,2}:Finset ℤ) ×ˢ ({0,1,2}:Finset ℤ)

theorem gridColor_mem (i:ℤ×ℤ):gridColor i∈gridColors:=by
  have h1:=Int.emod_nonneg i.1 (by norm_num: (3:ℤ)≠0)
  have h2:=Int.emod_nonneg i.2 (by norm_num: (3:ℤ)≠0)
  have h3:=Int.emod_lt_of_pos i.1 (by norm_num:0<(3:ℤ))
  have h4:=Int.emod_lt_of_pos i.2 (by norm_num:0<(3:ℤ))
  simp only[gridColors,gridColor,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem gridColors_card:gridColors.card=9:=by decide

theorem gridColorUnion_disjoint (G:AnnularGraph E)(s:ℝ)(hs:0<s)(c d:ℤ×ℤ)(hcd:c≠d):
    Disjoint (G.positiveColorUnion s c) (G.positiveColorUnion s d):=by
  apply Set.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i,hi⟩:=mem_iUnion.mp hu
  obtain ⟨j,hj⟩:=mem_iUnion.mp hv
  have H:(i:ℤ×ℤ)≠j:=by intro h;apply hcd;rw[←i.2.1,←j.2.1,h]
  exact (Set.disjoint_left.mp (G.gridCell_disjoint s hs i j H)) hi hj

theorem gridColorUnion_ae_cover (G:AnnularGraph E)(s:ℝ)(hs:0<s)(hVol:volume E≠⊤):
    (⋃c∈gridColors,G.positiveColorUnion s c)=ᵐ[volume] E:=by
  let Z:=⋃i:{i:ℤ×ℤ//¬0<volume.real (G.gridCell s i)},G.gridCell s i
  have hZ:volume Z=0:=G.gridCell_zero_union s hVol
  have hA:∀ᵐ u∂volume,u∉Z:=ae_iff.mpr (by simpa using hZ)
  filter_upwards [hA] with u hu
  constructor
  · intro H
    obtain ⟨i,hi⟩:=mem_iUnion.mp H
    obtain ⟨_,hj⟩:=mem_iUnion.mp hi
    exact G.positiveColorUnion_subset s i hj
  · intro h
    have H:u∈⋃i:ℤ×ℤ,G.gridCell s i:=by rwa[G.gridCell_cover s hs]
    obtain ⟨i,hi⟩:=mem_iUnion.mp H
    have hP:0<volume.real (G.gridCell s i):=by
      by_contra hh
      exact hu (mem_iUnion.mpr ⟨⟨i,hh⟩,hi⟩)
    exact mem_iUnion.mpr ⟨gridColor i,mem_iUnion.mpr ⟨gridColor_mem i,mem_iUnion.mpr ⟨⟨i,rfl,hP⟩,hi⟩⟩⟩

/-- Whole graph integral is literally the nine color integrals;
zero-mass cells eliminated only by the proved countable null cover. -/
theorem gridColorUnion_integral (G:AnnularGraph E)(s:ℝ)(hs:0<s)(hE:MeasurableSet E)
    (hVol:volume E≠⊤)(F:ℝ→ℝ)(hF:IntegrableOn F E):
    ∫u in E,F u=∑c∈gridColors,∫u in G.positiveColorUnion s c,F u:=by
  classical
  rw[←Measure.restrict_congr_set (G.gridColorUnion_ae_cover s hs hVol)]
  exact integral_biUnion_finset gridColors (fun c _=>G.positiveColorUnion_measurable s c hE)
    (fun c hc d hd hcd=>G.gridColorUnion_disjoint s hs c d hcd)
    (fun c _=>hF.mono_set (G.positiveColorUnion_subset s c))
end
end R532.AnnularGraph
