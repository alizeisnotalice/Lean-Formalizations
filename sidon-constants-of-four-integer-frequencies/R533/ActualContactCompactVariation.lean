module
public import R533.ActualContactCirclePolynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
namespace R533.Actual
open Filter Finset Set Metric
open scoped Topology BigOperators
noncomputable section

/-- Genuine compact-envelope first variation: along a feasible direction
there is a maximizing point with nonnegative derivative. No differentiability
of the maximizing point or of the envelope is used. -/
theorem compact_envelope_direction {Z:Type*}[MetricSpace Z]{K:Set Z}
    (hK:IsCompact K)(F D:ℝ × Z→ℝ)(hF:ContinuousOn F (Set.univ ×ˢ K))
    (hD:ContinuousOn D (Set.univ ×ˢ K))(hDeriv:∀z∈K,∀t,HasDerivAt (fun s=>F (s,z)) (D (t,z)) t)
    (T ε:ℝ)(hε:0<ε)(hMax:∀z∈K,F (0,z)≤T)
    (hMin:∀t,0<t→t<ε→∃z∈K,T≤F (t,z)):
    ∃z∈K,F (0,z)=T∧0≤D (0,z):=by
  let t:ℕ→ℝ:=fun j=>ε/((j:ℝ)+2)
  have ht0(j:ℕ):0<t j:=by unfold t;positivity
  have htε(j:ℕ):t j<ε:=by
    unfold t
    apply div_lt_self hε
    have hj:0≤(j:ℝ):=by positivity
    linarith
  have ht:Tendsto t atTop (𝓝 0):=by
    have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
    have h':Tendsto (fun j:ℕ=>(j:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ h
    simpa [t,div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h')
  choose z hz hZ using fun j=>hMin (t j) (ht0 j) (htε j)
  have hM(j:ℕ):∃s∈Ioo (0:ℝ) (t j),0≤D (s,z j):=by
    have hfc:Continuous (fun s:ℝ=>F (s,z j)):=continuous_iff_continuousAt.2 fun s=>
      (hDeriv _ (hz j) s).continuousAt
    obtain ⟨s,hs,hSlope⟩:=exists_deriv_eq_slope (fun s=>F (s,z j)) (ht0 j) hfc.continuousOn
      (fun s _=>(hDeriv _ (hz j) s).differentiableAt.differentiableWithinAt)
    refine ⟨s,hs,?_⟩
    rw[(hDeriv _ (hz j) s).deriv] at hSlope
    rw[hSlope,sub_zero]
    exact div_nonneg (sub_nonneg.mpr ((hMax _ (hz j)).trans (hZ j))) (ht0 j).le
  choose s hs hS using hM
  obtain ⟨z0,hz0,φ,hφ,hlim⟩:=hK.tendsto_subseq hz
  have htl:Tendsto (t∘φ) atTop (𝓝 0):=ht.comp hφ.tendsto_atTop
  have hsl:Tendsto (s∘φ) atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds htl (fun j=>(hs (φ j)).1.le) (fun j=>(hs (φ j)).2.le)
  have hFL:Tendsto (fun j=>F (t (φ j),z (φ j))) atTop (𝓝 (F (0,z0))):=
    (hF.continuousWithinAt ⟨mem_univ _,hz0⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htl.prodMk_nhds hlim,Eventually.of_forall fun j=>⟨mem_univ _,hz (φ j)⟩⟩)
  have hDL:Tendsto (fun j=>D (s (φ j),z (φ j))) atTop (𝓝 (D (0,z0))):=
    (hD.continuousWithinAt ⟨mem_univ _,hz0⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hsl.prodMk_nhds hlim,Eventually.of_forall fun j=>⟨mem_univ _,hz (φ j)⟩⟩)
  exact ⟨z0,hz0,le_antisymm (hMax _ hz0) (le_of_tendsto_of_tendsto' tendsto_const_nhds hFL fun j=>hZ (φ j)),
    le_of_tendsto_of_tendsto' tendsto_const_nhds hDL fun j=>hS (φ j)⟩

/-- The finite actual active gradients must contain zero in their convex
hull, by strict Hahn--Banach separation and the true compact variation. -/
theorem compact_envelope_active_convexHull {Z D:Type*}[MetricSpace Z][Fintype D][DecidableEq D]
    {K:Set Z}(hK:IsCompact K)(F:(D→ℝ)→Z→ℝ)(G:Z→(D→ℝ))(x:D→ℝ)(T:ℝ)
    (hMax:∀z∈K,F x z≤T)
    (hFin:{z∈K|F x z=T}.Finite)
    (hF:∀v:D→ℝ,ContinuousOn (fun p:ℝ × Z=>F (x+p.1•v) p.2) (univ ×ˢ K))
    (hVar:∀v:D→ℝ,∃Der:ℝ × Z→ℝ,ContinuousOn Der (univ ×ˢ K)∧
      (∀z∈K,∀t,HasDerivAt (fun s=>F (x+s•v) z) (Der (t,z)) t)∧
      (∀z∈K,Der (0,z)=∑j,G z j*v j))
    (hMin:∀v:D→ℝ,∃ε:ℝ,0<ε∧∀t,0<t→t<ε→∃z∈K,T≤F (x+t•v) z):
    0∈convexHull ℝ (G '' {z∈K|F x z=T}):=by
  by_contra hn
  let S:=convexHull ℝ (G '' {z∈K|F x z=T})
  have hS:IsClosed S:=(hFin.image G).isClosed_convexHull ℝ
  obtain ⟨l,a,hl,ha⟩:=geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hS hn
  let v:D→ℝ:=fun j=>l (Pi.single j 1)
  have hl0:a<0:=by simpa using ha
  have hEq(y:D→ℝ):l y=∑j,y j*v j:=by
    have hh:y=∑j,y j•Pi.single j 1:=by
      ext j
      simp[Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
    conv_lhs=>rw[hh]
    simp[v]
  obtain ⟨Der,hD,hDer,h0⟩:=hVar v
  obtain ⟨ε,hε,hM⟩:=hMin v
  obtain ⟨z,hz,hzT,hNonneg⟩:=compact_envelope_direction hK _ Der (hF v) hD hDer T ε hε (fun z hz=>by simpa using hMax z hz) hM
  have hzS:G z∈S:=subset_convexHull ℝ _ ⟨z,⟨hz,by simpa using hzT⟩,rfl⟩
  have hL:=hl _ hzS
  rw[h0 z hz,←hEq] at hNonneg
  linarith

end
end R533.Actual
