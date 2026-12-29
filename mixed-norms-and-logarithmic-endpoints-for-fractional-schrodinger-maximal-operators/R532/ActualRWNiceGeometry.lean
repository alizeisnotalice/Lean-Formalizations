module
public import R532.ActualRWClosedHighLow
public import R532.ActualRWCoarseCounting

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwIncident (δ:ℝ)(p t:ℤ×ℤ):Prop:=
  (rwComplexPoint '' rwCell δ p∩rwPhysicalTube δ t).Nonempty

theorem rwIncident_parent {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p t:ℤ×ℤ}
    (h:rwIncident δ p t):rwIncident ((S:ℝ)*δ) (rwParent S p) (rwParent S t):=by
  obtain ⟨z,⟨q,hq,rfl⟩,ht⟩:=h
  exact ⟨rwComplexPoint q,⟨q,rwCell_parent hδ hS p hq,rfl⟩,rwTube_parent hδ hS t ht⟩

theorem rwParent_compose {S U:ℕ}(hS:0<S)(hU:0<U)(p:ℤ×ℤ):
    rwParent U (rwParent S p)=rwParent (S*U) p:=by
  let q:ℝ×ℝ:=(p.1,p.2)
  have hq:q∈rwCell 1 p:=by simpa only [one_mul] using rwCell_lower_mem zero_lt_one p
  have hq₁:q∈rwCell (S:ℝ) (rwParent S p):=by
    simpa only [mul_one] using rwCell_parent zero_lt_one hS p hq
  have hq₂:q∈rwCell ((S*U:ℕ):ℝ) (rwParent U (rwParent S p)):=by
    simpa only [Nat.cast_mul,mul_comm (U:ℝ) (S:ℝ)] using
      rwCell_parent (by exact_mod_cast hS : 0<(S:ℝ)) hU (rwParent S p) hq₁
  have hq₃:q∈rwCell ((S*U:ℕ):ℝ) (rwParent (S*U) p):=by
    simpa only [mul_one] using rwCell_parent zero_lt_one (Nat.mul_pos hS hU) p hq
  exact rwCell_coord_unique (by positivity) hq₂ hq₃

theorem rwCell_diameter {δ:ℝ}(hδ:0<δ){p:ℤ×ℤ}{q z:ℝ×ℝ}
    (hq:q∈rwCell δ p)(hz:z∈rwCell δ p):
    dist (rwComplexPoint q) (rwComplexPoint z)<2*δ:=by
  obtain ⟨hX,hY⟩:=rwCell_coordinate_close hq hz
  change dist (Complex.mk q.1 q.2) (Complex.mk z.1 z.2)<2*δ
  rw [Complex.dist_mk,Real.sqrt_lt (by positivity : 0≤(q.1-z.1)^2+(q.2-z.2)^2) (by positivity)]
  have hX':(q.1-z.1)^2<δ^2:=by rw [←sq_abs];exact pow_lt_pow_left₀ hX (abs_nonneg _) (by norm_num)
  have hY':(q.2-z.2)^2<δ^2:=by rw [←sq_abs];exact pow_lt_pow_left₀ hY (abs_nonneg _) (by norm_num)
  nlinarith only [hX',hY',hδ]

theorem rwIncident_six {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}(h:rwIncident δ p t):
    rwSixIncidence δ δ p t:=by
  obtain ⟨z,⟨q,hq,rfl⟩,ht⟩:=h
  rintro z ⟨v,hv,rfl⟩
  exact Metric.mem_thickening_iff.mpr
    ⟨rwComplexPoint q,ht,(rwCell_diameter hδ hv hq).trans (by linarith)⟩

/-- Exact physical dyadic coarse-configuration refinement. Every coarse
pair actually intersects, every row has exactly the same positive count,
and every arbitrary subset of retained coarse pairs lifts with exactly
the same multiplicity. The loss is explicit logarithmic. -/
theorem rw_nice_coarse_physical {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)
    (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(M:ℕ)(hM:0<M)
    (hFine:∀p∈R.image Prod.fst,(R.filter (fun x=>x.1=p)).card=M)
    (hInc:∀x∈R,rwIncident δ x.1 x.2):
    ∃R'⊆R,∃b t:ℕ,0<b∧0<t∧
      R.card≤(2*(Nat.log 2 R.card+1))^5*R'.card∧
      let k:((ℤ×ℤ)×(ℤ×ℤ))→((ℤ×ℤ)×(ℤ×ℤ)):=fun x=>(rwParent S x.1,rwParent S x.2)
      let W:=R'.image k
      (∀x∈W,rwIncident ((S:ℝ)*δ) x.1 x.2)∧
      (∀W'⊆W,(R'.filter (fun x=>k x∈W')).card=b*W'.card)∧
      (∀p∈W.image Prod.fst,(W.filter (fun w=>w.1=p)).card=t)∧
      ∀p∈W.image Prod.fst,∀V:Finset (ℤ×ℤ),∀a:ℝ,0≤a→
        (∀q∈R.image Prod.fst,((R.filter (fun x=>x.1=q∧rwParent S x.2∈V)).card:ℝ)≤a*(M:ℝ))→
        ((W.filter (fun w=>w.1=p∧w.2∈V)).card:ℝ)≤
          ((2*(Nat.log 2 R.card+1):ℕ):ℝ)^5*a*(t:ℝ):=by
  obtain ⟨R',hR',b,t,hb,ht,hLoss,hLift,hDeg,hCount⟩:=
    rw_coarse_counting_refinement R (rwParent S) (rwParent S) M hM hFine
  refine ⟨R',hR',b,t,hb,ht,hLoss,?_,hLift,hDeg,hCount⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  exact rwIncident_parent hδ hS (hInc y (hR' hy))

end
end R532
