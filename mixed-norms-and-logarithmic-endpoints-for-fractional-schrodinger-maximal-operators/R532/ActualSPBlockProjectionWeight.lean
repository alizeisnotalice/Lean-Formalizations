module
public import R532.ActualSPBlockInnerWeight
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spAllUnion (n:ℕ)(A:ℕ→Finset ℕ):Finset ℕ:=(Finset.range n).biUnion A

/-- Pointwise two-scale overlap for actual projected grid cells.
Both the coarse block overlap and the inner pair overlap are
genuine interval antichain estimates. -/
theorem spBlock_weight_pointwise {M R:ℕ}(hM:0<M)(hR:0<R){c:ℝ}(hc:0≤c)
    (A B:ℕ→Finset ℕ)(z:ℤ)
    (hA:∀i<R*M,∀j<R*M,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ))
    (hB:∀i<R*M,∀j<R*M,i<j→∀x∈B i,∀y∈B j,(x:ℝ)+1<(y:ℝ)):
    (∑p∈spProjectionActive c A B (Finset.range (R*M)) (Finset.range (R*M)) z,spBlockWeight M R c A B p)≤ 1:=by
  let I:=Finset.range (R*M)
  let P:=spProjectionActive c A B I I z
  let Z:=spProjectionActive c (fun g=>spBlockUnion M g A) (fun h=>spBlockUnion M h B)
      (Finset.range R) (Finset.range R) z
  let f(p:ℕ × ℕ):ℕ × ℕ:=(p.1/M,p.2/M)
  have hMaps:∀p∈P,f p∈Z:=by
    intro p hp
    obtain ⟨hpIJ,hz⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hpIJ
    have h1:p.1/M<R:=(Nat.div_lt_iff_lt_mul hM).2 (Finset.mem_range.mp hp1)
    have h2:p.2/M<R:=(Nat.div_lt_iff_lt_mul hM).2 (Finset.mem_range.mp hp2)
    have hA':A p.1⊆spBlockUnion M (p.1/M) A:=fun u hu=>Finset.mem_biUnion.mpr ⟨p.1,(spBlockIndices_mem hM).2 rfl,hu⟩
    have hB':B p.2⊆spBlockUnion M (p.2/M) B:=fun u hu=>Finset.mem_biUnion.mpr ⟨p.2,(spBlockIndices_mem hM).2 rfl,hu⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,Finset.mem_range.mpr h2⟩,spProjectedCells_mono hA' hB' hz⟩
  have hInner(q:ℕ × ℕ)(hq:q∈Z):(P.filter (fun p=>f p=q))=
      spProjectionActive c A B (spBlockIndices M q.1) (spBlockIndices M q.2) z:=by
    obtain ⟨hqR,hqz⟩:=Finset.mem_filter.mp hq
    obtain ⟨hq1,hq2⟩:=Finset.mem_product.mp hqR
    ext p
    constructor
    · intro hp
      obtain ⟨hpP,hpeq⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpIJ,hpz⟩:=Finset.mem_filter.mp hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(spBlockIndices_mem hM).2 (congrArg Prod.fst hpeq),(spBlockIndices_mem hM).2 (congrArg Prod.snd hpeq)⟩,hpz⟩
    · intro hp
      obtain ⟨hpIJ,hpz⟩:=Finset.mem_filter.mp hp
      obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hpIJ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨spBlockIndices_subrange (Finset.mem_range.mp hq1) hp1,spBlockIndices_subrange (Finset.mem_range.mp hq2) hp2⟩,hpz⟩,?_⟩
      exact Prod.ext ((spBlockIndices_mem hM).1 hp1) ((spBlockIndices_mem hM).1 hp2)
  have hZ:Z.card≤R+R+1:=by
    have H:=spProjectionActive_card hc (fun g=>spBlockUnion M g A) (fun h=>spBlockUnion M h B) 0 0 R R z
    have hI:Finset.Ico 0 R=Finset.range R:=by ext i;simp
    simp only [zero_add,hI] at H
    exact H (fun i hi j hj hij x hx y hy=>spBlockUnion_order hA i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij x hx y hy)
      (fun i hi j hj hij x hx y hy=>by
        have H:=spBlockUnion_order hB i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij x hx y hy
        exact_mod_cast (show (x:ℝ)≤ (y:ℝ) by linarith))
  have hSum:∑p∈P,spInnerWeight M c A B p≤ (Z.card:ℝ):=by
    rw [←Finset.sum_fiberwise_of_maps_to hMaps (spInnerWeight M c A B)]
    calc
      _≤ ∑_q∈Z,(1:ℝ):=Finset.sum_le_sum (fun q hq=>by
        rw [hInner q hq]
        exact spBlock_inner_sum hM (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
          (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2) hc A B z hA
          (fun i hi j hj hij x hx y hy=>by
            have H:=hB i hi j hj hij x hx y hy
            exact_mod_cast (show (x:ℝ)≤ (y:ℝ) by linarith)))
      _=_:=by simp
  change (∑p∈P,spBlockWeight M R c A B p)≤ 1
  unfold spBlockWeight
  rw [←Finset.mul_sum, mul_comm,←div_eq_mul_inv]
  have hZ':(Z.card:ℝ)≤(R:ℝ)+(R:ℝ)+1:=by exact_mod_cast hZ
  have hR':(1:ℝ)≤R:=by exact_mod_cast hR
  have hPos:0<4*(R:ℝ):=by positivity
  exact (div_le_one hPos).2 (by linarith only [hSum,hZ',hR'])

/-- One true quantitative amplification step: the projected
cardinality of the actual parent dominates the weighted projected
cardinalities of all its actual child pairs. -/
theorem spBlock_projection_lower {M R:ℕ}(hM:0<M)(hR:0<R){c:ℝ}(hc:0≤c)
    (A B:ℕ→Finset ℕ)
    (hA:∀i<R*M,∀j<R*M,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ))
    (hB:∀i<R*M,∀j<R*M,i<j→∀x∈B i,∀y∈B j,(x:ℝ)+1<(y:ℝ)):
    (∑p∈Finset.range (R*M) ×ˢ Finset.range (R*M),
      spBlockWeight M R c A B p*((spProjectedCells c (A p.1) (B p.2)).card:ℝ))≤
      (spProjectedCells c (spAllUnion (R*M) A) (spAllUnion (R*M) B)).card:=by
  let I:=Finset.range (R*M) ×ˢ Finset.range (R*M)
  let Z:=spProjectedCells c (spAllUnion (R*M) A) (spAllUnion (R*M) B)
  let F(p:ℕ × ℕ):Finset ℤ:=spProjectedCells c (A p.1) (B p.2)
  let W(p:ℕ × ℕ):ℝ:=spBlockWeight M R c A B p
  have hSub(p:ℕ × ℕ)(hp:p∈I):F p⊆Z:=by
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
    exact spProjectedCells_mono (fun x hx=>Finset.mem_biUnion.mpr ⟨p.1,hp1,hx⟩) (fun y hy=>Finset.mem_biUnion.mpr ⟨p.2,hp2,hy⟩)
  have hEq(p:ℕ × ℕ)(hp:p∈I):W p*((F p).card:ℝ)=∑z∈Z,if z∈F p then W p else 0:=by
    have H:Z.filter (fun z=>z∈F p)=F p:=by
      ext u
      exact ⟨fun hu=>(Finset.mem_filter.mp hu).2,fun hu=>Finset.mem_filter.mpr ⟨hSub p hp hu,hu⟩⟩
    rw [←Finset.sum_filter,H]
    simp [mul_comm]
  change (∑p∈I,W p*((F p).card:ℝ))≤ (Z.card:ℝ)
  rw [Finset.sum_congr rfl hEq,Finset.sum_comm]
  calc
    _≤ ∑_z∈Z,(1:ℝ):=Finset.sum_le_sum (fun z hz=>by
      rw [←Finset.sum_filter]
      exact spBlock_weight_pointwise hM hR hc A B z hA hB)
    _=_:=by simp

end
end R532
