module
public import R532.ActualSPAmpPenalty
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spSum_prod_double {I J P Q:Type*}[Fintype I][Fintype J][Fintype P][Fintype Q]
    (f:I→J→P→Q→ℝ):
    (∑p:I × P,∑q:J × Q,f p.1 q.1 p.2 q.2)=
      ∑i:I,∑j:J,∑p:P,∑q:Q,f i j p q:=by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

theorem spAmp_order {L:SPAmpLayer}{rest:List SPAmpLayer}
    {A:Fin L.degree→SPAmpTree rest}{leafCount:ℕ}
    (hA:spAmpGood leafCount (.node L rest A))(hD:0≤ L.diameter)(hG:4*L.diameter+1<L.separation):
    ∀i<L.degree,∀j<L.degree,i<j→∀x∈spAmpChildCarrier A i,∀y∈spAmpChildCarrier A j,(x:ℝ)+1<(y:ℝ):=by
  obtain ⟨_,a,hC,hW⟩:=hA
  intro i hi j hj hij x hx y hy
  exact spProjectionCenters_order hD hG (spAmpChildCarrier A) a (Finset.range L.degree)
    (fun i hi j hj=>hC i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
    (fun i hi=>hW i (Finset.mem_range.mp hi)) i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hij x hx y hy

/-- Actual multi-layer expansion on the same slope: the positive
weight for each ordered pair of leaf paths is the product of the
actual local weights along precisely those paths. -/
theorem spAmp_projection_expand {sh:List SPAmpLayer}(A B:SPAmpTree sh){leafCount:ℕ}
    (hA:spAmpGood leafCount A)(hB:spAmpGood leafCount B)
    (hGeom:∀L∈sh,0≤ L.diameter∧4*L.diameter+1<L.separation){c:ℝ}(hc:0≤c):
    (∑p:SPPath sh,∑q:SPPath sh,spAmpWeight c A B p q*
      ((spProjectedCells c (spAmpLeaf A p) (spAmpLeaf B q)).card:ℝ))≤
      (spProjectedCells c (spAmpCarrier A) (spAmpCarrier B)).card:=by
  induction sh with
  |nil=>
    cases A
    cases B
    simp [spAmpWeight,spAmpLeaf,spAmpCarrier,SPPath]
  |cons L rest ih=>
    cases A with
    |node _ _ A=>
      cases B with
      |node _ _ B=>
        have hLayer:=hGeom L (by simp)
        have hOrderA:=spAmp_order hA hLayer.1 hLayer.2
        have hOrderB:=spAmp_order hB hLayer.1 hLayer.2
        have hRec(i j:Fin L.degree):
            (∑p:SPPath rest,∑q:SPPath rest,spAmpWeight c (A i) (B j) p q*
              ((spProjectedCells c (spAmpLeaf (A i) p) (spAmpLeaf (B j) q)).card:ℝ))≤
              (spProjectedCells c (spAmpCarrier (A i)) (spAmpCarrier (B j))).card:=
          ih (A i) (B j) (hA.1 i) (hB.1 j) (fun K hK=>hGeom K (List.mem_cons_of_mem _ hK))
        have hLocal: (∑i:Fin L.degree,∑j:Fin L.degree,
            spBlockWeight L.M L.R c (spAmpChildCarrier A) (spAmpChildCarrier B) (i.val,j.val)*
              ((spProjectedCells c (spAmpCarrier (A i)) (spAmpCarrier (B j))).card:ℝ))≤
            (spProjectedCells c (spAmpCarrier (.node L rest A)) (spAmpCarrier (.node L rest B))).card:=by
          have H:=spBlock_projection_lower L.M_pos L.R_pos hc (spAmpChildCarrier A) (spAmpChildCarrier B) hOrderA hOrderB
          rw [spAmpCarrier_node,spAmpCarrier_node]
          change _≤((spProjectedCells c (spAllUnion L.degree (spAmpChildCarrier A)) (spAllUnion L.degree (spAmpChildCarrier B))).card:ℝ)
          change _≤((spProjectedCells c (spAllUnion L.degree (spAmpChildCarrier A)) (spAllUnion L.degree (spAmpChildCarrier B))).card:ℝ) at H
          rw [Finset.sum_product] at H
          change (∑i∈Finset.range L.degree,∑j∈Finset.range L.degree,
            spBlockWeight L.M L.R c (spAmpChildCarrier A) (spAmpChildCarrier B) (i,j)*
            ((spProjectedCells c (spAmpChildCarrier A i) (spAmpChildCarrier B j)).card:ℝ))≤ _ at H
          simpa only [Finset.sum_range,spAmpChildCarrier_fin] using H
        change (∑p:Fin L.degree × SPPath rest,∑q:Fin L.degree × SPPath rest,
          spBlockWeight L.M L.R c (spAmpChildCarrier A) (spAmpChildCarrier B) (p.1.val,q.1.val)*
          spAmpWeight c (A p.1) (B q.1) p.2 q.2*
          ((spProjectedCells c (spAmpLeaf (A p.1) p.2) (spAmpLeaf (B q.1) q.2)).card:ℝ))≤ _
        rw [spSum_prod_double (fun (i j:Fin L.degree) (p q:SPPath rest)=>
          spBlockWeight L.M L.R c (spAmpChildCarrier A) (spAmpChildCarrier B) (i.val,j.val)*
          spAmpWeight c (A i) (B j) p q*((spProjectedCells c (spAmpLeaf (A i) p) (spAmpLeaf (B j) q)).card:ℝ))]
        apply le_trans _ hLocal
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        simp_rw [mul_assoc]
        simp_rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hRec i j) (spBlockWeight_nonneg _ _ _ _ _ _)

end
end R532
