module
public import R529.ProductGate
public import R529.RegularFiberFinite

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

variable {n m k d:ℕ}

theorem actual_fixed_scaled_sample_area (hm:m+k=n)(Q:Fin m→Poly n)
    (A:RadialMatrix n d)(hA:IsUnit A)(p:Fin k→RowSample n d)
    (S:Set (Space n))(hS:MeasurableSet S)(hSub:S⊆polynomialRegular Q)
    {R a:ℝ}(hR:0≤R)(hRad:∀x∈S,‖x‖≤R)(ha:0≤a)(hd:0<d)(hsize:2*R*a≤d):
    (∫⁻x in S∩{x|rowGate A p x},
      ENNReal.ofReal (projectedDet (tangentPlane (polynomialFiberMap Q) hm x)
        (fun i=>sampleRow A a x.ofLp (p i))) ∂μHE[k])≤
      (2:ℝ≥0∞)^(k+1)*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)*
        (ENNReal.ofReal (6*(d:ℝ)))^k:=by
  let C:=fun i:Fin k=>rowMultiplierConst a (p i)
  have hC(i:Fin k):0≤C i:=by by_cases hi:(p i).1=0<;>simp [C,rowMultiplierConst,hi,ha]
  have he(x:Space n):
      ENNReal.ofReal (projectedDet (tangentPlane (polynomialFiberMap Q) hm x)
        (fun i=>sampleRow A a x.ofLp (p i)))=
      (∏i,ENNReal.ofReal (C i))*ENNReal.ofReal (projectedDet
        (tangentPlane (polynomialFiberMap Q) hm x) (fun i=>sampleRow A 1 x.ofLp (p i))) :=by
    have he0:(fun i=>sampleRow A a x.ofLp (p i))=
      fun i=>C i•sampleRow A 1 x.ofLp (p i):=funext fun i=>sampleRow_scale A a x.ofLp (p i)
    rw [he0,projectedDet_row_smul _ _ _ hC,ENNReal.ofReal_mul (prod_nonneg fun i _=>hC i),
      ENNReal.ofReal_prod_of_nonneg (fun i _=>hC i)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top (fun i _=>ENNReal.ofReal_ne_top))]
  apply (mul_le_mul' le_rfl (actual_fixed_sample_area hm Q A hA p S hS hSub R hR hRad)).trans
  rw [targetBox_volume p hR]
  push_cast
  calc
    _ = (2:ℝ≥0∞)^(k+1)*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)*
        ∏i:Fin k,(ENNReal.ofReal (C i)*(rowDegree (p i)+1:ℕ)*ENNReal.ofReal (2*targetRadius (p i) R)):=by
      push_cast
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ _:=by
      have hprod:(∏i:Fin k,(ENNReal.ofReal (C i)*(rowDegree (p i)+1:ℕ)*ENNReal.ofReal (2*targetRadius (p i) R)))≤
          (ENNReal.ofReal (6*(d:ℝ)))^k:=by
        rw [←show (∏i:Fin k,ENNReal.ofReal (6*(d:ℝ)))= (ENNReal.ofReal (6*(d:ℝ)))^k by simp]
        exact Finset.prod_le_prod' fun i _=>row_factor_numeric (p i) hR ha hd hsize
      push_cast at hprod ⊢
      exact mul_le_mul' le_rfl hprod

set_option backward.isDefEq.respectTransparency true in
lemma sampleGate_joint (A:RadialMatrix n d)(hA:IsUnit A):
    MeasurableSet {p:Space n×(Fin k→RowSample n d)|rowGate A p.2 p.1}:=by
  let X:=Space n×(Fin k→RowSample n d)
  have hi(i:Fin k):MeasurableSet {p:X|(p.2 i).1=0→
      |gaussianComponent A (p.2 i).2.1 (p.2 i).2.2 p.1|≤1}:=by
    have hT:Measurable (fun p:X=>(p.2 i).1):=measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    have hK:Continuous (fun p:Space n×(Coord n×CoeffSpace n d)=>gaussianComponent A p.2.1 p.2.2 p.1):=by
      unfold gaussianComponent
      exact ((radialEval_contDiff A hA).continuous.comp (continuous_fst.add
        ((PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).comp (continuous_fst.comp continuous_snd)))).inner
        (continuous_snd.comp continuous_snd)
    let j:X→Space n×(Coord n×CoeffSpace n d):=fun p=>(p.1,(p.2 i).2)
    have hj:Measurable j:=measurable_fst.prodMk
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
    have hM:Measurable (fun p:X=>gaussianComponent A (p.2 i).2.1 (p.2 i).2.2 p.1):=by
      change Measurable ((fun p:Space n×(Coord n×CoeffSpace n d)=>gaussianComponent A p.2.1 p.2.2 p.1) ∘ j)
      exact hK.measurable.comp hj
    have he:{p:X|(p.2 i).1=0→|gaussianComponent A (p.2 i).2.1 (p.2 i).2.2 p.1|≤1}=
        {p:X|(p.2 i).1≠0}∪{p:X| |gaussianComponent A (p.2 i).2.1 (p.2 i).2.2 p.1|≤1}:=by
      ext p;simp [imp_iff_not_or]
    rw [he]
    exact (measurableSet_eq_fun hT measurable_const).compl.union
      (measurableSet_le (continuous_abs.measurable.comp hM) measurable_const)
  have he:{p:X|rowGate A p.2 p.1}=⋂i:Fin k,
      {p:X|(p.2 i).1=0→|gaussianComponent A (p.2 i).2.1 (p.2 i).2.2 p.1|≤1}:=by
    ext p
    simp [rowGate,rowComponent]
    constructor <;> intro h i hi <;> simpa [hi] using h i hi
  rw [he]
  exact MeasurableSet.iInter hi

def rawFiberConstant (n k:ℕ):ℝ≥0∞:=
  (gaussianGateMass^k)⁻¹*(2:ℝ≥0∞)^(k+1)*(6:ℝ≥0∞)^k*(n+1:ℕ)^k

lemma rawFiberConstant_finite (n k:ℕ):rawFiberConstant n k<∞:=by
  unfold rawFiberConstant
  apply ENNReal.mul_lt_top
  · apply ENNReal.mul_lt_top
    · apply ENNReal.mul_lt_top
      · exact ENNReal.inv_lt_top.mpr (bot_lt_iff_ne_bot.mpr (pow_ne_zero k gaussianGateMass_pos.ne'))
      · exact ENNReal.pow_lt_top (by norm_num)
    · exact ENNReal.pow_lt_top (by norm_num)
  · exact ENNReal.pow_lt_top (by simp)

lemma rawFiberConstant_pos (n k:ℕ):0<rawFiberConstant n k:=by
  unfold rawFiberConstant
  have hi:0<(gaussianGateMass^k)⁻¹:=ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (gaussianGateMass_le_one.trans_lt ENNReal.one_lt_top).ne)
  refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos hi.ne' ?_).ne' ?_).ne' ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (by simp)

end
end R529
