module
public import R532.ActualDeletionProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace R532
open MeasureTheory Set
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem actualDeletionBudget_nonneg {c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam):
    0≤actualDeletionBudget c C lam:=by
  have hC0:1≤actualDeletionScaleConstant c C:=by
    unfold actualDeletionScaleConstant
    exact (one_le_div (lt_min hc hC)).2 ((min_le_right _ _).trans (by linarith))
  unfold actualDeletionBudget
  have hLog:=Real.log_nonneg hC0
  have hL:=Real.log_pos hLam
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  positivity

theorem actualNormalizedMeasure_probability {X:Type*}[MeasurableSpace X](μ:Measure X)
    (E:Set X)(h0:μ E≠0)(hfin:μ E≠⊤):
    IsProbabilityMeasure ((μ E)⁻¹ • μ.restrict E):=by
  constructor
  rw[Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 hfin

theorem actualNormalizedMeasure_mass {X:Type*}[MeasurableSpace X](μ:Measure X)
    (E:Set X)(h0:μ E≠0)(hfin:μ E≠⊤) {A:Set X}(hA:MeasurableSet A):
    μ (E∩A)=μ E*(((μ E)⁻¹ • μ.restrict E) A):=by
  rw[Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul,←mul_assoc,
    ENNReal.mul_inv_cancel h0 hfin,one_mul,inter_comm E A]

/-- Literal Lemma 4.1, in a fixed uniform constant depending only on the
    three stipulated geometric/kernel constants. All input sets and
    surviving row sets are actual Lebesgue measurable sets. -/
theorem actual_lemma4_1_fixed {c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam)
    (E:Set ℝ)(hE:MeasurableSet E)(hE0:volume E≠0)(hEfin:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(a:ℕ→ℝ)(ha:∀j,0<a j)
    (hStep:∀j,lam*a j≤a (j+1))(δ:ℝ)(hδ:0<δ)(hδ1:δ<1/8):
    let L:ℝ:=(volume E).toReal
    ∃S:ℕ→Set ℝ,(∀j,MeasurableSet (S j))∧(∀j,S j⊆E)∧
      (∑'j,volume (S j))≤ENNReal.ofReal (actualDeletionBudget c C lam*(1+Real.log (1/δ))^2*L)∧
      ∀j x,x∈E\S j→volume {y|y∈E\S j∧c*δ*(L*a j)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a j)}≤ENNReal.ofReal (δ*L):=by
  let L:ℝ:=(volume E).toReal
  let ν:Measure ℝ:=(volume E)⁻¹ • volume.restrict E
  letI:IsProbabilityMeasure ν:=actualNormalizedMeasure_probability volume E hE0 hEfin
  have hL:0<L:=ENNReal.toReal_pos hE0 hEfin
  have hμ:volume E=ENNReal.ofReal L:=(ENNReal.ofReal_toReal hEfin).symm
  let aa:=fun j=>L*a j
  have haa:∀j,0<aa j:=fun j=>mul_pos hL (ha j)
  have hStep':∀j,lam*aa j≤aa (j+1):=by
    intro j
    change lam*(L*a j)≤L*a (j+1)
    rw[←mul_assoc,mul_comm lam L,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hStep j) hL.le
  obtain ⟨hD,hSS⟩:=actual_time_deletion_probability_fixed ν T hT hc hC hLam
  obtain ⟨A,hA,hMass,hRow⟩:=hSS aa haa hStep' δ hδ hδ1
  let S:=fun j=>E∩A j
  have hm:∀j,volume (S j)=volume E*ν (A j):=fun j=>actualNormalizedMeasure_mass volume E hE0 hEfin (hA j)
  refine ⟨S,fun j=>hE.inter (hA j),fun j=>inter_subset_left,?_,?_⟩
  · simp_rw[hm]
    rw[ENNReal.tsum_mul_left]
    have HH:=mul_le_mul_right hMass (volume E)
    calc
      _≤volume E*ENNReal.ofReal (actualDeletionBudget c C lam*(1+Real.log (1/δ))^2):=HH
      _=ENNReal.ofReal (actualDeletionBudget c C lam*(1+Real.log (1/δ))^2*L):=by
        rw[hμ,mul_comm,←ENNReal.ofReal_mul (mul_nonneg hD (sq_nonneg _))]
  · intro j x hx
    have hxA:x∉A j:=fun h=>hx.2 ⟨hx.1,h⟩
    let R:Set ℝ:={y|c*δ*aa j≤dist (T y) (T x)∧dist (T y) (T x)≤C*δ⁻¹*aa j∧y∉A j}
    have hR:MeasurableSet R:=
      (measurableSet_le measurable_const (hT.dist measurable_const)).inter
      ((measurableSet_le (hT.dist measurable_const) measurable_const).inter (hA j).compl)
    have hEq:{y|y∈E\S j∧c*δ*(L*a j)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a j)}=E∩R:=by
      ext y
      change (y∈E ∧ y∉E∩A j) ∧ _ ∧ _ ↔ y∈E ∧ _ ∧ _ ∧ y∉A j
      rw[Real.dist_eq]
      dsimp[aa]
      simp only [mem_inter_iff]
      tauto
    rw[hEq,actualNormalizedMeasure_mass volume E hE0 hEfin hR]
    have H:ν R≤ENNReal.ofReal δ:=hRow j x hxA
    change volume E*ν R≤_
    calc
      _≤volume E*ENNReal.ofReal δ:=mul_le_mul_right H _
      _=ENNReal.ofReal (δ*L):=by rw[hμ,mul_comm,←ENNReal.ofReal_mul hδ.le]

theorem actual_lemma4_1 {c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam):
    ∃K:ℝ,0≤K∧∀(E:Set ℝ),MeasurableSet E→volume E≠0→volume E≠⊤→
    ∀(T:ℝ→ℝ),Measurable T→∀(a:ℕ→ℝ),(∀j,0<a j)→
      (∀j,lam*a j≤a (j+1))→∀δ:ℝ,0<δ→δ<1/8→
    let L:ℝ:=(volume E).toReal
    ∃S:ℕ→Set ℝ,(∀j,MeasurableSet (S j))∧(∀j,S j⊆E)∧
      (∑'j,volume (S j))≤ENNReal.ofReal (K*(1+Real.log (1/δ))^2*L)∧
      ∀j x,x∈E\S j→volume {y|y∈E\S j∧c*δ*(L*a j)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a j)}≤ENNReal.ofReal (δ*L):=
  ⟨actualDeletionBudget c C lam,actualDeletionBudget_nonneg hc hC hLam,
    fun E hE h0 hfin T hT a ha hStep δ hδ hδ1=>actual_lemma4_1_fixed hc hC hLam E hE h0 hfin T hT a ha hStep δ hδ hδ1⟩

end
end R532
