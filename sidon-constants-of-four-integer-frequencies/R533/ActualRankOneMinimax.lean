module
public import R533.ActualRankOneRepeat

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def probabilityWeights {m:ℕ}(w:Fin m→ℝ):Prop:=(∀i,0≤w i)∧∑i,w i=1

theorem relationWeight_probability {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k):
    probabilityWeights (relationWeight k):=by
  have hR:0<(relationLength k:ℝ):=by exact_mod_cast hl
  refine ⟨fun i=>div_nonneg (by positivity) hR.le,?_⟩
  unfold relationWeight
  rw[←Finset.sum_div,←Nat.cast_sum]
  change (relationLength k:ℝ)/relationLength k=1
  exact div_self hR.ne'

/-- The equal-angle construction realizes every relation right-side
modulo 2π and simultaneously bounds every coordinate cosine. -/
theorem rank_one_equal_angle {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(t:ℝ):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t ∧
      ∀i,cos (π/relationLength k)≤cos (x i) :=by
  let r:=wrappedAngle t
  let L:ℝ:=relationLength k
  have hL:0<L:=by unfold L; exact_mod_cast (show 0<relationLength k by omega)
  let x:Fin m→ℝ:=fun i=>angleSign (k i)*(r/L)
  have hr:|r|≤π:=abs_le.mpr (wrappedAngle_mem t)
  have hd:relationDot k x=r:=by
    unfold relationDot x
    simp_rw[←mul_assoc,angleSign_mul,←Finset.sum_mul,←Nat.cast_sum]
    change L*(r/L)=r
    field_simp
  refine ⟨x,?_,?_⟩
  · rw[hd]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) t,?_⟩
    unfold r
    rw[wrappedAngle_eq]
    push_cast
    ring
  · intro i
    have hpi:π/L≤π:=div_le_self Real.pi_pos.le (by unfold L; exact_mod_cast (show 1≤relationLength k by omega))
    have hxi:|x i|≤π/L:=by
      unfold x
      rw[abs_mul,abs_div,abs_of_pos hL]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hL.le) (angleSign_abs_le _)).trans
        (div_le_div_of_nonneg_right hr hL.le)
    rw[←Real.cos_abs (x i)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi hxi

theorem rank_one_uniform_lower {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(t:ℝ):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t ∧
      cos (π/relationLength k)≤cosineWeight w x:=by
  obtain ⟨x,hx,hc⟩:=rank_one_equal_angle k hl t
  refine ⟨x,hx,?_⟩
  unfold cosineWeight
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (hc i) (hw.1 i))
  rw[←Finset.sum_mul,hw.2,one_mul] at h
  exact h

/-- Exact sharp minimax on the genuine integer one-row phase congruence,
with no assumption on the weights other than membership in the simplex. -/
def rankOneGuaranteedSet {m:ℕ}(k:Fin m→ℤ):Set ℝ:=
  {c|∀w:Fin m→ℝ,probabilityWeights w→∀t:ℝ,
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t ∧ c≤cosineWeight w x}

theorem rank_one_exact_minimax {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    IsGreatest (rankOneGuaranteedSet k) (cos (π/relationLength k)):=by
  refine ⟨rank_one_uniform_lower k hl,?_⟩
  intro c hc
  obtain ⟨x,hx,hc'⟩:=hc (relationWeight k) (relationWeight_probability k (by omega)) π
  exact hc'.trans (relation_repeated_upper k hl x hx).1

theorem rank_one_extremal_attainment {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) π ∧
      cosineWeight (relationWeight k) x=cos (π/relationLength k):=by
  obtain ⟨x,hx,hx'⟩:=rank_one_uniform_lower k hl (relationWeight k)
    (relationWeight_probability k (by omega)) π
  exact ⟨x,hx,le_antisymm (relation_repeated_upper k hl x hx).1 hx'⟩

theorem rank_one_exact_and_rigid {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    IsGreatest (rankOneGuaranteedSet k) (cos (π/relationLength k)) ∧
    (∃x:Fin m→ℝ,phaseCongruent (relationDot k x) π ∧
      cosineWeight (relationWeight k) x=cos (π/relationLength k)) ∧
    ∀x:Fin m→ℝ,phaseCongruent (relationDot k x) π →
      cosineWeight (relationWeight k) x≤cos (π/relationLength k) ∧
      (cosineWeight (relationWeight k) x=cos (π/relationLength k)→
        (∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*(π/relationLength k)))∨
        (∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k))))) :=
  ⟨rank_one_exact_minimax k hl,rank_one_extremal_attainment k hl,relation_repeated_upper k hl⟩
end
end R533.Actual
