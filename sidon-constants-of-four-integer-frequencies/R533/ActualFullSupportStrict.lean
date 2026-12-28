module
public import R533.ActualMissingAverage

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem relationDot_congruent {m:ℕ}(b:Fin m→ℤ){x y:Fin m→ℝ}
    (h:∀i,phaseCongruent (x i) (y i)):
    phaseCongruent (relationDot b x) (relationDot b y):=by
  choose z hz using h
  refine ⟨∑i,b i*z i,?_⟩
  unfold relationDot
  simp_rw[hz,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
  push_cast
  ring

theorem relationDot_equal_angle_exact {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    relationDot k (fun i=>angleSign (k i)*(π/relationLength k))=π:=by
  have hL:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
  unfold relationDot
  simp_rw[←mul_assoc,angleSign_mul,←Finset.sum_mul,←Nat.cast_sum]
  change (relationLength k:ℝ)*(π/relationLength k)=π
  field_simp

/-- The full-support first-row extremal points leave just two second
right sides. A genuine second right side excludes both, forcing strictness. -/
theorem actual_fullSupport_strict {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b)
    (hl:4≤relationLength k)(hsupp:∀i,k i≠0):
    actualCL (oneDimensionalRows (fourTuple A B H))<cos (π/relationLength k):=by
  have hK:∃i,k i≠0:=⟨0,hsupp 0⟩
  obtain ⟨lam,v,hD,hkv,hv,hbv⟩:=transverseDistance_dual k b hK
  have hpos:0<transverseDistance k b:=transverseDistance_pos k b hK (affineBasis_not_proportional h)
  let x₀:Fin 4→ℝ:=fun i=>angleSign (k i)*(π/relationLength k)
  let α:=relationDot b x₀
  let s:=if cos α=1 then π else 0
  have hs:cos s≠cos α:=by
    by_cases H:cos α=1 <;> norm_num[s,H] <;> exact Ne.symm H
  let φ:Fin 4→ℝ:=fun i=>x₀ i+((s-α)/transverseDistance k b)*v i
  have hkφ:relationDot k φ=π:=by
    unfold φ
    rw[relationDot_shift,hkv,mul_zero,add_zero]
    exact relationDot_equal_angle_exact k hl
  have hbφ:relationDot b φ=s:=by
    unfold φ
    rw[relationDot_shift,hbv]
    change α+(s-α)/transverseDistance k b*transverseDistance k b=s
    field_simp
    ring
  let n:=fourTuple A B H
  let w:=relationWeight k
  have hw:probabilityWeights w:=relationWeight_probability k (by omega)
  let S:Set ℝ:={z|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}
  have hC:BddBelow S:=by
    have H:=actual_two_row_bound hn h.1 hl hpos
    -- The actual c_L minimum is attained via the normalized coefficient simplex.
    rw[show S={z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
    exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg n a⟩
  have hg:=actualPhaseF_isGreatest (oneDimensionalRows n) w φ
  obtain ⟨x,hx,he⟩:=hg.1
  obtain ⟨h1,h2⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 h.1 φ x).1 ((oneDimensionalOrbit_eq n φ x).1 hx)
  rw[hkφ] at h1
  rw[hbφ] at h2
  have hR:=relation_repeated_upper k hl x h1
  have hStrict:cosineWeight w x<cos (π/relationLength k):=by
    apply lt_of_le_of_ne hR.1
    intro hEq
    rcases hR.2 hEq with H|H
    · have H':phaseCongruent (relationDot b x) α:=relationDot_congruent b (fun i=>H i (hsupp i))
      exact hs ((phaseCongruent_cos h2).symm.trans (phaseCongruent_cos H'))
    · have H':phaseCongruent (relationDot b x) (relationDot b (fun i=> -x₀ i)):=
        relationDot_congruent b (fun i=>H i (hsupp i))
      have he':relationDot b (fun i=> -x₀ i)= -α:=by
        unfold α relationDot
        simp_rw[mul_neg,Finset.sum_neg_distrib]
      rw[he'] at H'
      have hCos:=phaseCongruent_cos H'
      rw[Real.cos_neg] at hCos
      exact hs ((phaseCongruent_cos h2).symm.trans hCos)
  exact (csInf_le hC ⟨w,φ,hw,rfl⟩).trans_lt (he ▸ hStrict)
end
end R533.Actual
