module
public import R533.ActualLocalCosineCurvature
public import R533.ActualShortestLattice

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

def branchCenter {m:ℕ}(k:Fin m→ℤ)(e:ℝ):Fin m→ℝ:=
  fun i=>e*(angleSign (k i)*(π/relationLength k))

def branchDeviation {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ):Fin m→ℝ:=
  fun i=>if k i=0 then 0 else x i-branchCenter k e i

def branchSq {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ):ℝ:=
  ∑i,(branchDeviation k e x i)^2

theorem branchSq_nonneg {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ):0≤branchSq k e x:=by
  unfold branchSq;positivity

theorem branchSq_continuous {m:ℕ}(k:Fin m→ℤ)(e:ℝ):Continuous (branchSq k e):=by
  unfold branchSq
  apply continuous_finsetSum
  intro i _
  unfold branchDeviation
  split_ifs <;> fun_prop

theorem branchDeviation_abs_bound {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ)(i:Fin m):
    |branchDeviation k e x i|≤√(branchSq k e x):=by
  have h: (branchDeviation k e x i)^2≤branchSq k e x:=
    Finset.single_le_sum (f:=fun j=>(branchDeviation k e x j)^2) (fun _ _=>sq_nonneg _) (mem_univ i)
  exact (Real.le_sqrt (abs_nonneg _) (branchSq_nonneg k e x)).2 (by rw[sq_abs];exact h)

theorem relationDot_branchCenter {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(e:ℝ):
    relationDot k (branchCenter k e)=e*π:=by
  unfold relationDot branchCenter
  have h(i:Fin m):(k i:ℝ)*(e*(angleSign (k i)*(π/relationLength k)))=
      e*((k i:ℝ)*(angleSign (k i)*(π/relationLength k))):=by ring
  simp_rw[h,←Finset.mul_sum]
  exact congrArg (e*·) (relationDot_equal_angle_exact k hl)

theorem relationDot_branchDeviation {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ):
    relationDot k (branchDeviation k e x)=relationDot k x-relationDot k (branchCenter k e):=by
  unfold relationDot
  rw[←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:k i=0
  · simp[h,branchDeviation]
  · simp[branchDeviation,h];ring

theorem relationDot_branchDeviation_bound {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(x:Fin m→ℝ):
    |relationDot k (branchDeviation k e x)|≤(relationLength k:ℝ)*√(branchSq k e x):=by
  unfold relationDot
  calc
    _≤∑i,|(k i:ℝ)*branchDeviation k e x i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,|(k i:ℝ)| *√(branchSq k e x):=by
      apply Finset.sum_le_sum
      intro i _
      rw[abs_mul]
      exact mul_le_mul_of_nonneg_left (branchDeviation_abs_bound k e x i) (abs_nonneg _)
    _=_:=by rw[←Finset.sum_mul,←relationLength_real]

theorem relationDot_branchDeviation_zero {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(e:ℝ)
    (he:e=1∨e= -1)(x:Fin m→ℝ)(hx:phaseCongruent (relationDot k x) π)
    (hSmall:√(branchSq k e x)≤π/relationLength k):
    relationDot k (branchDeviation k e x)=0:=by
  obtain ⟨q,hq⟩:=hx
  have hL:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
  have hB:=relationDot_branchDeviation_bound k e x
  have hP: (relationLength k:ℝ)*√(branchSq k e x)≤π:=by
    have H:=mul_le_mul_of_nonneg_left hSmall hL.le
    rwa[mul_div_cancel₀ _ hL.ne'] at H
  rw[relationDot_branchDeviation,relationDot_branchCenter k hl,hq]
  rw[relationDot_branchDeviation,relationDot_branchCenter k hl,hq] at hB
  have heq:∃r:ℤ,π+(q:ℝ)*(2*π)-e*π=(r:ℝ)*(2*π):=by
    rcases he with rfl|rfl
    · exact ⟨q,by ring⟩
    · refine ⟨q+1,?_⟩;push_cast;ring
  obtain ⟨r,hr⟩:=heq
  rw[hr] at hB ⊢
  have h0:r=0:=by
    by_contra! h
    have H:1≤|r|:=Int.one_le_abs h
    have H':(1:ℝ)≤|(r:ℝ)|:=by exact_mod_cast H
    rw[abs_mul,abs_of_pos Real.two_pi_pos] at hB
    nlinarith[mul_le_mul_of_nonneg_right H' Real.two_pi_pos.le,Real.pi_pos]
  simp[h0]

theorem branchCenter_cos_sin {m:ℕ}(k:Fin m→ℤ)(e:ℝ)(he:e=1∨e= -1)(i:Fin m)(hi:k i≠0):
    cos (branchCenter k e i)=cos (π/relationLength k)∧
    sin (branchCenter k e i)=e*angleSign (k i)*sin (π/relationLength k):=by
  obtain h|h:=angleSign_cases (k i) hi <;> rcases he with rfl|rfl <;>
    simp[branchCenter,h,Real.cos_neg,Real.sin_neg]

theorem branch_linear_cancellation {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(e:ℝ)(he:e=1∨e= -1)
    (x:Fin m→ℝ):
    (∑i,relationWeight k i*sin (branchCenter k e i)*branchDeviation k e x i)=
      (e*sin (π/relationLength k)/relationLength k)*relationDot k (branchDeviation k e x):=by
  unfold relationDot
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:k i=0
  · simp[relationWeight,h]
  · rw[(branchCenter_cos_sin k e he i h).2]
    unfold relationWeight
    have hL:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
    field_simp
    have H:=natAbs_mul_angleSign (k i)
    linear_combination e*sin (π/relationLength k)*branchDeviation k e x i*H

end
end R533.Actual
