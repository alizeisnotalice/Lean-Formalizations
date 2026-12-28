module
public import R533.ActualFullSupportWitness

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_localization_quantitative {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (B C0:ℝ)(hB:0≤B)(hC0:0≤C0):
    ∃C:ℝ,0<C∧∀(ρ:ℝ),0<ρ→∀(w:Fin m→ℝ),probabilityWeights w→
      (∀i,|w i-relationWeight k i|≤B*ρ)→∀y∈phaseCube m,phaseCongruent (relationDot k y) π→
      cos (π/(relationLength k:ℝ))-C0*ρ^2≤cosineWeight w y→
      ∃e:ℝ,(e=1∨e= -1)∧√(branchSq k e y)≤C*ρ:=by
  obtain ⟨K,hK,hCoerc⟩:=actual_two_branch_quadratic k hl
  let C:=1+((m:ℝ)*B+C0)/K
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun ρ hρ w hw hΔ y hy hY hNear=>?_⟩
  let Δ:Fin m→ℝ:=fun i=>w i-relationWeight k i
  let c:=cos (π/(relationLength k:ℝ))
  obtain ⟨e,he,hEq⟩:=twoBranchSq_attained k y
  let d:=√(branchSq k e y)
  have hd:0≤d:=Real.sqrt_nonneg _
  have hdsq:d^2=twoBranchSq k y:=by unfold d;rw[Real.sq_sqrt (branchSq_nonneg k e y),hEq]
  have hD(i:Fin m):|cos (y i)-c|≤d:=by
    unfold c
    rw[←(branchCenter_cos_sin k e he i (hk i)).1]
    have H:=abs_cos_sub_cos_le (y i) (branchCenter k e i)
    exact H.trans (by simpa[branchDeviation,hk i,d] using branchDeviation_abs_bound k e y i)
  have hsum:∑i,Δ i=0:=by simp[Δ,Finset.sum_sub_distrib,hw.2,(relationWeight_probability k (by omega)).2]
  have hPert:cosineWeight w y-cosineWeight (relationWeight k) y≤(m:ℝ)*B*ρ*d:=by
    have heq:cosineWeight w y-cosineWeight (relationWeight k) y=∑i,Δ i*(cos (y i)-c):=by
      unfold cosineWeight
      simp_rw[mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hsum,zero_mul,sub_zero]
      unfold Δ
      rw[←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw[heq]
    calc
      _≤∑i,|Δ i*(cos (y i)-c)|:=Finset.sum_le_sum fun i _=>le_abs_self _
      _≤∑i,B*ρ*d:=by
        apply Finset.sum_le_sum
        intro i _
        rw[abs_mul]
        exact mul_le_mul (hΔ i) (hD i) (abs_nonneg _) (by positivity)
      _=_:=by simp;ring
  have hCq:=hCoerc y hy hY
  rw[←hdsq] at hCq
  have H:K*d^2≤(m:ℝ)*B*ρ*d+C0*ρ^2:=by linarith
  refine ⟨e,he,?_⟩
  change d≤C*ρ
  by_contra! h
  have hC1:1≤C:=by unfold C;linarith[show 0≤((m:ℝ)*B+C0)/K by positivity]
  have hDρ:ρ<d:=lt_of_le_of_lt (by nlinarith) h
  have hDC:K*(C*ρ)<K*d:=mul_lt_mul_of_pos_left h hK
  have hKC:K*C=K+(m:ℝ)*B+C0:=by unfold C;field_simp <;> ring
  have h1:(m:ℝ)*B*ρ+C0*ρ<K*d:=by
    rw[←mul_assoc,hKC] at hDC
    nlinarith
  have h2:((m:ℝ)*B*ρ+C0*ρ)*d<K*d*d:=mul_lt_mul_of_pos_right h1 (hρ.trans hDρ)
  have h3:C0*ρ^2≤C0*ρ*d:=by
    nlinarith [mul_le_mul_of_nonneg_left hDρ.le (show 0≤C0*ρ by positivity)]
  nlinarith only [H,h2,h3]

theorem full_witness_positive_weights {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (Δ:Fin m→ℝ)(hΔ:∑i,Δ i=0)(B ρ:ℝ)(hb:∀i,|Δ i|≤B*ρ)
    (hSmall:B*ρ≤(relationLength k:ℝ)⁻¹):
    probabilityWeights (fun i=>relationWeight k i+Δ i):=by
  constructor
  · intro i
    have H:=fullWeight_lower k hl hk i
    have h:= (abs_le.mp (hb i)).1
    linarith
  · simp_rw[Finset.sum_add_distrib,(relationWeight_probability k (by omega)).2,hΔ,add_zero]

end
end R533.Actual
