module
public import R533.ActualFullSupportCircular

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def fullDeltaEnergy {m:ℕ}(k:Fin m→ℤ)(Δ:Fin m→ℝ):ℝ:=∑i,(Δ i)^2/relationWeight k i
def fullBeta {m:ℕ}(k b:Fin m→ℤ)(Δ:Fin m→ℝ):ℝ:=
  tan (π/(relationLength k:ℝ))*(∑i,fullB0 k b i*(fullSign k i*Δ i/relationWeight k i))
def fullZStar {m:ℕ}(k:Fin m→ℤ)(Δ:Fin m→ℝ)(e:ℝ):Fin m→ℝ:=
  fun i=> -e*tan (π/(relationLength k:ℝ))*(fullSign k i*Δ i/relationWeight k i)

def fullBranchQuadratic {m:ℕ}(k:Fin m→ℤ)(Δ:Fin m→ℝ)(T e:ℝ)(z:Fin m→ℝ):ℝ:=
  cos (π/(relationLength k:ℝ))-e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)-
  e*sin (π/(relationLength k:ℝ))*(∑i,fullSign k i*Δ i*z i)-
  cos (π/(relationLength k:ℝ))/2*(∑i,relationWeight k i*(z i)^2)

def fullBranchValue {m:ℕ}(k b:Fin m→ℤ)(Δ:Fin m→ℝ)(T s e:ℝ):ℝ:=
  cos (π/(relationLength k:ℝ))-e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)+
  cos (π/(relationLength k:ℝ))/2*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ-
  cos (π/(relationLength k:ℝ))/(2*fullM k b)*(circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2

theorem fullZStar_tangent {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (Δ:Fin m→ℝ)(hΔ:∑i,Δ i=0)(e:ℝ):relationDot k (fullZStar k Δ e)=0:=by
  unfold relationDot fullZStar
  have he(i:Fin m):(k i:ℝ)*(-e*tan (π/(relationLength k:ℝ))*(fullSign k i*Δ i/relationWeight k i))=
    (-(relationLength k:ℝ)*e*tan (π/(relationLength k:ℝ)))*Δ i:=by
    rw[fullK_eq_weight_sign k hl i]
    have hs:=fullSign_sq k hk i
    field_simp [ne_of_gt (fullWeight_pos k hl hk i)]
    ring_nf
    rw[hs]
    ring
  simp_rw[he,←Finset.mul_sum,hΔ,mul_zero]

theorem fullZStar_transverse {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (Δ:Fin m→ℝ)(hΔ:∑i,Δ i=0)(e:ℝ):relationDot b (fullZStar k Δ e)= -e*fullBeta k b Δ:=by
  rw[←fullB0_eval k b _ (fullZStar_tangent k hl hk Δ hΔ e)]
  unfold fullZStar fullBeta
  rw[show -e*(tan (π/(relationLength k:ℝ))*(∑i,fullB0 k b i*(fullSign k i*Δ i/relationWeight k i)))=
    (-e*tan (π/(relationLength k:ℝ)))*(∑i,fullB0 k b i*(fullSign k i*Δ i/relationWeight k i)) by ring,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fullBeta_cauchy {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(Δ:Fin m→ℝ):
    (fullBeta k b Δ)^2≤fullM k b*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ:=by
  have H:=fullM_weighted_cauchy k b hl hk (fun i=>fullSign k i*Δ i/relationWeight k i)
  have he(i:Fin m):relationWeight k i*(fullSign k i*Δ i/relationWeight k i)^2=(Δ i)^2/relationWeight k i:=by
    rw[div_pow,mul_pow,fullSign_sq k hk i,one_mul]
    field_simp [ne_of_gt (fullWeight_pos k hl hk i)]
  simp_rw[he] at H
  unfold fullBeta fullDeltaEnergy
  rw[mul_pow]
  nlinarith[mul_le_mul_of_nonneg_left H (sq_nonneg (tan (π/(relationLength k:ℝ))))]

theorem fullBranch_complete_square {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (Δ z:Fin m→ℝ)(T e:ℝ)(he:e=1∨e= -1):
    fullBranchQuadratic k Δ T e z=
      cos (π/(relationLength k:ℝ))-e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)+
      cos (π/(relationLength k:ℝ))/2*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ-
      cos (π/(relationLength k:ℝ))/2*(∑i,relationWeight k i*(z i-fullZStar k Δ e i)^2):=by
  let θ:=π/(relationLength k:ℝ)
  have hc:0<cos θ:=(branch_theta_pos k hl).2.2
  have he2:e^2=1:=by rcases he with rfl|rfl <;> norm_num
  have H(i:Fin m):relationWeight k i*(z i-fullZStar k Δ e i)^2=
    relationWeight k i*(z i)^2+2*e*tan θ*(fullSign k i*Δ i*z i)+
    (tan θ)^2*((Δ i)^2/relationWeight k i):=by
    unfold fullZStar
    change relationWeight k i*(z i-(-e*tan θ*(fullSign k i*Δ i/relationWeight k i)))^2=_
    have hs:=fullSign_sq k hk i
    field_simp [ne_of_gt (fullWeight_pos k hl hk i)]
    ring_nf
    rw[he2,hs]
    ring
  unfold fullBranchQuadratic fullDeltaEnergy
  simp_rw[H,Finset.sum_add_distrib,←Finset.mul_sum]
  change _=cos θ-e*sin θ*T/(relationLength k:ℝ)+cos θ/2*(tan θ)^2*(∑i,Δ i^2/relationWeight k i)-
    cos θ/2*((∑i,relationWeight k i*z i^2)+2*e*tan θ*(∑i,fullSign k i*Δ i*z i)+(tan θ)^2*(∑i,Δ i^2/relationWeight k i))
  rw[Real.tan_eq_sin_div_cos]
  field_simp [hc.ne'] <;> ring

theorem fullBranch_quadratic_upper {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(Δ z:Fin m→ℝ)(hΔ:∑i,Δ i=0)(T s e:ℝ)(he:e=1∨e= -1)
    (hz:relationDot k z=0)(hb:phaseCongruent (relationDot b z) (s-e*fullAlpha k b)):
    fullBranchQuadratic k Δ T e z≤fullBranchValue k b Δ T s e:=by
  let y:Fin m→ℝ:=fun i=>z i-fullZStar k Δ e i
  have hY:relationDot k y=0:=by
    unfold relationDot y
    simp_rw[mul_sub,Finset.sum_sub_distrib]
    change relationDot k z-relationDot k (fullZStar k Δ e)=0
    rw[hz,fullZStar_tangent k hl hk Δ hΔ e,sub_self]
  have hB:relationDot b y=relationDot b z+e*fullBeta k b Δ:=by
    unfold relationDot y
    simp_rw[mul_sub,Finset.sum_sub_distrib]
    change relationDot b z-relationDot b (fullZStar k Δ e)=_
    rw[fullZStar_transverse k b hl hk Δ hΔ e]
    unfold relationDot
    ring
  obtain ⟨j,hj⟩:=hb
  have hCong:phaseCongruent (relationDot b y) (s-e*(fullAlpha k b-fullBeta k b Δ)):=by
    refine ⟨j,?_⟩
    rw[hB,hj]
    ring
  have hDist:circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ))≤|relationDot b y|:=by
    rw[←circularDistance_congruent hCong]
    exact (circularDistance_isLeast _).2 ⟨0,by simp⟩
  have hC:=fullM_weighted_cauchy k b hl hk y
  rw[fullB0_eval k b y hY] at hC
  have hsq:=pow_le_pow_left₀ (circularDistance_bounds _).1 hDist 2
  rw[sq_abs] at hsq
  have hD:(circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2/fullM k b≤
      ∑i,relationWeight k i*(y i)^2:=(div_le_iff₀ hM).2 (by
        calc _≤fullM k b*(∑i,relationWeight k i*(y i)^2):=hsq.trans hC
             _=_:=mul_comm _ _)
  rw[fullBranch_complete_square k hl hk Δ z T e he]
  unfold fullBranchValue
  have hc:0<cos (π/(relationLength k:ℝ)):=(branch_theta_pos k hl).2.2
  have h:cos (π/(relationLength k:ℝ))/2*((circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2/fullM k b)≤
    cos (π/(relationLength k:ℝ))/2*(∑i,relationWeight k i*(y i)^2):=mul_le_mul_of_nonneg_left hD (by positivity)
  change _≤_ at h
  have heq:cos (π/(relationLength k:ℝ))/2*((circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2/fullM k b)=
      cos (π/(relationLength k:ℝ))/(2*fullM k b)*(circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2:=by field_simp <;> ring
  rw[heq] at h
  unfold y at h
  linarith

end
end R533.Actual
