module
public import R533.ActualMissingBranchLip

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem cosineWeight_abs_le_one {m:ℕ}(w:Fin m→ℝ)(hw:probabilityWeights w)(x:Fin m→ℝ):
    |cosineWeight w x|≤1:=by
  unfold cosineWeight
  calc
    _≤∑i,|w i*cos (x i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,w i:=by
      apply Finset.sum_le_sum
      intro i _
      rw[abs_mul,abs_of_nonneg (hw.1 i)]
      exact mul_le_of_le_one_right (hw.1 i) (Real.abs_cos_le_one _)
    _=1:=hw.2

theorem missing_negative_variation_bound {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(j:Fin m)
    (hj:k j=0)(hsupp:∀i,i≠j→k i≠0){g:ℤ}(hg:0<g)(hb:b j=g)
    (hD:(relationLength k:ℝ)/2≤transverseDistance k b)
    (γ:ℝ)(hγ:0<γ)(s:ℝ)
    (havg:missingAverage (g:ℝ) (relationDot b (branchCenter k 1)) s≤cos (π/relationLength k)-γ):
    ∃d:ℝ,|d|≤1/sin (π/relationLength k)∧
      ∀x:Fin m→ℝ,phaseCongruent (relationDot k x) π→phaseCongruent (relationDot b x) s→
      -cosineWeight (relationWeight k) x-d*missingShiftSine k x+cos (x j)≤
        -γ+(6+1/sin (π/relationLength k))*transverseDistance k b*√(twoBranchSq k x):=by
  let l:ℝ:=relationLength k
  let θ:=π/l
  let c:=cos θ
  let h:=sin θ
  let A:=1/h
  let D:=transverseDistance k b
  let α:=relationDot b (branchCenter k 1)
  let Cp:=cos (circularDistance (s-α)/(g:ℝ))
  let Cm:=cos (circularDistance (s+α)/(g:ℝ))
  let d:ℝ:=(Cp-Cm)/(2*h)
  have hL:4≤l:=by unfold l;exact_mod_cast hl
  have hθ:=branch_theta_pos k hl
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith[hθ.2.1,Real.pi_pos])
  have hA:0<A:=by unfold A;positivity
  have hD1:1≤D:=by change l/2≤D at hD;linarith
  have hCp:|Cp|≤1:=Real.abs_cos_le_one _
  have hCm:|Cm|≤1:=Real.abs_cos_le_one _
  have hd:|d|≤A:=by
    unfold d A
    rw[abs_div,abs_of_pos (by positivity : 0<2*h)]
    apply (div_le_iff₀ (by positivity : 0<2*h)).2
    have hEq:1/h*(2*h)=2:=by field_simp <;> ring
    rw[hEq]
    exact (abs_sub Cp Cm).trans (by linarith)
  have hdh:d*h=(Cp-Cm)/2:=by unfold d;field_simp
  have hAvg:(Cp+Cm)/2≤c-γ:=havg
  refine ⟨d,hd,fun x h1 h2=>?_⟩
  let F:=cosineWeight (relationWeight k) x
  let S:=missingShiftSine k x
  let Z:=√(twoBranchSq k x)
  have hZ:0≤Z:=Real.sqrt_nonneg _
  obtain ⟨e,he,hE⟩:=twoBranchSq_attained k x
  have hLi:=branch_value_near k hl e he x
  rw[hE] at hLi
  change |F-c|≤Z∧|S-e*h|≤Z at hLi
  by_cases hSmall:Z≤θ
  · have hS':√(branchSq k e x)≤θ:=by rw[hE];exact hSmall
    have hRoot:=missing_branch_root_upper k b hl j hj hsupp hg hb e he x s h1 h2 hS'
    rw[hE] at hRoot
    change cos (x j)≤cos (circularDistance (s-e*α)/(g:ℝ))+D*Z at hRoot
    have hBase:-c-d*(e*h)+cos (circularDistance (s-e*α)/(g:ℝ))≤-γ:=by
      rcases he with rfl|rfl
      · simp only[one_mul] at *
        linarith[hdh,hAvg]
      · simp only[neg_one_mul,sub_neg_eq_add] at *
        linarith[hdh,hAvg]
    have hDev:-d*(S-e*h)≤A*Z:=by
      calc
        _≤|-d*(S-e*h)|:=le_abs_self _
        _=|d| * |S-e*h|:=by rw[abs_mul,abs_neg]
        _≤A*Z:=mul_le_mul hd hLi.2 (abs_nonneg _) hA.le
    have hFD:-F≤-c+Z:=by linarith[(abs_le.mp hLi.1).1]
    have hu:(1+A)*Z≤(1+A)*D*Z:=by
      nlinarith[mul_le_mul_of_nonneg_right hD1 (show 0≤(1+A)*Z by positivity)]
    have hv:(2+A)*D*Z≤(6+A)*D*Z:=by
      have H:=mul_le_mul_of_nonneg_right (show 2+A≤6+A by linarith) (show 0≤D*Z by positivity)
      linarith
    change -F-d*S+cos (x j)≤-γ+(6+A)*D*Z
    linarith
  · have hF:=cosineWeight_abs_le_one (relationWeight k) (relationWeight_probability k (by omega)) x
    have hS:=missingShiftSine_abs k (by omega) x
    change |F|≤1 at hF
    change |S|≤1 at hS
    have hG:-F-d*S+cos (x j)≤2+A:=by
      have H:-d*S≤A:=by
        calc
          _≤|-d*S|:=le_abs_self _
          _=|d| * |S|:=by rw[abs_mul,abs_neg]
          _≤A*1:=mul_le_mul hd hS (abs_nonneg _) hA.le
          _=A:=mul_one _
      linarith[(abs_le.mp hF).1,Real.cos_le_one (x j)]
    have hγ2:γ≤2:=by
      linarith[(abs_le.mp hCp).1,(abs_le.mp hCm).1,Real.cos_le_one θ]
    have hBig:D*Z≥1:=by
      have hZθ:θ<Z:=lt_of_not_ge hSmall
      have hD':l/2≤D:=hD
      have hProduct:(l/2)*θ≤D*Z:=mul_le_mul hD' hZθ.le hθ.1.le (by linarith)
      have he:(l/2)*θ=π/2:=by unfold θ;field_simp
      rw[he] at hProduct
      linarith[Real.pi_gt_three]
    have hBig':6+A≤(6+A)*D*Z:=by
      nlinarith[mul_le_mul_of_nonneg_left hBig (show 0≤6+A by positivity)]
    change -F-d*S+cos (x j)≤-γ+(6+A)*D*Z
    linarith

end
end R533.Actual
