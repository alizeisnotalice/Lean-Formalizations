module
public import R533.ActualFullSupportReflection

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem full_active_residual_bound {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(w Δ z x:Fin m→ℝ)(hw:probabilityWeights w)(hW:∀i,w i=relationWeight k i+Δ i)
    (hΔsum:∑i,Δ i=0)(hz:relationDot k z=0)(T e U E0 η:ℝ)(he:e=1∨e= -1)
    (hx:cosineWeight w x=U)(hX:∀i,phaseCongruent (fullBranchPoint k T e z i) (x i))
    (hErr:|cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z|≤E0)
    (hU:fullLeading k b-U≤E0)
    (hE:fullM k b*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ≤fullA k b^2+η)
    (hT:|2*fullM k b*sin (π/(relationLength k:ℝ))*T/
      (cos (π/(relationLength k:ℝ))*(relationLength k:ℝ))|≤3*η):
    (relationDot b z+e*fullBeta k b Δ)^2≤π^2+4*η+4*fullM k b/cos (π/(relationLength k:ℝ))*E0:=by
  let c:=cos (π/(relationLength k:ℝ))
  let h:=sin (π/(relationLength k:ℝ))
  let l:ℝ:=relationLength k
  let M:=fullM k b
  let E:=M*(tan (π/l))^2*fullDeltaEnergy k Δ
  let q:=relationDot b z+e*fullBeta k b Δ
  let a:=fullA k b
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hMp:0<M:=hM
  have hEq:cosineWeight w (fullBranchPoint k T e z)=U:=by
    rw[←hx]
    unfold cosineWeight
    exact Finset.sum_congr rfl fun i _=>by rw[phaseCongruent_cos (hX i)]
  rw[hEq] at hErr
  have hQuad:=fullBranch_residual_quadratic k b hl hk hM Δ z hΔsum hz T e he
  let J:=fullBranchQuadratic k Δ T e z
  let T':=2*M*h*T/(c*l)
  have H:fullLeading k b-2*E0≤J:=by linarith[(abs_le.mp hErr).2]
  have hEst:fullLeading k b-2*E0≤c-e*h*T/l+c/2*(tan (π/l))^2*fullDeltaEnergy k Δ-c/(2*M)*q^2:=H.trans hQuad
  have H':=mul_le_mul_of_nonneg_left hEst (show 0≤2*M/c by positivity)
  have heq:2*M/c*(c-e*h*T/l+c/2*(tan (π/l))^2*fullDeltaEnergy k Δ-c/(2*M)*q^2)=2*M-e*T'+E-q^2:=by
    unfold E T';field_simp [hc.ne',hMp.ne',hlp.ne'] <;> ring
  have heq':2*M/c*(fullLeading k b-2*E0)=2*M-(π^2-a^2)-4*M/c*E0:=by
    unfold fullLeading
    change 2*M/c*(c-c/(2*M)*(π^2-a^2)-2*E0)=_
    field_simp [hc.ne',hMp.ne'] <;> ring
  rw[heq,heq'] at H'
  change E≤a^2+η at hE
  change |T'|≤3*η at hT
  change q^2≤π^2+4*η+4*M/c*E0
  rcases he with rfl|rfl <;> linarith[(abs_le.mp hT).1,(abs_le.mp hT).2]

/-- Convert the directly estimated derivatives into the normalized contact
pattern used by the true first-variation and reflection receivers. -/
theorem full_contact_pattern_of_errors {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (w x z:Fin m→ℝ)(e d β β0 q R1 R2 R3 P Q:ℝ)(he:e=1∨e= -1)
    (hq:q=relationDot b z+e*β)(hβ:|β-β0|≤P)(hQ:|q-d*π|≤Q)
    (h1:|fullTauGradient k w x+e*sin (π/(relationLength k:ℝ))/(relationLength k:ℝ)|≤R1)
    (h2:|fullVGradient k b w x+cos (π/(relationLength k:ℝ))*q|≤R2)
    (h3:|fullBetaGradient k b x+e*cos (π/(relationLength k:ℝ))*relationDot b z|≤R3)
    (hR1:(relationLength k:ℝ)/sin (π/(relationLength k:ℝ))*R1≤1/24)
    (hR2:(R2+cos (π/(relationLength k:ℝ))*Q)/(cos (π/(relationLength k:ℝ))*π)≤1/24)
    (hR3:(R3+cos (π/(relationLength k:ℝ))*(P+Q))/(cos (π/(relationLength k:ℝ))*π)≤1/24):
    fullContactPattern k b w x β0 e d:=by
  let l:ℝ:=relationLength k
  let h:=sin (π/l)
  let c:=cos (π/l)
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi (branch_theta_pos k hl).1 (by linarith[(branch_theta_pos k hl).2.1,Real.pi_pos])
  have he2:e^2=1:=by rcases he with rfl|rfl <;> norm_num
  have hea:|e|=1:=by rcases he with rfl|rfl <;> norm_num
  constructor
  · unfold fullScaledGradient1
    change |-l/h*fullTauGradient k w x-e|≤_
    rw[show -l/h*fullTauGradient k w x-e= -(l/h)*(fullTauGradient k w x+e*h/l) by field_simp [hlp.ne',hh.ne'];ring,
      abs_mul,abs_neg,abs_of_pos (div_pos hlp hh)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hR1
  constructor
  · unfold fullScaledGradient2
    change |-1/(c*π)*fullVGradient k b w x-d|≤_
    have H:|fullVGradient k b w x+c*(d*π)|≤R2+c*Q:=by
      have heq:fullVGradient k b w x+c*(d*π)=(fullVGradient k b w x+c*q)-c*(q-d*π):=by ring
      rw[heq]
      calc
        _≤|fullVGradient k b w x+c*q|+|c*(q-d*π)|:=abs_sub _ _
        _≤_:=by rw[abs_mul,abs_of_pos hc];exact add_le_add h2 (mul_le_mul_of_nonneg_left hQ hc.le)
    rw[show -1/(c*π)*fullVGradient k b w x-d= -(fullVGradient k b w x+c*(d*π))/(c*π) by field_simp [hc.ne',Real.pi_ne_zero];ring,
      abs_div,abs_neg,abs_of_pos (mul_pos hc Real.pi_pos)]
    exact (div_le_div_of_nonneg_right H (by positivity)).trans hR2
  · unfold fullScaledGradient3
    change |-1/(c*π)*fullBetaGradient k b x-(e*d-β0/π)|≤_
    have heq:fullBetaGradient k b x+e*c*(d*π)-c*β0=
      (fullBetaGradient k b x+e*c*relationDot b z)+c*(β-β0)-e*c*(q-d*π):=by
      rw[hq]
      ring_nf
      rw[he2]
      ring
    have H:|fullBetaGradient k b x+e*c*(d*π)-c*β0|≤R3+c*(P+Q):=by
      rw[heq]
      calc
        _≤|fullBetaGradient k b x+e*c*relationDot b z|+|c*(β-β0)|+|e*c*(q-d*π)|:=(abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
        _≤R3+c*P+c*Q:=by
          rw[abs_mul,abs_of_pos hc,abs_mul,abs_mul,hea,abs_of_pos hc,one_mul]
          exact add_le_add (add_le_add h3 (mul_le_mul_of_nonneg_left hβ hc.le)) (mul_le_mul_of_nonneg_left hQ hc.le)
        _=_:=by ring
    rw[show -1/(c*π)*fullBetaGradient k b x-(e*d-β0/π)=
      -(fullBetaGradient k b x+e*c*(d*π)-c*β0)/(c*π) by field_simp [hc.ne',Real.pi_ne_zero];ring,
      abs_div,abs_neg,abs_of_pos (mul_pos hc Real.pi_pos)]
    exact (div_le_div_of_nonneg_right H (by positivity)).trans hR3

end
end R533.Actual
