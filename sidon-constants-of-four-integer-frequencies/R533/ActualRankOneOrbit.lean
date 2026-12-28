module
public import R533.ActualRelationSpan

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def multiPhaseOrbit {m r:ℕ}(A:Fin r→Fin m→ℤ)(φ x:Fin m→ℝ):Prop:=
  ∃v:Fin r→ℝ,∀i,phaseCongruent (x i) (φ i+∑j,v j*(A j i:ℝ))

theorem rankOne_true_phaseOrbit {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃j,k j≠0)(φ x:Fin m→ℝ):
    multiPhaseOrbit A φ x↔phaseCongruent (relationDot k x) (relationDot k φ):=by
  constructor
  · rintro ⟨v,hv⟩
    choose z hz using hv
    refine ⟨∑i,k i*z i,?_⟩
    unfold relationDot
    simp_rw[hz,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
    push_cast
    have hsum:∑i,(k i:ℝ)*(∑j,v j*(A j i:ℝ))=0:=by
      simp_rw[Finset.mul_sum]
      rw[Finset.sum_comm]
      simp_rw[show ∀j:Fin r,∀i:Fin m,(k i:ℝ)*(v j*(A j i:ℝ))=
        v j*((k i:ℝ)*(A j i:ℝ)) by intros;ring,←Finset.mul_sum]
      have hr(j:Fin r):∑i,(k i:ℝ)*(A j i:ℝ)=0:=by exact_mod_cast generator_relation h j
      simp[hr]
    rw[hsum]
    ring
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩:=rankOneLattice_bezout h hk
    let y:Fin m→ℝ:=fun i=>x i-φ i-(z*w i:ℤ)*(2*π)
    have hy:relationDot k y=0:=by
      unfold relationDot y
      push_cast
      simp_rw[mul_sub,Finset.sum_sub_distrib]
      have H:∑i,(k i:ℝ)*((z:ℝ)*(w i:ℝ)*(2*π))=(z:ℝ)*(2*π):=by
        calc
          _=(∑i,(k i:ℝ)*(w i:ℝ))*((z:ℝ)*(2*π)):=by
            rw[Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _=>by ring
          _=_:=by rw[show (∑i,(k i:ℝ)*(w i:ℝ))=1 by exact_mod_cast hw,one_mul]
      rw[H]
      unfold relationDot at hz
      linarith
    have hy':y∈frequencySpan ℝ A:=(real_span_eq_ker h hk _).2 hy
    obtain ⟨v,hv⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hy'
    refine ⟨v,fun i=>⟨z*w i,?_⟩⟩
    have H:=congrFun hv i
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,y] at H
    linarith

theorem rankOne_rhs_surjective {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃j,k j≠0)(t:ℝ):
    ∃φ:Fin m→ℝ,relationDot k φ=t:=by
  obtain ⟨w,hw⟩:=rankOneLattice_bezout h hk
  refine ⟨fun i=>(w i:ℝ)*t,?_⟩
  unfold relationDot
  simp_rw[←mul_assoc,←Finset.sum_mul]
  rw[show (∑i,(k i:ℝ)*(w i:ℝ))=1 by exact_mod_cast hw,one_mul]

def truePhaseGuarantee {m r:ℕ}(A:Fin r→Fin m→ℤ):Set ℝ:=
  {c|∀w:Fin m→ℝ,probabilityWeights w→∀φ:Fin m→ℝ,
    ∃x:Fin m→ℝ,multiPhaseOrbit A φ x∧c≤cosineWeight w x}

theorem rankOne_true_guarantee_eq {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃j,k j≠0):
    truePhaseGuarantee A=rankOneGuaranteedSet k:=by
  ext c
  constructor
  · intro hc w hw t
    obtain ⟨φ,hφ⟩:=rankOne_rhs_surjective h hk t
    obtain ⟨x,hx,hc'⟩:=hc w hw φ
    exact ⟨x,hφ ▸ (rankOne_true_phaseOrbit h hk φ x).1 hx,hc'⟩
  · intro hc w hw φ
    obtain ⟨x,hx,hc'⟩:=hc w hw (relationDot k φ)
    exact ⟨x,(rankOne_true_phaseOrbit h hk φ x).2 hx,hc'⟩

theorem actual_rankOne_true_rigid {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hl:4≤relationLength k)(φ:Fin m→ℝ)(hφ:relationDot k φ=π):
    IsGreatest (truePhaseGuarantee A) (cos (π/relationLength k))∧
    (∃x:Fin m→ℝ,multiPhaseOrbit A φ x∧cosineWeight (relationWeight k) x=cos (π/relationLength k))∧
    ∀x:Fin m→ℝ,multiPhaseOrbit A φ x→
      cosineWeight (relationWeight k) x≤cos (π/relationLength k)∧
      (cosineWeight (relationWeight k) x=cos (π/relationLength k)→
        (∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*(π/relationLength k)))∨
        (∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k))))) :=by
  have hk:∃j,k j≠0:=by
    by_contra! H
    have h0:relationLength k=0:=by simp[relationLength,H]
    omega
  have H:=rank_one_exact_and_rigid k hl
  refine ⟨?_,?_,?_⟩
  · rw[rankOne_true_guarantee_eq h hk];exact H.1
  · obtain ⟨x,hx,hx'⟩:=H.2.1
    exact ⟨x,(rankOne_true_phaseOrbit h hk φ x).2 (hφ.symm ▸ hx),hx'⟩
  · intro x hx
    have hR:phaseCongruent (relationDot k x) π:=hφ ▸ (rankOne_true_phaseOrbit h hk φ x).1 hx
    exact H.2.2 x hR
end
end R533.Actual
