module
public import R533.ActualLemma21
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def phaseValueSet {m r:ℕ}(A:Fin r→Fin m→ℤ)(w φ:Fin m→ℝ):Set ℝ:=
  {v|∃x:Fin m→ℝ,multiPhaseOrbit A φ x∧cosineWeight w x=v}

def actualPhaseF {m r:ℕ}(A:Fin r→Fin m→ℤ)(w φ:Fin m→ℝ):ℝ:=
  sSup (phaseValueSet A w φ)

def actualCL {m r:ℕ}(A:Fin r→Fin m→ℤ):ℝ:=
  sInf {v|∃w φ:Fin m→ℝ,probabilityWeights w∧actualPhaseF A w φ=v}

def phaseParam {m r:ℕ}(A:Fin r→Fin m→ℤ)(φ:Fin m→ℝ)(v:Fin r→ℝ):Fin m→ℝ:=
  fun i=>φ i+∑j,v j*(A j i:ℝ)

theorem phaseParam_continuous {m r:ℕ}(A:Fin r→Fin m→ℤ)(φ:Fin m→ℝ):
    Continuous (phaseParam A φ):=by
  apply continuous_pi
  intro i
  unfold phaseParam
  fun_prop

theorem phaseParam_cos_continuous {m r:ℕ}(A:Fin r→Fin m→ℤ)(w φ:Fin m→ℝ):
    Continuous (fun v=>cosineWeight w (phaseParam A φ v)):=by
  unfold cosineWeight
  have h := phaseParam_continuous A φ
  fun_prop

def phaseCube (r:ℕ):Set (Fin r→ℝ):=Set.pi univ (fun _=>Icc (-π) π)

theorem phaseValueSet_compact_image {m r:ℕ}(A:Fin r→Fin m→ℤ)(w φ:Fin m→ℝ):
    phaseValueSet A w φ = (fun v=>cosineWeight w (phaseParam A φ v)) '' phaseCube r:=by
  ext y
  constructor
  · rintro ⟨x,⟨v,hv⟩,he⟩
    let v':Fin r→ℝ:=fun j=>wrappedAngle (v j)
    refine ⟨v',?_,?_⟩
    · intro j _
      exact wrappedAngle_mem (v j)
    · rw[←he]
      unfold cosineWeight
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      have hcos:cos (x i)=cos (phaseParam A φ v i):=by
        obtain ⟨z,hz⟩:=hv i
        rw[hz,Real.cos_add_int_mul_two_pi]
        rfl
      rw[hcos]
      have he':phaseParam A φ v' i=phaseParam A φ v i+
          ((∑j,(-toIocDiv Real.two_pi_pos (-π) (v j))*A j i:ℤ):ℝ)*(2*π):=by
        simp only[phaseParam,v',wrappedAngle_eq,sub_mul,Finset.sum_sub_distrib]
        push_cast
        have H:∑j,((toIocDiv Real.two_pi_pos (-π) (v j):ℤ):ℝ)*(2*π)*(A j i:ℝ)=
            (∑j,((toIocDiv Real.two_pi_pos (-π) (v j):ℤ):ℝ)*(A j i:ℝ))*(2*π):=by
          rw[Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _=>by ring
        rw[H];simp_rw[neg_mul,Finset.sum_neg_distrib]
        ring
      rw[he',Real.cos_add_int_mul_two_pi]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨phaseParam A φ v,⟨v,fun i=>⟨0,by simp[phaseParam]⟩⟩,rfl⟩

theorem actualPhaseF_isGreatest {m r:ℕ}(A:Fin r→Fin m→ℤ)(w φ:Fin m→ℝ):
    IsGreatest (phaseValueSet A w φ) (actualPhaseF A w φ):=by
  have hc:IsCompact (phaseCube r):=isCompact_univ_pi fun _=>isCompact_Icc
  have hn:(phaseCube r).Nonempty:=⟨fun _=>0,fun _ _=>⟨by linarith[Real.pi_pos],Real.pi_pos.le⟩⟩
  have hi:=hc.image (phaseParam_cos_continuous A w φ)
  rw[←phaseValueSet_compact_image] at hi
  have hN:(phaseValueSet A w φ).Nonempty:=by
    rw[phaseValueSet_compact_image]
    exact hn.image _
  obtain ⟨y,hy,hmax⟩:=hi.exists_isMaxOn hN continuous_id.continuousOn
  have hG:IsGreatest (phaseValueSet A w φ) y:=⟨hy,hmax⟩
  rw[actualPhaseF,hG.csSup_eq]
  exact hG

theorem actualCL_rankOne {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hl:4≤relationLength k):
    IsLeast {v|∃w φ:Fin m→ℝ,probabilityWeights w∧actualPhaseF A w φ=v}
      (cos (π/relationLength k)) ∧ actualCL A=cos (π/relationLength k):=by
  have hk:∃i,k i≠0:=by
    by_contra! H
    have h0:relationLength k=0:=by simp[relationLength,H]
    omega
  obtain ⟨φ,hφ⟩:=rankOne_rhs_surjective h hk π
  have H:=actual_rankOne_true_rigid h hl φ hφ
  have hW:probabilityWeights (relationWeight k):=relationWeight_probability k (by omega)
  have hF:actualPhaseF A (relationWeight k) φ=cos (π/relationLength k):=by
    have HG:=actualPhaseF_isGreatest A (relationWeight k) φ
    apply le_antisymm
    · obtain ⟨x,hx,he⟩:=HG.1
      rw[←he]
      exact (H.2.2 x hx).1
    · obtain ⟨x,hx,he⟩:=H.2.1
      rw[←he]
      exact HG.2 ⟨x,hx,rfl⟩
  have hLeast:IsLeast {v|∃w φ:Fin m→ℝ,probabilityWeights w∧actualPhaseF A w φ=v}
      (cos (π/relationLength k)):=by
    refine ⟨⟨relationWeight k,φ,hW,hF⟩,?_⟩
    rintro c ⟨w,ψ,hw,rfl⟩
    obtain ⟨x,hx,hc⟩:=H.1.1 w hw ψ
    exact hc.trans ((actualPhaseF_isGreatest A w ψ).2 ⟨x,hx,rfl⟩)
  exact ⟨hLeast,hLeast.csInf_eq⟩

/-- Lemma 2.1 on the literal min-max over the actual real
frequency columns, and not a postulated one-row phase torus. -/
theorem actual_lemma21_minimax {m d:ℕ}(n:Fin m→Fin d→ℤ)(hn:Function.Injective n)
    (k:Fin m→ℤ)(hk:∃i,k i≠0)(h:rankOneLattice (characterRows n) k):
    actualCL (characterRows n)=cos (π/relationLength k)∧
    ∀φ:Fin m→ℝ,relationDot k φ=π→
      actualPhaseF (characterRows n) (relationWeight k) φ=cos (π/relationLength k)∧
      ∀x:Fin m→ℝ,multiPhaseOrbit (characterRows n) φ x→
        cosineWeight (relationWeight k) x=cos (π/relationLength k)→
          (∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*(π/relationLength k)))∨
          (∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k)))) :=by
  have hL:=actual_lemma21 n hn k hk h
  refine ⟨(actualCL_rankOne h hL.2.1).2,?_⟩
  intro φ hφ
  obtain ⟨hAtt,hRigid⟩:=hL.2.2.2 φ hφ
  have HG:=actualPhaseF_isGreatest (characterRows n) (relationWeight k) φ
  refine ⟨?_,?_⟩
  · apply le_antisymm
    · obtain ⟨x,hx,he⟩:=HG.1
      rw[←he]
      exact (hRigid x hx).1
    · obtain ⟨x,hx,he⟩:=hAtt
      rw[←he]
      exact HG.2 ⟨x,hx,rfl⟩
  · exact fun x hx=> (hRigid x hx).2
end
end R533.Actual
