module
public import R533.ActualCells0124

@[expose] public section
namespace R533.Actual
open Complex Real Set
open scoped ComplexConjugate
noncomputable section

theorem specialDual_cover_implies_sidon {C:ℝ}
    (hc:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
      dualBound (fourTuple 1 2 4) (specialDualTarget s t v) C):
    sidonBound (fourTuple 1 2 4) C:=by
  apply dualBound_all_sidon
  intro u hu
  choose φ hφ using fun i=>cis_represent (hu i)
  let α:ℝ:=(π+φ 0-φ 2)/2
  let θ:ℝ:=φ 1-φ 0+α
  let k:=toIocDiv Real.two_pi_pos (-π) (2*θ)
  let β:ℝ:=α-(k:ℝ)*π
  let U:Fin 4→ℂ:=fun i=>cis (-φ 0)*(cis β)^(fourTuple 1 2 4 i)*u i
  have hU(i:Fin 4):‖U i‖=1:=by simp[U,norm_zpow,cis_norm,hu]
  have hUF(i:Fin 4):U i=cis (φ i-φ 0+(fourTuple 1 2 4 i:ℝ)*β):=by
    unfold U
    rw[←hφ i,←cis_zpow,←cis_add,←cis_add]
    congr 1
    ring
  have hU0:U 0=1:=by rw[hUF];simp[fourTuple,cis_zero]
  have hU2:U 2= -1:=by
    rw[hUF,←cis_pi]
    apply (cis_congruent_iff _ _).2
    refine ⟨-k,?_⟩
    change φ 2-φ 0+(2:ℝ)*β=π+((-k:ℤ):ℝ)*(2*π)
    unfold β α
    push_cast
    ring
  have hU1:0≤(U 1).re:=by
    rw[hUF,cis_re]
    have he:φ 1-φ 0+(fourTuple 1 2 4 1:ℝ)*β=wrappedAngle (2*θ)/2:=by
      rw[wrappedAngle_eq,show (fourTuple 1 2 4 1:ℝ)=1 by norm_num[fourTuple]]
      change φ 1-φ 0+1*β=(2*θ-(k:ℝ)*(2*π))/2
      unfold β θ
      ring
    rw[he]
    have hW:=wrappedAngle_mem (2*θ)
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith[hW.1]
    · linarith[hW.2]
  have hCover(w:Fin 4→ℂ)(hw:∀i,‖w i‖=1)(hw0:w 0=1)(hw2:w 2= -1)
      (h1r:0≤(w 1).re)(h1i:0≤(w 1).im):dualBound (fourTuple 1 2 4) w C:=by
    obtain ⟨t,ht0,ht1,he⟩:=circleRational_cover_first (hw 1) h1r h1i
    obtain ⟨s,hs,v,hv0,hv1,he3⟩:=circleRational_cover_signed_full (hw 3)
    have hEq:w=specialDualTarget (-s) t v:=by
      funext i
      fin_cases i
      · exact hw0
      · exact he.symm
      · exact hw2
      · change w 3= -(-s)*circleRational v
        simpa using he3
    have hs':-s=1∨-s=-1:=by rcases hs with rfl|rfl <;> norm_num
    rw[hEq]
    exact hc _ hs' t v ht0 ht1 hv0 hv1
  have hD:dualBound (fourTuple 1 2 4) U C:=by
    by_cases h:0≤(U 1).im
    · exact hCover U hU hU0 hU2 hU1 h
    · apply (dualBound_conjugate _ _ _).mp
      apply hCover
      · intro i
        simp[hU]
      · simp[hU0]
      · simp[hU2]
      · simpa using hU1
      · simp
        linarith
  exact (dualBound_rotate _ u C (cis_norm _) (cis_norm _)).mp hD

theorem actual_special_outside_neighborhood(s:ℂ)(hs:s=1∨s=-1)(t v:ℝ)
    (ht0:0≤t)(ht1:t≤1)(hv0:-1≤v)(hv1:v≤1)
    (hout:s≠1∨(1/4:ℝ)<16*t^2+4*v^2):
    dualBound (fourTuple 1 2 4) (specialDualTarget s t v) (165409/100000:ℝ):=by
  have H:=actual_dual_cover_0124 s hs t v ht0 ht1 hv0 hv1 hout
  convert H using 1 <;> first | (funext i;fin_cases i <;> rfl) | norm_num

theorem actual_special_upper_of_local {C:ℝ}(hC:165409/100000≤C)
    (hLocal:∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→16*t^2+4*v^2≤1/4→
      dualBound (fourTuple 1 2 4) (specialDualTarget 1 t v) C):
    sidonConstant (fourTuple 1 2 4)≤C:=by
  have hn:normalizedTuple 1 2 4:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply specialDual_cover_implies_sidon
  intro s hs t v ht0 ht1 hv0 hv1
  by_cases ho:s≠1∨(1/4:ℝ)<16*t^2+4*v^2
  · exact dualBound_mono (actual_special_outside_neighborhood s hs t v ht0 ht1 hv0 hv1 ho) hC
  · have he:s=1:=by by_contra h;exact ho (Or.inl h)
    rw[he]
    exact hLocal t v ht0 ht1 hv0 hv1 (le_of_not_gt fun h=>ho (Or.inr h))
end
end R533.Actual
