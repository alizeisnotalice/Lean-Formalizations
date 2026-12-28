module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
open Complex Real Set
open scoped ComplexConjugate
noncomputable section

theorem normalDual_cover_implies_sidon {A B H:ℕ}(hn:normalizedTuple A B H){C:ℝ}
    (hc:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
      dualBound (fourTuple A B H) (normalDualTarget s t v) C):
    sidonBound (fourTuple A B H) C:=by
  apply dualBound_all_sidon
  intro u hu
  choose φ hφ using fun i=>cis_represent (hu i)
  have hA:0<(A:ℝ):=by exact_mod_cast hn.1
  have hH:0<(H:ℝ):=by exact_mod_cast (show 0<H by have := hn.2.2.1; have := hn.1; have := hn.2.1; omega)
  have hHalf:2*(A:ℝ)≤(H:ℝ):=by exact_mod_cast (show 2*A≤H by have := hn.2.1; have := hn.2.2.2.2; omega)
  let α:ℝ:=(φ 0-φ 3)/H
  let θ:ℝ:=φ 1-φ 0+(A:ℝ)*α
  let k:=toIocDiv Real.two_pi_pos (-π) (θ*H/A)
  let β:ℝ:=α-(k:ℝ)*(2*π/H)
  let U:Fin 4→ℂ:=fun i=>cis (-φ 0)*(cis β)^(fourTuple A B H i)*u i
  have hU(i:Fin 4):‖U i‖=1:=by simp[U,norm_mul,norm_zpow,cis_norm,hu]
  have hUF(i:Fin 4):U i=cis (φ i-φ 0+(fourTuple A B H i:ℝ)*β):=by
    unfold U
    rw[←hφ i,←cis_zpow,←cis_add,←cis_add]
    congr 1
    ring
  have hU0:U 0=1:=by rw[hUF];simp[fourTuple,cis_zero]
  have hU3:U 3=1:=by
    rw[hUF]
    have he:φ 3-φ 0+(fourTuple A B H 3:ℝ)*β=(-k:ℤ)*(2*π):=by
      change φ 3-φ 0+(H:ℝ)*β=((-k:ℤ):ℝ)*(2*π)
      push_cast
      unfold β α
      field_simp
      ring
    rw[he,←cis_zero]
    apply (cis_congruent_iff _ _).2
    exact ⟨-k,by push_cast;ring⟩
  have hU1:0≤(U 1).re:=by
    rw[hUF,cis_re]
    have he:φ 1-φ 0+(fourTuple A B H 1:ℝ)*β=(A:ℝ)/H*wrappedAngle (θ*H/A):=by
      change φ 1-φ 0+(A:ℝ)*β=(A:ℝ)/H*wrappedAngle (θ*H/A)
      rw[wrappedAngle_eq]
      change φ 1-φ 0+(A:ℝ)*β=(A:ℝ)/H*(θ*H/A-(k:ℝ)*(2*π))
      unfold β θ
      field_simp
      ring
    rw[he]
    have hW:=wrappedAngle_mem (θ*H/A)
    have hRat:0≤(A:ℝ)/H:=div_nonneg hA.le hH.le
    have hRat':(A:ℝ)/H≤1/2:=(div_le_iff₀ hH).2 (by linarith)
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [mul_le_mul_of_nonneg_left hW.1 hRat,mul_le_mul_of_nonneg_right hRat' Real.pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left hW.2 hRat,mul_le_mul_of_nonneg_right hRat' Real.pi_pos.le]
  have hCover(w:Fin 4→ℂ)(hw:∀i,‖w i‖=1)(hw0:w 0=1)(hw3:w 3=1)
      (h1r:0≤(w 1).re)(h1i:0≤(w 1).im):dualBound (fourTuple A B H) w C:=by
    obtain ⟨t,ht0,ht1,he⟩:=circleRational_cover_first (hw 1) h1r h1i
    obtain ⟨s,hs,v,hv0,hv1,he2⟩:=circleRational_cover_signed_full (hw 2)
    have hEq:w=normalDualTarget s t v:=by
      funext i
      fin_cases i
      · exact hw0
      · exact he.symm
      · exact he2
      · exact hw3
    rw[hEq]
    exact hc s hs t v ht0 ht1 hv0 hv1
  have hD:dualBound (fourTuple A B H) U C:=by
    by_cases h:0≤(U 1).im
    · exact hCover U hU hU0 hU3 hU1 h
    · apply (dualBound_conjugate _ _ _).mp
      apply hCover
      · intro i
        simp[hU]
      · simp[hU0]
      · simp[hU3]
      · simpa using hU1
      · simp
        linarith
  exact (dualBound_rotate _ u C (cis_norm _) (cis_norm _)).mp hD
end
end R533.Actual
