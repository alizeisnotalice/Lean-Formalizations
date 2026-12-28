module
public import R533.ActualMissingNegativeCore

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem quadratic_cross_bound {C:ℝ}(hC:0<C)(z a:ℝ):
    -C*z^2+a*z≤a^2/(4*C):=by
  apply (le_div_iff₀ (by positivity : 0<4*C)).2
  nlinarith[sq_nonneg (2*C*z-a)]

theorem missing_perturb_quant_bound (C A B γ D η:ℝ)(hC:0<C)(hA:0≤A)(hB:0≤B)
    (hγ:0<γ)(hD:1≤D)(hη:0<η)(hη1:η≤1)(hηsmall:η≤γ/(2*(A^2/(4*C)+B+1)))
    (z:ℝ):
    -C*z^2+(η/D^2)*(-γ+A*D*z)+B*(η/D^2)^2≤ -(η*γ/2)/D^2:=by
  let δ:=η/D^2
  have hDp:0<D:=by linarith
  have hδ:0<δ:=by unfold δ;positivity
  have hδD:δ*D^2=η:=div_mul_cancel₀ _ (by positivity)
  have hδle:δ≤η:=div_le_self hη.le (by nlinarith)
  have hQ:=quadratic_cross_bound hC z (δ*A*D)
  have hEq:(δ*A*D)^2/(4*C)=δ*η*(A^2/(4*C)):=by
    calc
      _=δ*(δ*D^2)*(A^2/(4*C)):=by ring
      _=_:=by rw[hδD]
  rw[hEq] at hQ
  have hBB:B*δ^2≤B*δ*η:=by
    nlinarith[mul_le_mul_of_nonneg_left hδle (show 0≤B*δ by positivity)]
  have hηG:η*(2*(A^2/(4*C)+B+1))≤γ:=(le_div_iff₀ (by positivity)).1 hηsmall
  have hηG':η*(A^2/(4*C)+B)≤γ/2:=by linarith
  have hGB:δ*η*(A^2/(4*C)+B)≤δ*γ/2:=by
    have HH:=mul_le_mul_of_nonneg_left hηG' hδ.le
    linarith
  change -C*z^2+δ*(-γ+A*D*z)+B*δ^2≤ -(η*γ/2)/D^2
  have hEq':-(η*γ/2)/D^2= -δ*γ/2:=by unfold δ;ring
  rw[hEq']
  linarith

theorem actual_missing_perturb_uniform {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hEven:Even (relationLength k))
    (j:Fin m)(hj:k j=0)(hsupp:∀i,i≠j→k i≠0):
    ∃C:ℝ,0<C∧∀n b:Fin m→ℤ,shortestAffineRelation n k→affineBasis n k b→
      ∀g:ℤ,0<g→b j=g→g<(relationLength k:ℤ)→
        missingAStar (g:ℝ) (relationDot b (branchCenter k 1))<cos (π/relationLength k)→
        ∃s d δ:ℝ,0<δ∧δ≤1∧∀x∈phaseCube m,
          phaseCongruent (relationDot k x) π→phaseCongruent (relationDot b x) s→
          cosineWeight (missingPerturbedWeight k j δ) (fun i=>x i+δ*d*angleSign (k i))≤
            cos (π/relationLength k)-C/transverseDistance k b^2:=by
  obtain ⟨G,hG,hGap⟩:=actual_missing_gap_for_row k hl hEven
  obtain ⟨C,hC,hCoerc⟩:=actual_two_branch_quadratic k hl
  let θ:=π/(relationLength k:ℝ)
  let c:=cos θ
  let h:=sin θ
  let A:=6+1/h
  let B:=1/h+(1/h)^2/2
  let γ:=G/2
  have hθ:=branch_theta_pos k hl
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith[hθ.2.1,Real.pi_pos])
  have hA:0≤A:=by unfold A;positivity
  have hB:0≤B:=by unfold B;positivity
  have hγ:0<γ:=by unfold γ;positivity
  let η:=min 1 (γ/(2*(A^2/(4*C)+B+1)))
  have hη:0<η:=by unfold η;positivity
  have hη1:η≤1:=min_le_left _ _
  have hηsmall:η≤γ/(2*(A^2/(4*C)+B+1)):=min_le_right _ _
  refine ⟨η*γ/2,by positivity,fun n b hk hb g hg hbg hgl hAstar=>?_⟩
  let α:=relationDot b (branchCenter k 1)
  let D:=transverseDistance k b
  have hDhalf:(relationLength k:ℝ)/2≤D:=shortest_relation_D_ge_half hk hb
  have hD1:1≤D:=by
    have hL:4≤(relationLength k:ℝ):=by exact_mod_cast hl
    linarith
  have hD:0<D:=by linarith
  have HG:=hGap b g hg hgl
  rw[abs_of_neg (sub_neg.mpr hAstar)] at HG
  have hLess:missingAStar (g:ℝ) α<c-γ:=by
    change G≤ -(missingAStar (g:ℝ) α-c) at HG
    unfold γ
    linarith
  obtain ⟨v,⟨s,rfl⟩,havg⟩:=exists_lt_of_csInf_lt (show (range (missingAverage (g:ℝ) α)).Nonempty from ⟨_,⟨0,rfl⟩⟩) hLess
  obtain ⟨d,hd,hNeg⟩:=missing_negative_variation_bound k b hl j hj hsupp hg hbg hDhalf γ hγ s havg.le
  let δ:=η/D^2
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1:=(div_le_self hη.le (by nlinarith)).trans hη1
  refine ⟨s,d,δ,hδ,hδ1,fun x hx h1 h2=>?_⟩
  let Z:=√(twoBranchSq k x)
  have hZsq:Z^2=twoBranchSq k x:=Real.sq_sqrt (twoBranchSq_nonneg k x)
  have hF:=hCoerc x hx h1
  change cosineWeight (relationWeight k) x≤c-C*twoBranchSq k x at hF
  rw[←hZsq] at hF
  have H:=hNeg x h1 h2
  change -cosineWeight (relationWeight k) x-d*missingShiftSine k x+cos (x j)≤ -γ+A*D*Z at H
  have hBB:|d|+d^2/2≤B:=by
    unfold B
    have H:=pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw[sq_abs] at H
    linarith
  have hPert:=missingPerturbed_bound k (by omega) j hj x d δ hδ.le hδ1
  have hMain:=quadratic_cross_bound hC Z (δ*A*D)
  have hQ:=missing_perturb_quant_bound C A B γ D η hC hA hB hγ hD1 hη hη1 hηsmall Z
  change -C*Z^2+δ*(-γ+A*D*Z)+B*δ^2≤ -(η*γ/2)/D^2 at hQ
  have H':δ*(-cosineWeight (relationWeight k) x-d*missingShiftSine k x+cos (x j))≤δ*(-γ+A*D*Z):=
    mul_le_mul_of_nonneg_left H hδ.le
  have HB': (|d|+d^2/2)*δ^2≤B*δ^2:=mul_le_mul_of_nonneg_right hBB (sq_nonneg δ)
  change cosineWeight (missingPerturbedWeight k j δ) (fun i=>x i+δ*d*angleSign (k i))≤c-(η*γ/2)/D^2
  calc
    _≤cosineWeight (relationWeight k) x+δ*(-cosineWeight (relationWeight k) x-d*missingShiftSine k x+cos (x j))+
      (|d|+d^2/2)*δ^2:=hPert
    _≤(c-C*Z^2)+δ*(-γ+A*D*Z)+B*δ^2:=add_le_add (add_le_add hF H') HB'
    _=c+(-C*Z^2+δ*(-γ+A*D*Z)+B*δ^2):=by ring
    _≤c-(η*γ/2)/D^2:=by
      have HH:=add_le_add_left hQ c
      convert HH using 1 <;> ring

end
end R533.Actual
