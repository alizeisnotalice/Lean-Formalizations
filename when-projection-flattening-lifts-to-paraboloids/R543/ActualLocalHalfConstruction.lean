module

public import R543.ActualHalfChartGeometry

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem unit_factor_projection {d:ℕ}(w:EVec d)(hw:w≠0):
    ∃θ:EVec d,‖θ‖=1 ∧ scalarProjection θ w=‖w‖ :=by
  refine ⟨‖w‖⁻¹•w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · unfold scalarProjection
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul]

/-- A signed stationary factor gives a true monotone half-chart, with all
estimates derived from its physical derivative and local variation. -/
theorem halfData_from_factor {d k:ℕ}(γ:ℝ→EVec d){a b l r t₀:ℝ}{m:ℕ}
    (hγ:finiteTypeCurve γ a b k)(hk:0< k)
    (ht₀:t₀∈Icc a b)(hlr:l< r)(hsub:Icc l r⊆Icc a b)
    (hside:t₀≤ l ∨ r≤ t₀)(V:ℝ→EVec d){L:ℝ}(hL:1≤ L)
    (hV0:V t₀≠0)(hV:∀t∈Icc a b,curveJet γ a b 1 t=(t-t₀)^m•V t)
    (hLip:∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖≤ L*|x-y|)
    (hNear:∀t∈Icc l r,L*|t-t₀|≤‖V t₀‖/4):
    Nonempty (HalfMotionData d γ l r t₀ m) :=by
  let s:ℝ:=if t₀≤ l then 1 else (-1)^m
  have hs:|s|=1:=by unfold s;split <;> simp [abs_pow]
  let W:=fun t=>s•V t
  have hw:W t₀≠0:=smul_ne_zero (by intro h; simp [h] at hs) hV0
  obtain ⟨θ,hθ,hProj⟩:=unit_factor_projection (W t₀) hw
  have hWLip (x:ℝ)(hx:x∈Icc a b)(y:ℝ)(hy:y∈Icc a b):
      ‖W x-W y‖≤ L*|x-y|:=by
    unfold W
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,hs,one_mul]
    exact hLip x hx y hy
  have hW0:‖W t₀‖=‖V t₀‖:=by simp [W,norm_smul,Real.norm_eq_abs,hs]
  have hVar (t:ℝ)(ht:t∈Icc l r):‖W t-W t₀‖≤‖W t₀‖/4:=by
    rw [hW0]
    exact (hWLip t (hsub ht) t₀ ht₀).trans (hNear t ht)
  have hProjLower (t:ℝ)(ht:t∈Icc l r):3*‖W t₀‖/4≤ scalarProjection θ (W t):=by
    have hh:=scalarProjection_lipschitz θ hθ (W t) (W t₀)
    rw [hProj,dist_eq_norm] at hh
    linarith [(abs_le.mp (hh.trans (hVar t ht))).1]
  have hRatio (t:ℝ)(ht:t∈Icc l r):‖W t‖≤ 2*scalarProjection θ (W t):=by
    have hh:=norm_add_le (W t-W t₀) (W t₀)
    rw [sub_add_cancel] at hh
    linarith [hVar t ht,hProjLower t ht,norm_nonneg (W t₀)]
  let C:NNReal :=⟨L,zero_le_one.trans hL⟩
  have hWcont:ContinuousOn W (Icc l r):=by
    have hWl:LipschitzOnWith C W (Icc l r):=by
      intro x hx y hy
      rw [edist_dist,edist_dist,dist_eq_norm,Real.dist_eq,←ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal ‖W x-W y‖ ≤ ENNReal.ofReal L*ENNReal.ofReal |x-y|
      rw [←ENNReal.ofReal_mul (zero_le_one.trans hL)]
      exact ENNReal.ofReal_le_ofReal (hWLip x (hsub hx) y (hsub hy))
    exact hWl.continuousOn
  refine ⟨{
    hab:=hlr
    side:=hside
    θ:=θ
    θunit:=hθ
    V:=W
    Vcont:=hWcont
    L:=L
    Lpos:=zero_le_one.trans hL
    VLip:=fun x hx y hy=>hWLip x (hsub hx) y (hsub hy)
    c:=3*‖W t₀‖/4
    cpos:=by have:=norm_pos_iff.mpr hw;positivity
    Vnormal:=hProjLower
    Vratio:=hRatio
    γcont:=hγ.2.1.continuousOn.mono hsub
    γderiv:=?_ }⟩
  intro x hx
  have hh:HasDerivWithinAt γ (curveJet γ a b 1 x) (Icc a b) x:=by
    rw [←curveJet_zero γ a b]
    exact curveJet_hasDerivWithinAt γ hγ.1 hγ.2.1 hk (hsub hx)
  have he:curveJet γ a b 1 x=|x-t₀|^m•W x:=by
    rw [hV x (hsub hx)]
    unfold W s
    split
    · rw [one_smul,abs_of_nonneg (sub_nonneg.mpr (by linarith [hx.1]))]
    · have hxt:x≤ t₀:=by rcases hside with hh|hh;contradiction;exact hx.2.trans hh
      rw [abs_of_nonpos (sub_nonpos.mpr hxt),smul_smul,←mul_pow]
      ring_nf
  rw [←he]
  exact hh.mono hsub

/-- Each actual point has a neighborhood covered by up to two nondegenerate
one-sided pieces (endpoints do not create a zero-length chart). -/
theorem local_half_motion {d k:ℕ}(hd:2≤ d)(hk:2≤ k)(γ:ℝ→EVec d){a b t₀:ℝ}
    (hγ:finiteTypeCurve γ a b k)(ht₀:t₀∈Icc a b):
    ∃e>0,∃m:ℕ,m+2≤ k ∧
      (a < t₀ → Nonempty (HalfMotionData d γ (max a (t₀-e)) t₀ t₀ m)) ∧
      (t₀< b → Nonempty (HalfMotionData d γ t₀ (min b (t₀+e)) t₀ m)) :=by
  obtain ⟨m,hm,hmove,hzero⟩:=finiteType_first_motion hd hk γ hγ ht₀
  obtain ⟨V,L,hL,hV,hLip,hV0⟩:=finiteType_stationary_factor γ hγ ht₀ hm hmove hzero
  let e:=‖V t₀‖/(4*L)
  have he:0< e:=div_pos (norm_pos_iff.mpr hV0) (by positivity)
  have heq:L*e=‖V t₀‖/4:=by unfold e;field_simp [show L≠0 by linarith] <;> ring
  refine ⟨e,he,m,hm,?_,?_⟩
  · intro h
    apply halfData_from_factor γ hγ (by omega) ht₀ (max_lt h (by linarith))
      (Icc_subset_Icc (le_max_left _ _) ht₀.2) (Or.inr le_rfl) V hL hV0 hV hLip
    intro t ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),←heq]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right a (t₀-e),ht.1]) (by linarith)
  · intro h
    apply halfData_from_factor γ hγ (by omega) ht₀ (lt_min h (by linarith))
      (Icc_subset_Icc ht₀.1 (min_le_left _ _)) (Or.inl le_rfl) V hL hV0 hV hLip
    intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),←heq]
    exact mul_le_mul_of_nonneg_left (by linarith [min_le_right b (t₀+e),ht.2]) (by linarith)

end
end R543.Actual
