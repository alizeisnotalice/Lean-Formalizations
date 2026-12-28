module

public import R543.ActualLocalHalfConstruction
public import R543.ActualHalfInverse

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- A signed stationary factor gives a true monotone half-chart, with all
estimates derived from its physical derivative and local variation. -/
theorem smooth_halfData_from_factor {d k:ℕ}(γ:ℝ→EVec d){a b l r t₀:ℝ}{m:ℕ}
    (hab:a< b)(hγ:ContDiffOn ℝ k γ (Icc a b))(hk:0< k)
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
    γcont:=hγ.continuousOn.mono hsub
    γderiv:=?_ }⟩
  intro x hx
  have hh:HasDerivWithinAt γ (curveJet γ a b 1 x) (Icc a b) x:=by
    rw [←curveJet_zero γ a b]
    exact curveJet_hasDerivWithinAt γ hab hγ hk (hsub hx)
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


theorem smooth_stationary_factor {d:ℕ}(γ:ℝ→EVec d){a b t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b){m:ℕ}
    (hmove:curveJet γ a b (m+1) t₀≠0)(hzero:∀j< m,curveJet γ a b (j+1) t₀=0):
    ∃V:ℝ→EVec d,∃C≥ 1,
      (∀t∈Icc a b,curveJet γ a b 1 t=(t-t₀)^m•V t) ∧
      (∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖≤ C*|x-y|) ∧ V t₀≠0 :=by
  let f (j:ℕ):ℝ→EVec d:=curveJet γ a b (j+1)
  have hcont:=curveJet_continuousOn (j:=m+2) γ hab (hγ (m+2)) le_rfl
  obtain ⟨p,hp,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.norm
  let L:=‖curveJet γ a b (m+2) p‖
  have hBd:∀t∈Icc a b,‖curveJet γ a b (m+2) t‖≤ L:=fun t ht=>hmax ht
  let C:=max 1 L
  have hC:1≤ C:=le_max_left _ _
  have hLip:∀x∈Icc a b,∀y∈Icc a b,‖f m x-f m y‖≤ C*|x-y|:=by
    intro x hx y hy
    simpa [f,Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht=>curveJet_hasDerivWithinAt γ hab (hγ (m+2)) (by omega) ht) (fun t ht=>(hBd t ht).trans (le_max_right _ _)) (convex_Icc a b) hy hx
  obtain ⟨V,hV,hLip',c,hc,hV0⟩:=stationary_factor_iterate ht₀ f m
    (fun j hj=>curveJet_continuousOn γ hab (hγ (j+1)) le_rfl)
    (fun j hj t ht=>curveJet_hasDerivWithinAt γ hab (hγ (j+2)) (by omega) ht)
    hzero (zero_le_one.trans hC) hLip
  refine ⟨V,C,hC,hV,hLip',?_⟩
  rw [hV0]
  exact smul_ne_zero hc.ne' hmove

theorem smooth_first_motion_half {d:ℕ}(γ:ℝ→EVec d){a b t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b)
    (hMotion:∃j:ℕ,curveJet γ a b (j+1) t₀≠0):
    ∃l r:ℝ,∃m:ℕ,∃P:HalfMotionData d γ l r t₀ m,
      Icc l r⊆Icc a b ∧ (l=t₀ ∨ r=t₀) :=by
  let m:=Nat.find hMotion
  have hmove:=Nat.find_spec hMotion
  have hzero:∀j< m,curveJet γ a b (j+1) t₀=0:=by
    intro j hj
    by_contra hn
    exact Nat.find_min hMotion hj hn
  obtain ⟨V,L,hL,hV,hLip,hV0⟩:=smooth_stationary_factor γ hab hγ ht₀ hmove hzero
  let e:=‖V t₀‖/(4*L)
  have he:0< e:=div_pos (norm_pos_iff.mpr hV0) (by positivity)
  have heq:L*e=‖V t₀‖/4:=by unfold e;field_simp [show L≠0 by linarith]
  by_cases h:a< t₀
  · let l:=max a (t₀-e)
    have hsub:Icc l t₀⊆Icc a b:=Icc_subset_Icc (le_max_left _ _) ht₀.2
    have hNear:∀t∈Icc l t₀,L*|t-t₀|≤‖V t₀‖/4:=by
      intro t ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),←heq]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_right a (t₀-e),ht.1]) (by linarith)
    obtain ⟨P⟩:=smooth_halfData_from_factor γ hab (hγ 1) (by norm_num) ht₀
      (show l< t₀ from max_lt h (by linarith)) hsub (Or.inr le_rfl) V hL hV0 hV hLip hNear
    exact ⟨l,t₀,m,P,hsub,Or.inr rfl⟩
  · have hh:t₀< b:=by linarith [ht₀.1,le_of_not_gt h]
    let r:=min b (t₀+e)
    have hsub:Icc t₀ r⊆Icc a b:=Icc_subset_Icc ht₀.1 (min_le_left _ _)
    have hNear:∀t∈Icc t₀ r,L*|t-t₀|≤‖V t₀‖/4:=by
      intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),←heq]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_right b (t₀+e),ht.2]) (by linarith)
    obtain ⟨P⟩:=smooth_halfData_from_factor γ hab (hγ 1) (by norm_num) ht₀
      (show t₀< r from lt_min hh (by linarith)) hsub (Or.inl le_rfl) V hL hV0 hV hLip hNear
    exact ⟨t₀,r,m,P,hsub,Or.inl rfl⟩

end
end R543.Actual
