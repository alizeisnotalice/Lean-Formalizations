module
public import Gap.Recovery.PhysicalSignedResolventLaplacian
public import Gap.Angular.WeakGraphCaccioppoli

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The exact weak resolvent multiplier in M23/P31. The test may be a
bounded weak H¹ function and the marker is the true weak shifted graph,
rather than a smooth surrogate. -/
theorem physical_graph_resolvent_scalar_multiplier
    (hn : 0<n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s δ M B : ℝ} (hs : 0<s) (hδ : 0<δ)
    (hM : 0≤M) (hB : 0≤B) (G : Lp ℝ 2 (weighted ρ))
    (hG : ∀ᵐ x ∂weighted ρ,|G x|≤M)
    {u : Amb n→ℝ} {du : Amb n→Amb n} (hu : VolumeHOne u du)
    (huB : ∀ᵐ x ∂round n,|u x|≤B) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm G
    (∫ x,(roundH2Value F x)^2*(u x)^2∂weighted ρ)+
      δ*s*(∫ x,‖roundH2Gradient F x‖^2*(u x)^2∂round n)≤
      (∫ x,(G x)^2*(u x)^2∂weighted ρ)+
      4*δ*s*M^2*(∫ x,‖du x‖^2∂round n) := by
  let μ := round n
  let τ := weighted ρ
  let d := mul_pos hδ hs
  let F := (weightedGraphShift hn p h.1.continuous d).symm G
  let V := weightedH2Value p F
  let U := roundH2Value F
  let D := roundH2D n F
  let X := weightedH2X p h.1.continuous (δ*s) F
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hAC' := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hRep : V =ᵐ[μ] U := hAC.ae_le (p.volumeToWeighted_ae U)
  have hUB : ∀ᵐ y ∂μ,|U y|≤M := (actual_signed_resolvent_bounded_laplacian hn p h hs hδ G hG).2.mono fun _ hy=>hy.1
  have hShift : V+X=G := (weightedGraphShift_apply hn p h.1.continuous d F).symm.trans
      ((weightedGraphShift hn p h.1.continuous d).apply_symm_apply G)
  have hPot : ∀ᵐ y ∂μ,V y+X y=G y := hAC.ae_le
    (show ∀ᵐ y ∂τ,V y+X y=G y from (Lp.coeFn_add V X).symm.trans (hShift ▸ EventuallyEq.rfl))
  have hEq : ∀ᵐ y ∂μ,δ*s*D y=ρ y*(G y-U y) := by
    filter_upwards [hRep,hPot,weightedH2X_volume_charge p h (δ*s) F] with y hV hP hX
    change ρ y*X y=δ*s*D y at hX
    rw [hV] at hP
    rw [show G y-U y=X y by linarith only [hP],← hX]
  have hC := round_caccioppoli_bounded_graph hn F hu hM hB hUB huB
  have hCB : (∫ x,(U x)^2*‖du x‖^2∂μ)≤M^2*(∫ x,‖du x‖^2∂μ) := by
    have hI:=hu.2.1.integrable_norm_pow (p:=2) (by norm_num)
    rw [←integral_const_mul]
    apply integral_mono_ae
    · exact hI.bdd_mul (Lp.aestronglyMeasurable U |>.pow 2)
        (hUB.mono fun y hy=>by rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy _)
    · exact hI.const_mul _
    · exact hUB.mono fun y hy=>mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg _)
  have hUτ := hAC'.ae_le hUB
  have huτ := hAC'.ae_le huB
  have hmτ := hu.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have sqI (v : Amb n→ℝ) (hv : AEStronglyMeasurable v τ) (hV : ∀ᵐ y ∂τ,|v y|≤M) :
      Integrable (fun x=>v x^2*u x^2) τ := by
    apply ((memLp_two_iff_integrable_sq hmτ.aestronglyMeasurable).mp hmτ).bdd_mul (hv.pow 2) (c:=M^2)
    exact hV.mono fun y hy=>by rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hUas : AEStronglyMeasurable U τ := (Lp.aestronglyMeasurable U).mono_ac hAC'
  have hIU:=sqI U hUas hUτ
  have hIG:=sqI G (Lp.aestronglyMeasurable G) hG
  have hR : Integrable (fun x=>(G x-U x)*U x*(u x)^2) τ := by
    apply ((memLp_two_iff_integrable_sq hmτ.aestronglyMeasurable).mp hmτ).bdd_mul
      ((Lp.aestronglyMeasurable G).sub hUas |>.mul hUas) (c:=(M+M)*M)
    filter_upwards [hG,hUτ] with y hGy hUy
    rw [Pi.mul_apply,Pi.sub_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hGy hUy)) hUy (abs_nonneg _) (add_nonneg hM hM)
  have hW : (∫ x,(U x)^2*(u x)^2∂τ)+2*(∫ x,(G x-U x)*U x*(u x)^2∂τ)≤
      (∫ x,(G x)^2*(u x)^2∂τ) := by
    rw [←integral_const_mul,←integral_add hIU (hR.const_mul 2)]
    apply integral_mono_ae (hIU.add (hR.const_mul 2)) hIG
    exact Eventually.of_forall fun x=>by
      change U x^2*u x^2+2*((G x-U x)*U x*u x^2)≤G x^2*u x^2
      nlinarith only [sq_nonneg ((G x-U x)*u x)]
  have hGreen : δ*s*(∫ x,D x*U x*(u x)^2∂μ)=∫ x,(G x-U x)*U x*(u x)^2∂τ := by
    rw [weighted_integral_eq_mul h,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    change (δ*s)*(D x*U x*(u x)^2)=ρ x*((G x-U x)*U x*(u x)^2)
    rw [←mul_assoc,←mul_assoc,hx]
    ring
  have hv : (∫ x,‖roundH2Gradient F x‖^2*(u x)^2∂μ)=∫ x,(u x)^2*‖roundH2Gradient F x‖^2∂μ :=
    integral_congr_ae (Eventually.of_forall fun _=>mul_comm _ _)
  change (∫ x,U x^2*u x^2∂τ)+δ*s*(∫ x,‖roundH2Gradient F x‖^2*u x^2∂μ)≤_
  rw [hv]
  have hCC := mul_le_mul_of_nonneg_left hC d.le
  nlinarith only [hCC,hW,hGreen,mul_le_mul_of_nonneg_left hCB (mul_nonneg (by norm_num : (0:ℝ)≤4) d.le)]

end YauGap.Recovery
