module
public import R604.HelperHilbertDensityReceiver
public import R604.HelperAugmentedOriginalLabels
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal SchwartzMap Topology Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem actual_line_norm_to_schwartz_square (n:ℕ)(E:Finset (Ambient (n+1)))(B:ℝ≥0∞)
    (hB:strongOperatorNorm 2 (lineMaximal E)≤B)(f:AmbientPacket (n+1)):
    (∫⁻x,(lineMaximal E f x)^2∂volume)≤B^2*ENNReal.ofReal ‖f.toLp 2‖^2:=by
  let V:=ENNReal.ofReal ‖f.toLp 2‖^2
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^2))=V:=by
    unfold V
    rw [ambientL2_square]
    apply lintegral_congr_ae
    filter_upwards [f.coeFn_toLp (p:=2) (μ:=volume) (by norm_num)] with x hx
    rw [hx]
  have hFin:V≠⊤:=by unfold V;finiteness
  have hM:=line_finite_strong_two n E f f.continuous.aestronglyMeasurable (hI.symm ▸ hFin)
  by_cases hz:V=0
  · rw [hI,hz,mul_zero] at hM
    change _≤B^2*V
    rw [hz,mul_zero]
    exact hM.2
  have hf:MemLp f 2 volume:=f.memLp 2 (by norm_num)
  have hE:eLpNorm f 2 volume=V^(1/2:ℝ):=by rw [eLpNorm_two_power f.continuous.aestronglyMeasurable,hI]
  have hNE:V^(1/2:ℝ)≠0:=by
    intro h
    have h2:=ennreal_rpow_half_two V
    rw [h,zero_pow (by norm_num:2≠0)] at h2
    exact hz h2.symm
  have hN:eLpNorm f 2 volume≠0:=by rw [hE];exact hNE
  have H:eLpNorm (lineMaximal E f) 2 volume/eLpNorm f 2 volume≤B:=by
    apply LE.le.trans (b:=strongOperatorNorm 2 (lineMaximal E))
    · unfold strongOperatorNorm
      exact le_iSup_of_le (f:Ambient (n+1)→ℂ) (le_iSup_of_le hf (le_iSup_of_le hN le_rfl))
    · exact hB
  rw [hE,eLpNorm_ENN_two_power hM.1] at H
  have hNF:V^(1/2:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFin
  have H':(∫⁻x,(lineMaximal E f x)^2)^(1/2:ℝ)≤B*V^(1/2:ℝ):=
    (ENNReal.div_le_iff_le_mul (Or.inl hNE) (Or.inl hNF)).mp H
  have HH:=pow_le_pow_left' H' 2
  rw [mul_pow,ennreal_rpow_half_two,ennreal_rpow_half_two] at HH
  exact HH

/-- Literal local Hilbert norm bound consuming only the actual positive bound
and actual repeated graph carrier. All Schwartz-to-physical and L² density
interfaces are internal. -/
theorem actual_hilbert_augmented_local_norm (n k:ℕ):
    ∃p:ℕ[X],∃C A:ℝ≥0∞,C≠⊤∧A≠⊤∧
    ∀{D N:ℕ}{S:Set (Ambient (n+1))},GroupCarrier D k S (fun v (_:Fin 2)=>v)→
      ∀E:Finset (Ambient (n+1)),(∀v∈E,v∈S)→(∀v∈E,v≠0)→E.card≤N→
      ∀B:ℝ≥0∞,B≠⊤→strongOperatorNorm 2 (lineMaximal E)≤B→
        strongOperatorNorm 2 (lineHilbertMaximal E)≤
          (4*(C*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N+A*B^2))^(1/2:ℝ):=by
  obtain ⟨L,P,p,C,hC,H⟩:=original_augmented_maximal_bound (n+1) n 1 1 k
  obtain ⟨M,hM,hMD⟩:=hilbertJointPacket_derivative_bound L
  obtain ⟨R,hR,HR⟩:=actual_schwartz_hilbert_augmented_domination (n:=n)
  let C0:=C*(ENNReal.ofReal (M*(2:ℝ)^L+1))^P
  let A:= (ENNReal.ofReal R)^2
  refine ⟨p,C0,A,by unfold C0;finiteness,by unfold A;finiteness,?_⟩
  intro D N S hS E hES hE hN B hB hLine
  let K:=2*(C0*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N+A*B^2)
  have hScale:groupScaleSquared k N≠⊤:=by
    by_cases h0:k=0
    · simp [groupScaleSquared,h0]
    by_cases h1:k=1
    · simp [groupScaleSquared,h0,h1]
    simp only [groupScaleSquared,h0,h1,if_false]
    have hk:2≤k:=by omega
    have hk':(2:ℝ)≤k:=by exact_mod_cast hk
    exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) (by positivity)) (by norm_num)
  have hK:K≠⊤:=by unfold K C0 A;finiteness
  have hSch:∀f:AmbientPacket (n+1),(∫⁻x,(lineHilbertMaximal E f x)^2∂volume)≤K*ENNReal.ofReal ‖f.toLp 2‖^2:=by
    intro f
    let V:=fun v:Ambient (n+1)=>(fun _:Fin (1+1)=>v)
    let G:=augmentedPsiMaxRat hilbertJointPacket E (fun v (_:Fin 1)=>v) (fun v (_:Fin 1)=>v) (f.toLp 2)
    let U:=ENNReal.ofReal ‖f.toLp 2‖^2
    have hG:(∫⁻x,(G x)^2)≤C0*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*U:=by
      have hG0:=H hilbertJointPacket 2 M (by norm_num) hM hilbertJointPacket_support hMD (V:=V) hS E id hES N hN (f.toLp 2)
      change _≤C0*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*U at hG0
      exact hG0
    have hL:=actual_line_norm_to_schwartz_square n E B hLine f
    have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^2))=U:=by
      unfold U;rw [ambientL2_square];apply lintegral_congr_ae
      filter_upwards [f.coeFn_toLp (p:=2) (μ:=volume) (by norm_num)] with x hx;rw [hx]
    have hU:U≠⊤:=by unfold U;finiteness
    have hLM: AEMeasurable (lineMaximal E f) volume:=(line_finite_strong_two n E f f.continuous.aestronglyMeasurable (hI.symm ▸ hU)).1
    have hPt:∀ᵐx∂volume,(lineHilbertMaximal E f x)^2≤2*((G x)^2+A*(lineMaximal E f x)^2):=by
      filter_upwards [HR E hE f] with x hx
      exact (pow_le_pow_left' hx 2).trans (by unfold A;rw [←mul_pow];exact ennreal_add_sq_le _ _)
    apply (lintegral_mono_ae hPt).trans
    rw [lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤),
      lintegral_add_left (augmentedPsiMaxRat_measurable _ _ _ _ _ |>.pow_const 2),
      lintegral_const_mul' _ _ (by unfold A;finiteness)]
    exact (mul_le_mul' le_rfl (add_le_add hG (mul_le_mul' le_rfl hL))).trans_eq (by unfold K U;ring)
  apply (actual_hilbert_operator_norm_density_receiver n E hE K hK hSch).trans_eq
  unfold K
  congr 1
  ring

end
end R604
