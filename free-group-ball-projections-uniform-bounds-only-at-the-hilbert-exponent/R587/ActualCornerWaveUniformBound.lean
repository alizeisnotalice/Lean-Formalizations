module
public import R587.ActualCornerWaveOrthogonality
@[expose] public section
noncomputable section
namespace R587
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem cornerWaveV_uniform_cos {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj:ℝ)(hs:|t-tj|≤4*h){θ:ℝ}(hθ:θ∈Icc 0 Real.pi):
    ‖cornerWaveVScalar σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖≤6:=by
  let δ:=h^2
  let V:=fun θ:ℝ=>cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1/16:=by unfold δ;nlinarith
  have hC:Continuous V:=cornerWaveVScalar_continuous_cos hσ (by linarith) hδ (by linarith) _ _ _
  have hClosed:IsClosed {θ:ℝ|‖V θ‖≤6}:=isClosed_le hC.norm continuous_const
  have hSub:Ioo (0:ℝ) Real.pi⊆{θ:ℝ|‖V θ‖≤6}:=by
    intro θ hθ
    let Z:=cornerTwoWave δ (t-tj) (θ-Real.pi/2)
    have hZ:‖Z‖≤5:=cornerTwoWave_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
    have H:=actual_cornerWaveV_error hσ hσh hδ hδ1 hh (by linarith) t tj θ hs hθ
    change ‖V θ-Z‖≤_ at H
    obtain ⟨hA,hB⟩:=cornerUseful_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
    have hU:=mul_le_mul_of_nonneg_left (show ‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖+
      ‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖≤4 by linarith) (by positivity:0≤48*h)
    have hδh:δ≤h/1000:=by unfold δ;nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
    change ‖V θ‖≤6
    linarith [norm_sub_norm_le (V θ) Z]
  have hhSub:=closure_minimal hSub hClosed
  rw [closure_Ioo Real.pi_pos.ne] at hhSub
  exact hhSub hθ

theorem cornerWaveV_uniform_Icc {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj:ℝ)(hs:|t-tj|≤4*h){x:ℝ}(hx:x∈Icc (-1:ℝ) 1):
    ‖cornerWaveVScalar σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t x‖≤6:=by
  rw [←Real.cos_arccos hx.1 hx.2]
  exact cornerWaveV_uniform_cos hσ hσh hh hh1 t tj hs ⟨Real.arccos_nonneg x,Real.arccos_le_pi x⟩

theorem cornerWaveOperator_norm {a:A}(ha:IsSelfAdjoint a)(hspec:spectrum ℝ a⊆Icc (-1) 1)
    {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj:ℝ)(hs:|t-tj|≤4*h):
    ‖cornerWaveOperator a σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t‖≤6:=by
  unfold cornerWaveOperator
  apply norm_cfc_le (by norm_num)
  intro z hz
  have hx:=hspec (ha.spectrumRestricts.apply_mem hz)
  change z.re∈Icc (-1:ℝ) 1 at hx
  rw [cornerWaveFunction,cornerWaveClamp_eq hx]
  exact cornerWaveV_uniform_Icc hσ hσh hh hh1 t tj hs hx

theorem cornerWaveOperator_order_bound {a:A}(ha:IsSelfAdjoint a)(hspec:spectrum ℝ a⊆Icc (-1) 1)
    {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj:ℝ)(hs:|t-tj|≤4*h):
    let V:=cornerWaveOperator a σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t
    V*star V≤(36:ℝ)•1:=by
  dsimp only
  let V:=cornerWaveOperator a σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t
  have hV:‖V‖≤6:=cornerWaveOperator_norm ha hspec hσ hσh hh hh1 t tj hs
  have h:= (mul_star_self_nonneg V).isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  apply smul_le_smul_of_nonneg_right _ (show 0≤(1:A) from zero_le_one)
  calc
    ‖V*star V‖≤‖V‖*‖star V‖:=norm_mul_le _ _
    _≤36:=by rw [norm_star];nlinarith [norm_nonneg V]

end R587
