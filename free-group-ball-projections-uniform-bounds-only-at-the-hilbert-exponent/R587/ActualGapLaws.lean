module
public import R587.ActualGapTailSum
public import Mathlib.Probability.ProbabilityMassFunction.Basic
@[expose] public section
noncomputable section
namespace R587
open scoped ENNReal Topology BigOperators
open Set Filter MeasureTheory
/-- Actual small projection with all data tied to the same physical
rank-two adjacency. -/
structure SmallRadialProjection (k:ℕ) where
  k_ge:2≤k
  angle:ℝ
  angle_mem:angle∈Icc 0 (Real.pi/2)
  Q:GPPWOp
  mem:Q∈groupVN FreeRankTwo
  selfadjoint:IsSelfAdjoint Q
  idem:Q*Q=Q
  norm_le:‖Q‖≤1
  strong:∀x,Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos angle) n x) atTop (𝓝 (Q x))
  trace:groupVectorTrace Q=(1/(k:ℝ):ℝ)

theorem smallRadialProjection_nonempty {k:ℕ}(hk:2≤k):Nonempty (SmallRadialProjection k):=by
  obtain ⟨a,ha,Q,hQ,hs,hi,hn,hstrong,ht⟩:=exists_small_rankTwo_projection hk
  exact ⟨⟨hk,a,ha,Q,hQ,hs,hi,hn,hstrong,ht⟩⟩

variable {k:ℕ}
def SmallRadialProjection.centered (D:SmallRadialProjection k):GPPWOp:=
  D.Q-(1/(k:ℝ))•(1:GPPWOp)

theorem SmallRadialProjection.k_pos (D:SmallRadialProjection k):(0:ℝ)<k:=by
  exact_mod_cast (show 0 < k by have := D.k_ge; omega)

theorem SmallRadialProjection.centered_mem (D:SmallRadialProjection k):
    D.centered∈groupVN FreeRankTwo:=by
  apply sub_mem D.mem
  change ((1/(k:ℝ):ℝ):ℂ)•(1:GPPWOp)∈(groupVN FreeRankTwo).toStarSubalgebra
  exact (groupVN FreeRankTwo).toStarSubalgebra.smul_mem (one_mem _) _

theorem SmallRadialProjection.angle_mass (D:SmallRadialProjection k):
    radialAngleMass D.angle=1/(k:ℝ):=by
  have h₁:=radialCutoff_trace_limit (2*gppwSqrt*Real.cos D.angle)
  have h₂:Tendsto (fun n=>(groupVectorTrace (radialCutoffOp (2*gppwSqrt*Real.cos D.angle) n)).re)
      atTop (𝓝 (groupVectorTrace D.Q).re):=
    by
      -- direct trace continuity is only required on the trace column
      unfold groupVectorTrace
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_const_nhds.inner (D.strong deltaIdentity))
  -- the trace-column limit determines the actual angle mass
  have H:=tendsto_nhds_unique h₁ h₂
  rw [radialCutIndicator_integral ⟨D.angle_mem.1,D.angle_mem.2.trans (by linarith [Real.pi_pos])⟩,D.trace] at H
  simpa using H

theorem SmallRadialProjection.Q_column_mass (D:SmallRadialProjection k):
    ‖D.Q deltaIdentity‖^2=1/(k:ℝ):=by
  have H:=groupVectorTrace_star_mul D.Q
  rw [D.selfadjoint.star_eq,D.idem,D.trace] at H
  exact_mod_cast H.symm

theorem SmallRadialProjection.centered_column_mass (D:SmallRadialProjection k):
    ‖D.centered deltaIdentity‖^2=(1-1/(k:ℝ))/(k:ℝ):=by
  let q:ℝ:=1/(k:ℝ)
  have hs:star D.centered=D.centered:=by
    unfold SmallRadialProjection.centered
    rw [star_sub,D.selfadjoint.star_eq,star_smul,star_one,star_trivial]
  have he: D.centered*D.centered=(1-2*q)•D.Q+q^2•(1:GPPWOp):=by
    unfold SmallRadialProjection.centered
    change (D.Q-q•1)*(D.Q-q•1)=_
    rw [sub_mul,mul_sub,mul_sub,D.idem,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,one_mul,smul_smul]
    rw [sub_smul,one_smul,mul_smul,pow_two]
    module
  have H:=groupVectorTrace_star_mul (D.centered)
  rw [hs,he,groupVectorTrace_add,groupVectorTrace_real_smul,groupVectorTrace_real_smul,D.trace,groupVectorTrace_one] at H
  rw [div_eq_mul_one_div]
  change ‖D.centered deltaIdentity‖^2=(1-q)*q
  change ((1-2*q:ℝ):ℂ)*(q:ℂ)+((q^2:ℝ):ℂ)*1=((‖D.centered deltaIdentity‖^2:ℝ):ℂ) at H
  rw [mul_one,←Complex.ofReal_mul,←Complex.ofReal_add] at H
  have hh':(1-2*q)*q+q^2=‖D.centered deltaIdentity‖^2:=by exact_mod_cast H
  nlinarith

/-- Real coefficient weights of Q and its centered version. -/
def gapNuReal (D:SmallRadialProjection k)(g:FreeRankTwo):ℝ:=(k:ℝ)*‖(D.Q deltaIdentity) g‖^2

def gapNuCenteredReal (D:SmallRadialProjection k)(g:FreeRankTwo):ℝ:=
  (k:ℝ)/(1-1/(k:ℝ))*‖(D.centered deltaIdentity) g‖^2

theorem gapCenteredNormalizer_pos (D:SmallRadialProjection k):0<1-1/(k:ℝ):=by
  have h:(2:ℝ)≤k:=by exact_mod_cast D.k_ge
  apply sub_pos.mpr
  apply (div_lt_iff₀ D.k_pos).mpr
  linarith

theorem gapNuReal_summable (D:SmallRadialProjection k):Summable (gapNuReal D):=
  (groupColumn_square_summable _).mul_left _

theorem gapNuCenteredReal_summable (D:SmallRadialProjection k):Summable (gapNuCenteredReal D):=
  (groupColumn_square_summable _).mul_left _

theorem gapNuReal_sum (D:SmallRadialProjection k):(∑' g,gapNuReal D g)=1:=by
  unfold gapNuReal
  rw [tsum_mul_left,groupColumn_square_sum,D.Q_column_mass]
  field_simp [D.k_pos.ne']

theorem gapNuCenteredReal_sum (D:SmallRadialProjection k):(∑' g,gapNuCenteredReal D g)=1:=by
  unfold gapNuCenteredReal
  rw [tsum_mul_left,groupColumn_square_sum,D.centered_column_mass]
  have hk : (k:ℝ)-1≠0:=by
    have h:(2:ℝ)≤k:=by exact_mod_cast D.k_ge
    linarith
  field_simp [D.k_pos.ne', (gapCenteredNormalizer_pos D).ne',hk]

/-- Both laws are actual normalized squared Fourier coefficient PMFs,
on the full countable rank-two group. -/
def gapNu (D:SmallRadialProjection k):PMF FreeRankTwo:=
  ⟨fun g=>ENNReal.ofReal (gapNuReal D g),by
    apply (CompleteLattice.summable : Summable (fun g=>ENNReal.ofReal (gapNuReal D g))).hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by unfold gapNuReal;positivity) (gapNuReal_summable D),gapNuReal_sum]
    simp⟩

def gapNuCentered (D:SmallRadialProjection k):PMF FreeRankTwo:=
  ⟨fun g=>ENNReal.ofReal (gapNuCenteredReal D g),by
    apply (CompleteLattice.summable : Summable (fun g=>ENNReal.ofReal (gapNuCenteredReal D g))).hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by unfold gapNuCenteredReal;positivity [gapCenteredNormalizer_pos D])
      (gapNuCenteredReal_summable D),gapNuCenteredReal_sum]
    simp⟩

theorem gapCentered_coeff_nonidentity (D:SmallRadialProjection k){g:FreeRankTwo}(hg:g≠1):
    (D.centered deltaIdentity) g=(D.Q deltaIdentity) g:=by
  unfold SmallRadialProjection.centered
  rw [_root_.sub_apply,_root_.smul_apply]
  change (D.Q deltaIdentity) g-(1/(k:ℝ))•(deltaIdentity:GroupHilbert FreeRankTwo) g=_
  rw [deltaIdentity,lp.single_apply_ne _ _ _ hg,smul_zero,sub_zero]

/-- Literal equation (7.2), all nonidentity coefficients, no
distributional approximation. -/
theorem gapNuCenteredReal_ratio (D:SmallRadialProjection k){g:FreeRankTwo}(hg:g≠1):
    gapNuCenteredReal D g=gapNuReal D g/(1-1/(k:ℝ)):=by
  unfold gapNuCenteredReal gapNuReal
  rw [gapCentered_coeff_nonidentity D hg]
  ring

end R587
