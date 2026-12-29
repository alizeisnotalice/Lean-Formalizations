module
public import R532.ActualCrossingSmoothDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- Bounded compactly supported input testing follows from actual
Schwartz testing, keeping both L² and Lᵖ errors under control. -/
theorem actualCrossing_dual_supported {p A:ℝ}(hp:2≤p)(hA:0≤A)(f:ActualL2)
    (H:∀v:SchwartzMap ℝ ℂ,‖⟪f,v.toLp 2 volume⟫_ℂ‖≤A*lpNorm v (ENNReal.ofReal p) volume)
    {r:ℝ}(hr:0<r)(g:ℝ→ℂ)(hg:Measurable g)(hg2:MemLp g 2 volume)
    (hgp:MemLp g (ENNReal.ofReal p) volume)(hgs:∀x∉closedBall (0:ℝ) r,g x=0):
    ‖⟪f,hg2.toLp g⟫_ℂ‖≤A*lpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨C,hC,hApprox⟩:=actualCrossing_smooth_approx hp hr g hg hgp hgs
  have hpE:1≤ENNReal.ofReal p:=by simpa using ENNReal.ofReal_le_ofReal (show 1≤p by linarith)
  apply le_of_forall_pos_le_add
  intro η hη
  let ε:=η/(1+A+‖f‖*C)
  have hε:0<ε:=by dsimp[ε];positivity
  obtain ⟨v,hvp,hv2⟩:=hApprox ε hε
  have hp0:ENNReal.ofReal p≠0:=(zero_lt_one.trans_le hpE).ne'
  have hvP:MemLp v (ENNReal.ofReal p) volume:=v.memLp _ hp0 volume
  have hV:lpNorm v (ENNReal.ofReal p) volume≤lpNorm g (ENNReal.ofReal p) volume+ε:=by
    have he:(v:ℝ→ℂ)=((v:ℝ→ℂ)-g)+g:=by abel
    calc
      _=lpNorm (((v:ℝ→ℂ)-g)+g) (ENNReal.ofReal p) volume:=congrArg (fun w=>lpNorm w _ volume) he
      _≤lpNorm ((v:ℝ→ℂ)-g) (ENNReal.ofReal p) volume+lpNorm g (ENNReal.ofReal p) volume:=
        lpNorm_add_le (hvP.sub hgp) hpE
      _≤_:=by
        rw [←toReal_eLpNorm]
        have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hvp
        rw [ENNReal.toReal_ofReal hε.le] at h
        linarith
  have hDiff:‖v.toLp 2 volume-hg2.toLp g‖≤C*ε:=by
    have h2:=v.memLp 2 (by norm_num) volume
    have he:v.toLp 2 volume=h2.toLp v:=by unfold SchwartzMap.toLp;rw [dif_neg (by norm_num)]
    rw [he,←MemLp.toLp_sub h2 hg2,Lp.norm_toLp]
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hv2
    rw [ENNReal.toReal_ofReal (mul_nonneg hC hε.le)] at h
    exact h
  calc
    _=‖⟪f,v.toLp 2 volume⟫_ℂ+⟪f,hg2.toLp g-v.toLp 2 volume⟫_ℂ‖:=by rw [←inner_add_right];congr 2;abel
    _≤‖⟪f,v.toLp 2 volume⟫_ℂ‖+‖⟪f,hg2.toLp g-v.toLp 2 volume⟫_ℂ‖:=norm_add_le _ _
    _≤A*lpNorm v (ENNReal.ofReal p) volume+‖f‖*‖hg2.toLp g-v.toLp 2 volume‖:=
      add_le_add (H v) (norm_inner_le_norm _ _)
    _≤A*(lpNorm g (ENNReal.ofReal p) volume+ε)+‖f‖*(C*ε):=add_le_add
      (mul_le_mul_of_nonneg_left hV hA) (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev];exact hDiff) (norm_nonneg _))
    _≤A*lpNorm g (ENNReal.ofReal p) volume+η:=by
      have hEq:(1+A+‖f‖*C)*ε=η:=by dsimp[ε];field_simp
      nlinarith only [hEq,hε.le]

end
end R532
