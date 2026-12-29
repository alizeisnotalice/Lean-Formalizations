module
public import R532.ActualAnnularForwardSchur

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ComplexConjugate Interval
noncomputable section

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

def frequencyKernel (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)(u ξ:ℝ):ℂ:=
  χ ξ*actualPhaseExp (P.phase (G.X u) (G.T u)) ξ

def cutoffSquare (χ:ℝ→ℂ)(ξ:ℝ):ℂ:=χ ξ*conj (χ ξ)

theorem frequencyKernel_measurable (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi):
    Measurable (uncurry (P.frequencyKernel G χ)):=by
  have hX:=G.hX
  have hT:=G.hT
  unfold frequencyKernel uncurry actualPhaseExp phase
  fun_prop

theorem frequencyKernel_norm (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)(u ξ:ℝ):
    ‖P.frequencyKernel G χ u ξ‖=‖χ ξ‖:=by rw[frequencyKernel,norm_mul,actualPhaseExp_norm,mul_one]

theorem frequencyKernel_gram (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hab:a≤b)(u v:ℝ):
    actualFiniteGramKernel (volume.restrict (Ioc a b)) (P.frequencyKernel G χ) u v=
      P.graphKernel G (cutoffSquare χ) u v:=by
  unfold actualFiniteGramKernel graphKernel
  rw[intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    unfold frequencyKernel cutoffSquare actualPhaseExp phase
    dsimp only
    rw[map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw[show ((↑((G.X u-G.X v)*ξ+(G.T u-G.T v)*P.phi ξ):ℂ)*Complex.I)=
      (↑(G.X u*ξ+G.T u*P.phi ξ):ℂ)*Complex.I+
        (↑(G.X v*ξ+G.T v*P.phi ξ):ℂ)*(-Complex.I) by push_cast;ring,
      Complex.exp_add]
    ring

theorem cutoffSquare_real (χ:ℝ→ℂ)(ξ:ℝ):cutoffSquare χ ξ=(‖χ ξ‖^2:ℝ):=by
  rw[cutoffSquare,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Literal physical restricted L² estimate (eq:local2), with arbitrary
sharp interval endpoints a,b inside the curvature phase class. The
displayed coefficient depends on the true amplitude variation and the
graph bound, and not on the output mass or input test. -/
theorem graph_local2_square (P:AnnularPhase a b)(G:AnnularGraph E)(hab:a≤b)
    (χ dA:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (U:Set ℝ)(hU:MeasurableSet U)(hUE:U⊆E)(m:ℝ)(hm:0≤m)(hVol:volume U≤ENNReal.ofReal m)
    (g:ℝ→ℂ)(hg:Measurable g)(hg2:MemLp g 2 (volume.restrict (Ioc a b))):
    let C:=2*((b-a)*B^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation (cutoffSquare χ) dA a b)*Real.sqrt G.W
    ∫x in U,‖annularFiniteForward (volume.restrict (Ioc a b)) (P.frequencyKernel G χ) g x‖^2≤
      (3*C*Real.sqrt m)*(∫ξ in Ioc a b,‖g ξ‖^2):=by
  let μ:=volume.restrict U
  let ν:=volume.restrict (Ioc a b)
  let k:=P.frequencyKernel G χ
  let C:=2*((b-a)*B^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation (cutoffSquare χ) dA a b)*Real.sqrt G.W
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hVol.trans_lt ENNReal.ofReal_lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  have hC:0≤C:=by
    have H:=variation_nonneg (cutoffSquare χ) dA hab
    dsimp[C];positivity
  have hKM:Measurable (uncurry k):=P.frequencyKernel_measurable G χ hχ hφ
  have hKB:∀u ξ,‖k u ξ‖≤B:=fun u ξ=>by simpa only [k,frequencyKernel_norm] using hχB ξ
  have hS:∀ξ∈Icc a b,‖cutoffSquare χ ξ‖≤B^2:=by
    intro ξ _
    rw[cutoffSquare_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hχB ξ) 2
  have hKer:∀u∈U,∀v∈U,u≠v→‖P.graphKernel G (cutoffSquare χ) u v‖≤C*actualPowerRow u v:=
    fun u hu v hv hne=>P.graphKernel_row_envelope G hab _ dA hA hdA hDA (B^2) (sq_nonneg _) hS u v (hUE hu) (hUE hv) hne
  have hRev:∀u∈U,∀v∈U,u≠v→‖P.graphKernel G (cutoffSquare χ) u v‖≤C*actualPowerRow v u:=by
    intro u hu v hv hne
    have H:=hKer u hu v hv hne
    unfold actualPowerRow at H ⊢
    rwa[abs_sub_comm]
  have hK0:Measurable (fun p:ℝ×ℝ=>P.graphKernel G (cutoffSquare χ) p.1 p.2):=
    P.graphKernel_measurable G hab _ (hχ.mul (Complex.continuous_conj.measurable.comp hχ)) hφ
  change ∫x,‖annularFiniteForward ν k g x‖^2∂μ≤(3*C*Real.sqrt m)*(∫ξ,‖g ξ‖^2∂ν)
  apply annularForward_L2 μ ν k g hKM hg hg2 B _ hB (by positivity) hKB
  intro h hh D hD hH
  apply annular_finite_gram_schur μ ν k h hKM hh B D hB hD hKB hH _ (by positivity)
  simp_rw[show ∀u v,actualFiniteGramKernel ν k u v=P.graphKernel G (cutoffSquare χ) u v from
    fun u v=>P.frequencyKernel_gram G χ hab u v]
  exact annular_graph_row_schur hU hUE G (P.graphKernel G (cutoffSquare χ)) hK0 C m hC hm hVol hKer hRev
    (fun u=>ENNReal.ofReal ‖h u‖) hh.norm.ennreal_ofReal

end AnnularPhase
end
end R532
