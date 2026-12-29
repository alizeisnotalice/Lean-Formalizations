module
public import R532.ActualAnnularCubicAggregation
public import Mathlib.Algebra.Order.GroupWithZero.Finset

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem annularForward_smul (ν:Measure ℝ)(k:ℝ→ℝ→ℂ)(g:AnnularL2 ν)(t:ℂ)(u:ℝ):
    annularFiniteForward ν k (t•g:AnnularL2 ν) u=t*annularFiniteForward ν k g u:=by
  unfold annularFiniteForward
  rw[←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t g] with ξ hξ
  rw[hξ,Pi.smul_apply,smul_eq_mul]
  ring

theorem fullForward_norm_smul (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 baseν)(t:ℂ)(u:ℝ):
    ‖P.fullForward G χ (t•g) u‖=‖t‖*‖P.fullForward G χ g u‖:=by
  rw[fullForward,annularForward_smul,norm_mul]
  rfl

theorem dyadicForward_norm_smul (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 baseν)(t:ℂ)(j k:ℕ)(u:ℝ):
    ‖P.dyadicForward G χ (t•g) j k u‖=‖t‖*‖P.dyadicForward G χ g j k u‖:=by
  rw[dyadicForward,annularForward_smul,norm_mul]
  rfl

theorem dyadicMax_smul (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 baseν)(t:ℂ)(j:ℕ)(u:ℝ):
    P.dyadicMax G χ (t•g) j u=‖t‖*P.dyadicMax G χ g j u:=by
  unfold dyadicMax
  simp_rw[dyadicForward_norm_smul,mul_comm ‖t‖]
  exact (Finset.sup'_mul₀ (norm_nonneg t) _ _ _).symm

theorem broadNarrowSum_smul (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 baseν)(t:ℂ)(K β ζ:ℝ)(N:ℕ)(u:ℝ):
    P.broadNarrowSum G χ (t•g) K β ζ N u=‖t‖*P.broadNarrowSum G χ g K β ζ N u:=by
  unfold broadNarrowSum
  simp_rw[dyadicMax_smul]
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem local_broad_mass_homogeneous (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ dA:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B Dχ:ℝ)(hB:0≤B)(hDχ:0<Dχ)(hχB:∀ξ,‖χ ξ‖≤Dχ)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (hχCentral:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    (g:AnnularL2 baseν)
    (Cphase:ℕ→ℝ)(D b Cb c ζ ε:ℝ)(hD:0≤D)(hDε:D≤ε/4)(hCb:0<Cb)(hζ:0<ζ)(hζε:ζ≤ε/10000)
    (hε:0<ε)(hε1:ε<1/20)(hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hm:1≤volume.real E)(hAt:AnnularGraph.SharpBroadAt Cphase D b Cb c ζ ((volume.real E)^4)):
    let m:=volume.real E
    let K:=m^4
    let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
    let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
    ∃N:ℕ,
    (∫u in E,‖P.fullForward G χ g u‖)≤
      (9*A0*Real.sqrt (4+C0)+18*(1+C0))*m^(2/3+ε/2)*‖g‖+
      ∫u in E,P.broadNarrowSum G χ g K (b/2) ζ N u:=by
  let m:=volume.real E
  let K:=m^4
  let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
  let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
  by_cases h:g=0
  · subst g
    refine ⟨0,?_⟩
    have hz:∀u,‖P.fullForward G χ (0:AnnularL2 baseν) u‖=0:=by
      intro u
      have H:=fullForward_norm_smul P G χ (0:AnnularL2 baseν) 0 u
      simpa using H
    simp [hz,broadNarrowSum]
  have hg:0<‖g‖:=norm_pos_iff.mpr h
  let t:ℂ:=‖g‖
  have ht:t≠0:=by change (‖g‖:ℂ)≠0;exact_mod_cast hg.ne'
  let g₀:AnnularL2 baseν:=t⁻¹•g
  have he:t•g₀=g:=by dsimp[g₀];rw[smul_smul,mul_inv_cancel₀ ht,one_smul]
  have hn:‖t‖=‖g‖:=by simp[t,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg g)]
  have hgn:‖g₀‖≤1:=by
    unfold g₀
    rw[norm_smul,norm_inv,hn,inv_mul_cancel₀ hg.ne']
  obtain ⟨N,_,H⟩:=P.local_broad_mass_at G hE hVol χ dA hχ hφ hA hdA hDA B Dχ hB hDχ hχB hSup hχCentral
    g₀ hgn Cphase D b Cb c ζ ε hD hDε hCb hζ hζε hε hε1 hPhase hm hAt
  refine ⟨N,?_⟩
  have H':=mul_le_mul_of_nonneg_left H (norm_nonneg t)
  rw[←he]
  simp_rw[fullForward_norm_smul,broadNarrowSum_smul,integral_const_mul]
  rw[hn,he]
  change ‖g‖*(∫u in E,‖P.fullForward G χ g₀ u‖)≤_
  rw[hn] at H'
  nlinarith [H']

end
end R532.AnnularPhase
