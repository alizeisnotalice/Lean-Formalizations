module
public import R532.ActualAnnularMenuResidual
public import R532.ActualAnnularBroadMassSum

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

/-- On a true broad part of a given square, the actual localized
frequency L² vector yields both required moments, no loss in the
number of physical squares. -/
theorem localized_broad_moments (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
    (Cphase Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)(hφ:Measurable P.phi)
    (D γ b Cb c ζ:ℝ)(hD:0≤D)(hCb:0<Cb)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)
    (hγ1:γ≤1)(hb:0<b)(hb1:b<1)(hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hBroad:ActualBroadBound (9/8) D γ b Cb Cphase Ctest c):
    ∃K₀≥2,∀K≥K₀,∀o:Plane,∀χ:ℝ→ℂ,∀B≥0,Measurable χ→(∀ξ,‖χ ξ‖≤B)→
      (∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)→
      ∀g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)),∀U:Set ℝ,MeasurableSet U→U⊆E→volume U≠⊤→
      (∀u∈U,G.planeMap u∈annularSharpBroad P.phi (annularFrequencyRep g χ)
        (halfOpenSquare o (K^2)) K (b/2) ζ)→
      let F:=fun u=>‖annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2))
        (P.intervalTest G χ (fun _=> -2) (fun _=>2)) g u‖
      let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
      (∫u in U,F u)≤A*(volume.real U)^(2/3:ℝ)*‖g‖ ∧
      (∫u in U,F u^2)≤A^2*(volume.real U)^(1/3:ℝ)*‖g‖^2:=by
  obtain ⟨K₀,hK₀,hLarge⟩:=G.graph_broad_cube Cphase Ctest hC D γ b Cb c ζ
    hD hCb hζ hγ hγζ hγ1 hb hb1 hBroad
  refine ⟨K₀,hK₀,?_⟩
  intro K hK o χ B hB hχ hχB hχSupp g U hUM hU hVol hGood
  let ν:=volume.restrict (Ioc (-2:ℝ) 2)
  let F:=fun u=>‖annularFiniteForward ν (P.intervalTest G χ (fun _=> -2) (fun _=>2)) g u‖
  let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
  let h:=annularFrequencyRep g χ
  let L:=∫ξ,‖h ξ‖^2
  have hh:Measurable h:=annularFrequencyRep_measurable g χ hχ
  obtain ⟨hL,hLE⟩:=annularFrequencyRep_L2 g χ B hB hχ hχB
  have hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-9/8:ℝ) (9/8)∨h ξ=0:=ae_of_all _ fun ξ=>by
    by_cases H:ξ∈Icc (-9/8:ℝ) (9/8)
    · exact Or.inl H
    · right;unfold h annularFrequencyRep
      by_cases hξ:ξ∈Ioc (-2:ℝ) 2 <;> simp [hξ,hχSupp ξ H]
  have hKpos:0<K:=by linarith[hK₀.trans hK]
  have hW:0<G.W:=by linarith[G.hW]
  have hPi:0<2*Real.pi:=Real.two_pi_pos
  have hL0:0≤L:=integral_nonneg fun _=>sq_nonneg _
  have hCube:=hLarge K hK o P.phi h hφ hPhase hh hL hSupp U hUM hU hVol hGood
  have he:∀u,‖actualPhaseEvolution P.phi h (fun _=>1) (G.planeMap u)‖^3=F u^3/(2*Real.pi)^3:=by
    intro u
    unfold h F
    rw[P.frequencyRep_full G χ g, norm_div,norm_mul]
    norm_num [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,div_pow,ν]
  simp_rw[he,integral_div] at hCube
  have hCube' :=(div_le_iff₀ (pow_pos hPi 3)).mp hCube
  let C:=2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ))
  have hC0:0≤C:=by dsimp[C];positivity
  have hEq:(2*G.W*((Cb*K^D*L)^(3/2:ℝ)+8*K^(-13:ℝ)*L^(3/2:ℝ)))*(2*Real.pi)^3=
      (2*Real.pi)^3*C*L^(3/2:ℝ):=by
    rw[Real.mul_rpow (by positivity:0≤Cb*K^D) hL0]
    dsimp[C];ring
  have hLpow:L^(3/2:ℝ)≤(B*‖g‖)^3:=by
    have H:=Real.rpow_le_rpow hL0 hLE (by norm_num:0≤(3/2:ℝ))
    have he:B^2*‖g‖^2=(B*‖g‖)^2:=by ring
    rw[he,←Real.rpow_natCast_mul (mul_nonneg hB (norm_nonneg _))] at H
    norm_num at H
    exact H
  have hBound:(∫u in U,F u^3)≤(A*‖g‖)^3:=by
    refine (hCube'.trans_eq hEq).trans ((mul_le_mul_of_nonneg_left hLpow (by positivity)).trans_eq ?_)
    have HC:(C^(1/3:ℝ))^3=C:=by rw[←Real.rpow_mul_natCast hC0];norm_num
    dsimp[A]
    change (2*Real.pi)^3*C*(B*‖g‖)^3=(2*Real.pi*C^(1/3:ℝ)*B*‖g‖)^3
    rw[show 2*Real.pi*C^(1/3:ℝ)*B*‖g‖=2*Real.pi*C^(1/3:ℝ)*(B*‖g‖) by ring]
    rw[mul_pow (2*Real.pi*C^(1/3:ℝ)),mul_pow (2*Real.pi),HC]
  have hA0:0≤A:=by dsimp[A];positivity
  let μ:=volume.restrict U
  haveI:IsFiniteMeasure μ:=⟨by dsimp[μ];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hFm:Measurable F:=(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  let B0:=B*∫ξ,‖g ξ‖∂ν
  have hB00:0≤B0:=mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _)
  have hB0:∀u,F u≤B0:=by
    intro u
    exact annularForward_bound ν (P.intervalTest G χ (fun _=> -2) (fun _=>2)) g B hB (P.intervalTest_bound G χ _ _ B hB hχB)
      (fun u=>(P.intervalTest_measurable G χ _ _ hχ hφ measurable_const measurable_const).comp (measurable_const.prodMk measurable_id))
      ((Lp.memLp g).integrable (by norm_num)) u
  obtain ⟨hOne,hTwo⟩:=annular_broad_holder μ F hFm (fun _=>norm_nonneg _) B0 hB0 hB00
  have hMass:μ.real univ=volume.real U:=by simp[μ,Measure.real]
  rw[hMass] at hOne hTwo
  have hCube0:0≤∫u in U,F u^3:=integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)
  have h1:=Real.rpow_le_rpow hCube0 hBound (by norm_num:0≤(1/3:ℝ))
  have h2:=Real.rpow_le_rpow hCube0 hBound (by norm_num:0≤(2/3:ℝ))
  rw[←Real.rpow_natCast_mul (mul_nonneg hA0 (norm_nonneg _))] at h1 h2
  norm_num at h1 h2
  refine ⟨hOne.trans ((mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg measureReal_nonneg _)).trans_eq ?_),
    hTwo.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg measureReal_nonneg _)).trans_eq ?_)⟩ <;> ring
end
end R532.AnnularPhase
