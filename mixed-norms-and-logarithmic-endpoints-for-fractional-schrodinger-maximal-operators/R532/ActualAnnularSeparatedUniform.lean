module
public import R532.ActualAnnularCubicSquare

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem separated_mass_gain_uniform (C:ℕ→ℝ)(c W D B H d b Cb ζ K₀ cSep:ℝ)
    (hc:0<c)(hW:1≤W)(hD:0<D)(hB:0≤B)(hd:0≤d)(hd1:d<1/24)(hb:0<b)(hCb:0<Cb)
    (hζ:0<ζ)(hζ1:ζ<1/800)(hSep0:0<cSep)
    (hAt:∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K)
    (χ ψ:CubicCutoff D B H)(s t s' t':ℝ)(hs:-2≤s)(ht:t≤2)(hst:s≤t)(hs':-2≤s')(ht':t'≤2)(hst':s'≤t')
    (hχ:∀ξ∉Ioc s t,χ.χ ξ=0)(hψ:∀ξ∉Ioc s' t',ψ.χ ξ=0):
    ∃η∈Ioc (0:ℝ) (1/4),∃J>0,
    ∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(G:AnnularGraph E)(hGW:G.W≤W)
      (φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hSep:∀x∈Icc s t,∀y∈Icc s' t',cSep≤|deriv φ x-deriv φ y|)
      (g f:AnnularL2 baseν),
      let P:=annularPhaseOfClass C c φ hc hφ
      (∫u in E,‖P.fullForward G χ.χ g u‖*‖P.fullForward G ψ.χ f u‖)≤
        J*(volume.real E)^(1/2-η)*‖g‖*‖f‖:=by
  obtain ⟨η₀,hη₀,hη₀1,hScalar⟩:=annular_mass_gain_scalar d (b/2) ζ hd hd1 (by linarith) hζ.le hζ1
  let η:=min η₀ (1/4:ℝ)
  have hη:0<η:=lt_min hη₀ (by norm_num)
  have hη1:η≤1/4:=min_le_right _ _
  have hη₀':η≤η₀:=min_le_left _ _
  let M:=max 1 (C 1)
  let c₀:=annularSeparationConstant M cSep
  have hc₀:0<c₀:=by unfold c₀ annularSeparationConstant M;positivity
  let Cbi:=5*B+(20+10*Real.sqrt ((2*M+1)/c))*(5*B)+4/c₀*(5*B)
  have hCb₁:0≤(20+10*Real.sqrt ((2*M+1)/c))*(5*B):=by positivity
  have hCb₂:0≤4/c₀*(5*B):=by positivity
  have hCB:0≤Cbi:=by unfold Cbi;positivity
  let C0:=((16+10*Real.sqrt ((2*M+1)/c))*5*B)
  have hC0:0≤C0:=by unfold C0;positivity
  let A0:=2*Real.pi*(2*W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D
  let L0:=6*(4*D^2+(16+10*Real.sqrt ((2*M+1)/c))*(5*B))*Real.sqrt W
  let Cn:=Real.sqrt (8*Cbi^2*(Real.sqrt W)^3)/(1-(2:ℝ)^(-(1/4-ζ)))
  have hDen:0<1-(2:ℝ)^(-(1/4-ζ)):=by
    have HH:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num:1<(2:ℝ)) (by linarith:-(1/4-ζ)<0)
    linarith
  let A₁:=9*A0*Real.sqrt (4+C0)*Real.sqrt L0
  let A₂:=Cn
  let A₃:=36*D*(1+C0)
  have hA₁:0≤A₁:=by unfold A₁ A0 L0;positivity
  have hA₂:0≤A₂:=by unfold A₂ Cn;exact div_nonneg (Real.sqrt_nonneg _) hDen.le
  have hA₃:0≤A₃:=by unfold A₃;positivity
  let M₀:=max 1 K₀
  have hM₀:1≤M₀:=le_max_left _ _
  let J:=1+A₁+A₂+A₃+4*D^2*M₀
  have hJ:0<J:=by unfold J; positivity
  refine ⟨η,⟨hη,hη1⟩,J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hSep g f
  let P:=annularPhaseOfClass C c φ hc hφ
  let m:=volume.real E
  have hm:0≤m:=measureReal_nonneg
  have hG0:0≤G.W:=by linarith[G.hW]
  have hMeasχ:Measurable χ.χ:=χ.smooth.continuous.measurable
  have hMeasψ:Measurable ψ.χ:=ψ.smooth.continuous.measurable
  have hSq:=cubic_cutoffSquare_smooth χ.χ χ.smooth
  have hSq':=cubic_cutoffSquare_smooth ψ.χ ψ.smooth
  have normalized:∀g f:AnnularL2 baseν,‖g‖≤1→‖f‖≤1→
      (∫u in E,‖P.fullForward G χ.χ g u‖*‖P.fullForward G ψ.χ f u‖)≤J*m^(1/2-η):=by
    intro a b' ha hbb
    by_cases hsmall:m≤M₀
    · have hM:=cubic_global_mass_power m M₀ (1/2-η) hm hM₀ hsmall (by linarith) (by linarith)
      have hBound:∀u,‖P.fullForward G χ.χ a u‖*‖P.fullForward G ψ.χ b' u‖≤4*D^2:=by
        intro u
        have H1:‖P.fullForward G χ.χ a u‖≤2*D:=(P.fullForward_sup G χ.χ hMeasχ hφM D hD.le χ.normBound a u).trans
          (by nlinarith[mul_le_mul_of_nonneg_left ha (show 0≤2*D by positivity)])
        have H2:‖P.fullForward G ψ.χ b' u‖≤2*D:=(P.fullForward_sup G ψ.χ hMeasψ hφM D hD.le ψ.normBound b' u).trans
          (by nlinarith[mul_le_mul_of_nonneg_left hbb (show 0≤2*D by positivity)])
        exact (mul_le_mul H1 H2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hMeas:Measurable (fun u=>‖P.fullForward G χ.χ a u‖*‖P.fullForward G ψ.χ b' u‖):=
        (P.intervalLpForward_measurable G χ.χ hMeasχ hφM _ _ measurable_const measurable_const a).norm.mul
        (P.intervalLpForward_measurable G ψ.χ hMeasψ hφM _ _ measurable_const measurable_const b').norm
      haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
      have hI:IntegrableOn (fun u=>‖P.fullForward G χ.χ a u‖*‖P.fullForward G ψ.χ b' u‖) E:=
        (integrable_const (4*D^2)).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun u=>by
          rw[Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact hBound u)
      have He:=integral_mono hI (integrable_const (4*D^2)) hBound
      rw[integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,←Measure.real] at He
      change _≤m*(4*D^2) at He
      have hC:4*D^2*M₀≤J:=by unfold J;nlinarith
      exact He.trans ((mul_le_mul_of_nonneg_right hM (show 0≤4*D^2 by positivity)).trans
        (by have HH:=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hm (1/2-η));nlinarith))
    have hm1:1≤m:=hM₀.trans (le_of_not_ge hsmall)
    have hK:K₀≤m^4:=(le_max_right _ _).trans ((le_of_not_ge hsmall).trans (by nlinarith[pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hm1 3,mul_nonneg hm (show 0≤m^3-1 by nlinarith[pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hm1 3])]))
    have H1:=P.separated_mass_gain_at G hE hVol χ.χ ψ.χ (deriv (cutoffSquare χ.χ)) (deriv (cutoffSquare ψ.χ))
      hMeasχ hMeasψ hφM hSq.continuous.continuousOn (hSq.continuous_deriv (by simp)).continuousOn
      (fun x _=>(hSq.differentiable (by simp) x).hasDerivAt)
      hSq'.continuous.continuousOn (hSq'.continuous_deriv (by simp)).continuousOn
      (fun x _=>(hSq'.differentiable (by simp) x).hasDerivAt)
      s t s' t' hs ht hst hs' ht' hst' hχ hψ χ.band cSep hSep0 hSep
      B D Cbi hB hD hCB χ.normBound ψ.normBound χ.derivBound ψ.derivBound
      (by unfold Cbi;linarith) (by change (20+10*Real.sqrt ((2*M+1)/c))*(5*B)≤Cbi;unfold Cbi;linarith) (by change 4/c₀*(5*B)≤Cbi;unfold Cbi;linarith)
      a b' ha hbb C d b Cb c ζ hd hb hCb hζ (by linarith) hφ hm1 (hAt _ hK)
    let A0':=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D
    let L':=6*(4*D^2+(16+10*Real.sqrt ((2*M+1)/c))*(5*B))*Real.sqrt G.W
    let Cn':=Real.sqrt (8*Cbi^2*(Real.sqrt G.W)^3)/(1-(2:ℝ)^(-(1/4-ζ)))
    have hA0':A0'≤A0:=by unfold A0' A0;gcongr
    have hL':L'≤L0:=by unfold L' L0;gcongr
    have hCn':Cn'≤Cn:=by unfold Cn' Cn;apply div_le_div_of_nonneg_right _ hDen.le;gcongr
    let A₁':=9*A0'*Real.sqrt (4+C0)*Real.sqrt L'
    have HA:A₁'≤A₁:=by unfold A₁' A₁;gcongr
    change _≤A₁'*m^(5/12+2*d)+Cn'*m^(1/2-2*b*(1/4-ζ))+A₃*m^(400*ζ) at H1
    have H2: A₁'*m^(5/12+2*d)+Cn'*m^(1/2-2*b*(1/4-ζ))+A₃*m^(400*ζ)≤
      A₁*m^(5/12+2*d)+A₂*m^(1/2-2*b*(1/4-ζ))+A₃*m^(400*ζ):=
        add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right HA (Real.rpow_nonneg hm (5/12+2*d))) (mul_le_mul_of_nonneg_right hCn' (Real.rpow_nonneg hm (1/2-2*b*(1/4-ζ))))) _
    have H3:=hScalar m hm1 A₁ A₂ A₃ hA₁ hA₂ hA₃
    rw[show (1/2-4*(b/2)*(1/4-ζ):ℝ)=1/2-2*b*(1/4-ζ) by ring] at H3
    exact H1.trans (H2.trans (H3.trans (mul_le_mul (by unfold J; nlinarith) (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by positivity) hJ.le)))
  change (∫u in E,‖P.fullForward G χ.χ g u‖*‖P.fullForward G ψ.χ f u‖)≤J*m^(1/2-η)*‖g‖*‖f‖
  by_cases hg:g=0
  · subst g
    have hz:∀u,‖P.fullForward G χ.χ (0:AnnularL2 baseν) u‖=0:=fun u=>by simpa using fullForward_norm_smul P G χ.χ (0:AnnularL2 baseν) 0 u
    simp[hz]
  by_cases hf:f=0
  · subst f
    have hz:∀u,‖P.fullForward G ψ.χ (0:AnnularL2 baseν) u‖=0:=fun u=>by simpa using fullForward_norm_smul P G ψ.χ (0:AnnularL2 baseν) 0 u
    simp[hz]
  let u:ℂ:=‖g‖
  let v:ℂ:=‖f‖
  have hu:u≠0:=by change (‖g‖:ℂ)≠0;exact_mod_cast (norm_pos_iff.mpr hg).ne'
  have hv:v≠0:=by change (‖f‖:ℂ)≠0;exact_mod_cast (norm_pos_iff.mpr hf).ne'
  have huN:‖u‖=‖g‖:=by simp[u,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hvN:‖v‖=‖f‖:=by simp[v,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  let g₀:AnnularL2 baseν:=u⁻¹•g
  let f₀:AnnularL2 baseν:=v⁻¹•f
  have heu:u•g₀=g:=by dsimp[g₀];rw[smul_smul,mul_inv_cancel₀ hu,one_smul]
  have hev:v•f₀=f:=by dsimp[f₀];rw[smul_smul,mul_inv_cancel₀ hv,one_smul]
  have hgn:‖g₀‖≤1:=by unfold g₀;rw[norm_smul,norm_inv,huN,inv_mul_cancel₀ (norm_pos_iff.mpr hg).ne']
  have hfn:‖f₀‖≤1:=by unfold f₀;rw[norm_smul,norm_inv,hvN,inv_mul_cancel₀ (norm_pos_iff.mpr hf).ne']
  have HH:=normalized g₀ f₀ hgn hfn
  have hEq:(fun x=>‖P.fullForward G χ.χ g x‖*‖P.fullForward G ψ.χ f x‖)=
      fun x=>(‖u‖*‖v‖)*(‖P.fullForward G χ.χ g₀ x‖*‖P.fullForward G ψ.χ f₀ x‖):=by
    funext x
    have H1:‖P.fullForward G χ.χ g x‖=‖u‖*‖P.fullForward G χ.χ g₀ x‖:=
      (congrArg (fun a:AnnularL2 baseν=>‖P.fullForward G χ.χ a x‖) heu.symm).trans (fullForward_norm_smul P G χ.χ g₀ u x)
    have H2:‖P.fullForward G ψ.χ f x‖=‖v‖*‖P.fullForward G ψ.χ f₀ x‖:=
      (congrArg (fun a:AnnularL2 baseν=>‖P.fullForward G ψ.χ a x‖) hev.symm).trans (fullForward_norm_smul P G ψ.χ f₀ v x)
    rw[H1,H2]
    ring
  rw[hEq,integral_const_mul,huN,hvN]
  exact (mul_le_mul_of_nonneg_left HH (mul_nonneg (norm_nonneg g) (norm_nonneg f))).trans_eq (by ring)

end
end R532
