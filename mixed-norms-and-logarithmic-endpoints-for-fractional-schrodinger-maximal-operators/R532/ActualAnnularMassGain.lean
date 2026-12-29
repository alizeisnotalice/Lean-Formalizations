module
public import R532.ActualAnnularMassGainScalar
public import R532.ActualAnnularWeightedBroadAt

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

/-- Literal normalized separated mass gain estimate for the original
large-mass regime, with its exact three positive exponents. -/
theorem separated_mass_gain_at
    (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ ψ dA dA':ℝ→ℂ)(hχ:Measurable χ)(hψ:Measurable ψ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (hA':ContinuousOn (cutoffSquare ψ) (Icc (-2:ℝ) 2))(hdA':ContinuousOn dA' (Icc (-2:ℝ) 2))
    (hDA':∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare ψ) (dA' x) x)
    (s t s' t':ℝ)(hs:-2≤s)(ht:t≤2)(hst:s≤t)(hs':-2≤s')(ht':t'≤2)(hst':s'≤t')
    (hχSupp:∀ξ∉Ioc s t,χ ξ=0)(hψSupp:∀ξ∉Ioc s' t',ψ ξ=0)
    (hχCentral:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    (cSep:ℝ)(hcSep:0<cSep)(hSep:∀x∈Icc s t,∀y∈Icc s' t',cSep≤|P.dphi x-P.dphi y|)
    (B Dχ Cbi:ℝ)(hB:0≤B)(hDχ:0<Dχ)(hCbi:0≤Cbi)(hχB:∀ξ,‖χ ξ‖≤Dχ)(hψB:∀ξ,‖ψ ξ‖≤Dχ)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (hSup':∀x∈Icc (-2:ℝ) 2,‖cutoffSquare ψ x‖≤B∧‖dA' x‖≤B)
    (hC0:5*B≤Cbi)(hC1:(20+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B)≤Cbi)
    (hC2:4/annularSeparationConstant P.M cSep*(5*B)≤Cbi)
    (g f:AnnularL2 baseν)(hg:‖g‖≤1)(hf:‖f‖≤1)
    (Cphase:ℕ→ℝ)(D b Cb c ζ:ℝ)(hD:0≤D)(hb:0<b)(hCb:0<Cb)(hζ:0<ζ)(hζ1:ζ<1/4)
    (hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hm:1≤volume.real E)(hAt:AnnularGraph.SharpBroadAt Cphase D b Cb c ζ ((volume.real E)^4)):
    let m:=volume.real E
    let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
    let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
    let L:=6*(4*Dχ^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B))*Real.sqrt G.W
    let Cn:=Real.sqrt (8*Cbi^2*(Real.sqrt G.W)^3)/(1-(2:ℝ)^(-(1/4-ζ)))
    (∫u in E,‖P.fullForward G χ g u‖*‖P.fullForward G ψ f u‖)≤
      (9*A0*Real.sqrt (4+C0)*Real.sqrt L)*m^(5/12+2*D)+
      Cn*m^(1/2-2*b*(1/4-ζ))+
      (36*Dχ*(1+C0))*m^(400*ζ):=by
  let m:=volume.real E
  let K:=m^4
  let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*Dχ
  let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
  let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
  let L:=6*(4*Dχ^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B))*Real.sqrt G.W
  let Cn:=Real.sqrt (8*Cbi^2*(Real.sqrt G.W)^3)/(1-(2:ℝ)^(-(1/4-ζ)))
  have hm0:0<m:=by linarith
  have hK:1≤K:=one_le_pow₀ hm
  have hW:0<G.W:=by linarith[G.hW]
  have hC00:0≤C0:=by dsimp[C0];positivity
  have hL0:0≤L:=by dsimp[L];positivity
  have hCn0:0≤Cn:=by
    dsimp[Cn];apply div_nonneg (Real.sqrt_nonneg _)
    have H: (2:ℝ)^(-(1/4-ζ))<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  obtain ⟨N,hN,hLarge⟩:=P.weighted_local_broad_at G hE hVol Cphase hφ D b Cb c ζ K hK hCb hζ hPhase hAt χ dA B Dχ
    hB hDχ hχ hA hdA hDA hχB hSup hχCentral hm0 g hg
  let W:=fun u=>‖P.fullForward G ψ f u‖
  have hWm:Measurable W:=(P.intervalLpForward_measurable G ψ hψ hφ _ _ measurable_const measurable_const f).norm
  have hWB(u:ℝ):0≤W u∧W u≤2*Dχ:=⟨norm_nonneg _,(P.fullForward_sup G ψ hψ hφ Dχ hDχ.le hψB f u).trans
    (by nlinarith[mul_le_mul_of_nonneg_left hf (show 0≤2*Dχ by positivity)])⟩
  have H:=hLarge W (2*Dχ) (by positivity) hWm hWB
  have hL2:=P.fullForward_local2 G hE hVol ψ dA' hψ hφ hA' hdA' hDA' B Dχ hB hDχ.le hψB hSup' f
  have hL2':∫u in E,W u^2≤L*Real.sqrt m:=hL2.trans (by
    have H':‖f‖^2≤1:=by nlinarith [norm_nonneg f]
    exact (mul_le_mul_of_nonneg_left H' (mul_nonneg hL0 (Real.sqrt_nonneg _))).trans_eq (mul_one _))
  have hA1:9*Real.sqrt (A^2*m^(1/3:ℝ)*(4+C0/K*m^2))*Real.sqrt (∫u in E,W u^2)≤
    (9*A0*Real.sqrt (4+C0)*Real.sqrt L)*m^(5/12+2*D):=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2') (by positivity)).trans
      (annular_weighted_broad_main_bound m D Cb G.W Dχ C0 L hm hD hCb hW.le hDχ.le hC00 hL0)
  let Cn0:=8*Cbi^2*(Real.sqrt G.W)^3
  have hCn00:0≤Cn0:=by dsimp[Cn0];positivity
  have hBi:=P.dyadicForward_bilinear_bound G hE hVol χ ψ dA dA' hχ hψ hφ hA hdA hDA hA' hdA' hDA'
    s t s' t' hs ht hst hs' ht' hst' hχSupp hψSupp cSep hcSep hSep B Dχ Cbi hB hDχ.le hCbi hχB hψB hSup hSup' hC0 hC1 hC2 g f
  have Hn:=P.narrow_mass_gain G hE hVol χ ψ hχ hψ hφ Dχ hDχ.le hχB hψB g f K (b/2) ζ Cn0 hK (by linarith) hζ1 hCn00 N
    (fun j hj k hk=>by simpa only [Cn0,mul_assoc] using hBi j k hk hj)
  have hA2:(∫u in E,P.broadNarrowSum G χ g K (b/2) ζ N u*W u)≤Cn*m^(1/2-2*b*(1/4-ζ)):=by
    have Hgf:‖g‖*‖f‖≤1:=by nlinarith[mul_le_mul hg hf (norm_nonneg _) (by norm_num:0≤(1:ℝ))]
    have Hden:0<1-(2:ℝ)^(-(1/4-ζ)):=by
      have Hq:(2:ℝ)^(-(1/4-ζ))<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    refine Hn.trans ?_
    calc
      _=Real.sqrt m*Real.sqrt Cn0*(‖g‖*‖f‖)*(K^(-(b/2)*(1/4-ζ))/(1-2^(-(1/4-ζ):ℝ))):=by ring
      _≤Real.sqrt m*Real.sqrt Cn0*1*(K^(-(b/2)*(1/4-ζ))/(1-2^(-(1/4-ζ):ℝ))):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hgf (by positivity)) (div_nonneg (Real.rpow_nonneg (by linarith:0≤K) _) Hden.le)
      _=_:=by
        have hPow:K^(-(b/2)*(1/4-ζ))=m^(-2*b*(1/4-ζ)):=by
          dsimp[K];rw[←Real.rpow_natCast_mul hm0.le];congr 1;push_cast;ring
        rw[hPow,Real.sqrt_eq_rpow,show (1/2-2*b*(1/4-ζ):ℝ)=1/2+(-2*b*(1/4-ζ)) by ring,Real.rpow_add hm0]
        dsimp[Cn,Cn0];ring
  have hA3:9*(1+K^(100*ζ))*(2*Dχ)*(1+C0/K*m^2)≤(36*Dχ*(1+C0))*m^(400*ζ):=by
    have hE:1+C0/K*m^2≤1+C0:=(annular_mass_parameter m C0 hm hC00).2
    have hR:1+K^(100*ζ)≤2*m^(400*ζ):=annular_mass_residual m ζ hm hζ.le
    have H':=mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num:0≤(9:ℝ))) (by positivity:0≤2*Dχ)) hE
      (by positivity:0≤1+C0/K*m^2) (by positivity:0≤9*(2*m^(400*ζ))*(2*Dχ))
    exact H'.trans_eq (by ring)
  exact H.trans (add_le_add (add_le_add hA1 hA2) hA3)
end
end R532.AnnularPhase
