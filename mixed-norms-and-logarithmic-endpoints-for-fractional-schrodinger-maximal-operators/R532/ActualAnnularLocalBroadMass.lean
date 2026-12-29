module
public import R532.ActualAnnularMassGain

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

/-- Original localbroad at m≥1, with the precise mass loss ε/2
obtained by choosing D≤ε/4, ζ≤ε/10000. This retains every admissible
dyadic width and uses the same scalar coefficient across all graphs. -/
theorem local_broad_mass_at (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ dA:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B Dχ:ℝ)(hB:0≤B)(hDχ:0<Dχ)(hχB:∀ξ,‖χ ξ‖≤Dχ)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (hχCentral:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    (g:AnnularL2 baseν)(hg:‖g‖≤1)
    (Cphase:ℕ→ℝ)(D b Cb c ζ ε:ℝ)(hD:0≤D)(hDε:D≤ε/4)(hCb:0<Cb)(hζ:0<ζ)(hζε:ζ≤ε/10000)
    (hε:0<ε)(hε1:ε<1/20)(hPhase:ActualCFJLZPhaseClass Cphase c P.phi)
    (hm:1≤volume.real E)(hAt:AnnularGraph.SharpBroadAt Cphase D b Cb c ζ ((volume.real E)^4)):
    let m:=volume.real E
    let K:=m^4
    let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
    let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
    ∃N:ℕ,(∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-(b/2))→
        (j,k)∈broadAdmissibleMenu K (b/2) N)∧
    (∫u in E,‖P.fullForward G χ g u‖)≤
      (9*A0*Real.sqrt (4+C0)+18*(1+C0))*m^(2/3+ε/2)+∫u in E,P.broadNarrowSum G χ g K (b/2) ζ N u:=by
  let m:=volume.real E
  let K:=m^4
  let A:=2*Real.pi*(2*G.W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*Dχ
  let A0:=2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*Dχ
  let C0:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)
  have hm0:0<m:=by linarith
  have hK:1≤K:=one_le_pow₀ hm
  have hW:0<G.W:=by linarith[G.hW]
  have hC00:0≤C0:=by dsimp[C0];positivity
  have hA0:0≤A0:=by dsimp[A0];positivity
  have hA0':0≤A:=by dsimp[A];positivity
  obtain ⟨N,hN,hLarge⟩:=P.weighted_local_broad_at G hE hVol Cphase hφ D b Cb c ζ K hK hCb hζ hPhase hAt χ dA B Dχ
    hB hDχ hχ hA hdA hDA hχB hSup hχCentral hm0 g hg
  refine ⟨N,hN,?_⟩
  have H:=hLarge (fun _=>1) 1 (by norm_num) measurable_const (fun _=>by norm_num)
  simp only[mul_one,one_pow,integral_const,smul_eq_mul,one_mul,Measure.restrict_apply_univ] at H
  have heMass:(volume.restrict E).real univ=m:=by simp[m,Measure.real]
  rw[heMass] at H
  have hAb:A≤A0*K^(D/2):=annular_broad_A_bound K D Cb G.W Dχ hK hD hCb hW.le hDχ.le
  have hH:(4+C0/K*m^2)≤4+C0:=(annular_mass_parameter m C0 hm hC00).1
  have hSq:Real.sqrt (A^2*m^(1/3:ℝ)*(4+C0/K*m^2))≤ A0*K^(D/2)*m^(1/6:ℝ)*Real.sqrt (4+C0):=by
    rw[Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hA0',
      Real.sqrt_eq_rpow (m^(1/3:ℝ)),←Real.rpow_mul hm0.le,show (1/3:ℝ)*(1/2)=1/6 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hAb (Real.rpow_nonneg hm0.le _)) (Real.sqrt_le_sqrt hH)
      (Real.sqrt_nonneg _) (by positivity)
  have hMpow:K^(D/2)=m^(2*D):=by
    dsimp[K];rw[←Real.rpow_natCast_mul hm0.le];congr 1;push_cast;ring
  have hMain:9*Real.sqrt (A^2*m^(1/3:ℝ)*(4+C0/K*m^2))*Real.sqrt m≤
      (9*A0*Real.sqrt (4+C0))*m^(2/3+ε/2):=by
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num:0≤(9:ℝ))) (Real.sqrt_nonneg m)
    refine h1.trans ?_
    rw[hMpow,Real.sqrt_eq_rpow m]
    have he:9*(A0*m^(2*D)*m^(1/6:ℝ)*Real.sqrt (4+C0))*m^(1/2:ℝ)=
        (9*A0*Real.sqrt (4+C0))*m^(2*D+1/6+1/2):=by rw[Real.rpow_add hm0,Real.rpow_add hm0];ring
    rw[he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (by positivity)
  have hErr:9*(1+K^(100*ζ))*(1+C0/K*m^2)≤18*(1+C0)*m^(2/3+ε/2):=by
    have hR:=annular_mass_residual m ζ hm hζ.le
    have hC:1+C0/K*m^2≤1+C0:=(annular_mass_parameter m C0 hm hC00).2
    have H':=mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num:0≤(9:ℝ))) hC
      (by positivity:0≤1+C0/K*m^2) (by positivity:0≤9*(2*m^(400*ζ)))
    exact H'.trans (by
      rw[show 9*(2*m^(400*ζ))*(1+C0)=18*(1+C0)*m^(400*ζ) by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (by positivity))
  exact H.trans (by
    have H1:=hMain
    have H2:=hErr
    change 9*Real.sqrt (A^2*m^(1/3:ℝ)*(4+C0/K*m^2))*Real.sqrt m+
        (∫u in E,P.broadNarrowSum G χ g K (b/2) ζ N u)+9*(1+K^(100*ζ))*(1+C0/K*m^2)≤_
    nlinarith only [H1,H2])
end
end R532.AnnularPhase
