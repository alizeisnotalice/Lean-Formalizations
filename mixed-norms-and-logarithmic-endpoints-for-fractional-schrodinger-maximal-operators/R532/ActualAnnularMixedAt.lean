module
public import R532.ActualAnnularMixedMin

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem physical_mixed_min_at {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (C:ℕ→ℝ)(c W ε:ℝ)(hc:0<c)(hε:0<ε)(hε1:ε<1/20)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(hComp:G.phaseCompatible φ)
    (D B H:ℝ)(hD:0<D)(χ ψ:CubicCutoff D B H)
    (p η η₀ J₂ J₃ L₃ Jsup Lsup:ℝ)(hp:2≤p)(hp3:p<3)(hη:0<η)(hη₀:0<η₀)
    (hJ₂:0<J₂)(hJ₃:0≤J₃)(hL₃:0≤L₃)(hJsup:0<Jsup)(hLsup:0<Lsup)
    (hExp:(1/2-η₀)*(6/p-2)+(1/3+2*ε)*(3-6/p)≤1/p-2*η)
    (h₂:∀f g:LineL2,(∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
      J₂*(volume.real E)^(1/2-η₀)*‖f‖*‖g‖)
    (hMass:CubicGlobalMassBound C c W ε χ.χ J₃)(hMass':CubicGlobalMassBound C c W ε ψ.χ L₃)
    (hSup:∀f:LineL2,MemLp (f:ℝ→ℂ) 3→∀u∈E,‖physicalForward φ G χ.χ f u‖≤Jsup*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))
    (hSup':∀f:LineL2,MemLp (f:ℝ→ℂ) 3→∀u∈E,‖physicalForward φ G ψ.χ f u‖≤Lsup*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))
    (f g:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))(hg:MemLp (g:ℝ→ℂ) (ENNReal.ofReal p)):
    let K:=D^(6/p-2)*(Jsup^(3-6/p)+Lsup^(3-6/p))
    let J:=J₂^(6/p-2)*(3*J₃*L₃)^(3-6/p)+K^2
    (∫u in E,min ‖physicalForward φ G χ.χ f u‖ ‖physicalForward φ G ψ.χ g u‖)≤
      (K+Real.sqrt J)*G.R^(1/2-1/p)*min (volume.real E) ((volume.real E)^((1+1/p)/2-η))*(physicalPNorm p f+physicalPNorm p g):=by
  let m:=volume.real E
  let R:=G.R
  let K:=D^(6/p-2)*(Jsup^(3-6/p)+Lsup^(3-6/p))
  let J0:=J₂^(6/p-2)*(3*J₃*L₃)^(3-6/p)
  let J:=J0+K^2
  have hm:0≤m:=measureReal_nonneg
  have hR:0<R:=by linarith[G.hR]
  have hp0:0<p:=by linarith
  have hK:0≤K:=by unfold K;positivity
  have hJ0:0≤J0:=by unfold J0;positivity
  have hJ:0≤J:=by unfold J;positivity
  have hSf:∀u∈E,‖physicalForward φ G χ.χ f u‖≤K*R^(1/2-1/p)*physicalPNorm p f:=by
    intro u hu
    have H:=physical_point_sup_interpolate C c hc G φ hφ hφM D B H hD χ u Jsup hJsup (fun f hf=>hSup f hf u hu) p hp hp3.le f hf
    apply H.trans
    have HK:D^(6/p-2)*Jsup^(3-6/p)≤K:=by unfold K;rw[mul_add];exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HK (by positivity)) (physicalPNorm_nonneg _ _)
  have hSg:∀u∈E,‖physicalForward φ G ψ.χ g u‖≤K*R^(1/2-1/p)*physicalPNorm p g:=by
    intro u hu
    have H:=physical_point_sup_interpolate C c hc G φ hφ hφM D B H hD ψ u Lsup hLsup (fun f hf=>hSup' f hf u hu) p hp hp3.le g hg
    apply H.trans
    have HK:D^(6/p-2)*Lsup^(3-6/p)≤K:=by unfold K;rw[mul_add];exact le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HK (by positivity)) (physicalPNorm_nonneg _ _)
  have hProd:(∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
      J*m^(1/p-2*η)*R^(1-2/p)*physicalPNorm p f*physicalPNorm p g:=by
    by_cases hm1:1≤m
    · have H3:=fun f g hf hg=>cubic_product_mass C c W ε hc hε hε1 D B H hD.le χ ψ J₃ L₃ hJ₃ hL₃ hMass hMass' E hE hVol G hGW φ hφ hφM hComp f g hf hg
      have HH:=physicalBilinear_absolute_interpolation hVol C c hc G φ hφ hφM D B H hD.le χ ψ
        (J₂*m^(1/2-η₀)) (3*J₃*L₃*m^(1/3+2*ε)*R^(1/3:ℝ)) (by positivity) (by positivity) h₂ H3 p hp hp3.le f g hf hg
      change _≤(J₂*m^(1/2-η₀))^(6/p-2)*(3*J₃*L₃*m^(1/3+2*ε)*R^(1/3:ℝ))^(3-6/p)*physicalPNorm p f*physicalPNorm p g at HH
      have he:(J₂*m^(1/2-η₀))^(6/p-2)*(3*J₃*L₃*m^(1/3+2*ε)*R^(1/3:ℝ))^(3-6/p)=
        J0*m^((1/2-η₀)*(6/p-2)+(1/3+2*ε)*(3-6/p))*R^(1-2/p):=by
        unfold J0
        rw[Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hm,←Real.rpow_mul hm,←Real.rpow_mul hR.le]
        have hPow:m^((1/2-η₀)*(6/p-2))*m^((1/3+2*ε)*(3-6/p))=m^((1/2-η₀)*(6/p-2)+(1/3+2*ε)*(3-6/p)):=by
          rw[←Real.rpow_add (by linarith:0<m)]
        rw[show (1/3:ℝ)*(3-6/p)=1-2/p by ring]
        calc
          _=(J₂^(6/p-2)*(3*J₃*L₃)^(3-6/p))*(m^((1/2-η₀)*(6/p-2))*m^((1/3+2*ε)*(3-6/p)))*R^(1-2/p):=by ring
          _=_:=by rw[hPow]
      rw[he] at HH
      refine HH.trans ?_
      have H0:J0≤J:=by unfold J;exact le_add_of_nonneg_right (sq_nonneg K)
      have HM:=Real.rpow_le_rpow_of_exponent_le hm1 hExp
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul H0 HM (by positivity) hJ)
        (by positivity)) (physicalPNorm_nonneg _ _)) (physicalPNorm_nonneg _ _)
    · let P:=annularPhaseOfClass C c φ hc hφ
      haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
      have hI:=physicalBilinear_integrable hVol P G D B H hD.le χ ψ hφM (fun _=>1) measurable_const (fun _=>by simp) f g
      have hNorm:IntegrableOn (fun u=>‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖) E:=by
        change Integrable (fun u=>‖physicalForward P.phi G χ.χ f u‖*‖physicalForward P.phi G ψ.χ g u‖) (volume.restrict E)
        simpa only[mul_one,norm_mul] using hI.norm
      have hK2:=setIntegral_mono_on hNorm (integrable_const (K^2*R^(1-2/p)*physicalPNorm p f*physicalPNorm p g)) hE
        (fun u hu=>by
          have HH:=mul_le_mul (hSf u hu) (hSg u hu) (norm_nonneg _) (by positivity[physicalPNorm_nonneg p f])
          refine HH.trans_eq ?_
          have he:R^(1/2-1/p)*R^(1/2-1/p)=R^(1-2/p):=by rw[←Real.rpow_add hR];congr 1;ring
          calc
            _=K^2*(R^(1/2-1/p)*R^(1/2-1/p))*physicalPNorm p f*physicalPNorm p g:=by ring
            _=_:=by rw[he])
      rw[setIntegral_const,smul_eq_mul] at hK2
      change _≤m*(K^2*R^(1-2/p)*physicalPNorm p f*physicalPNorm p g) at hK2
      have hM:m≤m^(1/p-2*η):=by
        by_cases hz:m=0
        · rw[hz];positivity
        have hpos:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
        have hu:1/p≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
        simpa only[Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge hpos (le_of_not_ge hm1) (show 1/p-2*η≤1 by linarith))
      have hJ1:K^2≤J:=by unfold J;exact le_add_of_nonneg_left hJ0
      have HH:=mul_le_mul_of_nonneg_right (mul_le_mul hJ1 hM hm hJ) (show 0≤R^(1-2/p)*physicalPNorm p f*physicalPNorm p g by positivity[physicalPNorm_nonneg p f,physicalPNorm_nonneg p g])
      exact hK2.trans (by nlinarith)
  exact physical_mixed_min_of_product hE hVol C c hc G φ hφ hφM D B H hD.le χ ψ p η J K hp hp3 hη hJ hK f g hProd hSf hSg

end
end R532
