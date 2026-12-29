module
public import R532.ActualAnnularCubicErrorSum

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem cubic_recursive_step (C:ℕ→ℝ)(c W Q D B H d b Cb ζ ε K₀:ℝ)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hc:0<c)
    (hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0<D)(hB:0≤B)(hH:0≤H)
    (hd:0≤d)(hdε:d≤ε/4)(hb:0<b)(hCb:0<Cb)(hζ:0<ζ)(hζε:ζ≤ε/10000)
    (hε:0<ε)(hε1:ε<1/20)
    (χ₀:CubicCutoff D B H)(hχ₀:χ₀.χ=localFrequencyCutoff)
    (hAt:∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K):
    ∃M≥1,∃J≥0,∀A≥0,∀M₀≥M,
    CubicLocalBound C c W Q D B H ε A M₀→CubicLocalBound C c W Q D B H ε (J+A/2) (2*M₀):=by
  obtain ⟨J₁,hJ₁,hBroad⟩:=cubic_broad_uniform C c W D B d b Cb ζ ε hc (by linarith) hD hB hd hdε hCb hζ hζε hε hε1
  obtain ⟨Mfar,hMfar,hWidth⟩:=cubic_width_receiver C c hC hC₀ hC₁ hc
  obtain ⟨N,hN⟩:=exists_nat_gt (cubicRetainFactor C+2)
  let Cmass:=4*W*Q
  have hMass0:0<Cmass:=by unfold Cmass;positivity
  obtain ⟨M₁,hM₁,hScale⟩:=AnnularGraph.cubicScale_eventual (b/2) Cmass (by linarith) hMass0
  let H₀:=((2*(N:ℝ)+1)*H)^(1/3:ℝ)
  have hH₀:0≤H₀:=by unfold H₀;positivity
  obtain ⟨M₂,hM₂,hAbs⟩:=cubic_width_absorb (b/2) ζ ε (max 1 H₀) (by linarith) hζ hε hζε (by positivity)
  let M:=max K₀ (max M₁ M₂)
  have hM:1≤M:=hM₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  let Econst:ℝ:=Mfar*D*((4/Cmass)^(-20:ℝ)/(1-(2:ℝ)^(-ζ)))
  have hDen:0<1-(2:ℝ)^(-ζ):=by
    have hh:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num:1<(2:ℝ)) (by linarith:-ζ<0)
    linarith
  have hEc:0≤Econst:=by unfold Econst;exact mul_nonneg (by positivity) (div_nonneg (by positivity) hDen.le)
  let J:ℝ:=(J₁+Econst)*(2*Q)^(1/6:ℝ)+D*(2*Q)^(1/6:ℝ)*M
  have hJ:0≤J:=by unfold J;positivity
  refine ⟨M,hM,J,hJ,?_⟩
  intro A hA M₀ hM₀ hRec E hE hVol hm G hGW φ hφ hφM hcG χ f hf X Y hX hSupp
  let m:=volume.real E
  have hm0:0≤m:=measureReal_nonneg
  have hR0:0<G.R:=by linarith[G.hR]
  let Z:=m^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)
  have hZ:0≤Z:=by unfold Z;positivity[cubicInputMass_nonneg f]
  by_cases hsmall:m≤M
  · have Hbase:=cubic_local_base C c W Q D B H ε M hc hQ hD hε hε1 hM E hE hVol hsmall G hGW φ hφ hφM hcG χ f hf X Y hX hSupp
    exact Hbase.trans (by
      change (D*(2*Q)^(1/6:ℝ)*M)*m^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)≤_
      change _≤(J+A/2)*m^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)
      have H:(D*(2*Q)^(1/6:ℝ)*M)≤J+A/2:=by
        unfold J
        nlinarith[show 0≤(J₁+Econst)*(2*Q)^(1/6:ℝ) by positivity]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity)) (by positivity)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _))
  have hm1:1≤m:=hM.trans (le_of_not_ge hsmall)
  have hmpos:0<m:=by linarith
  have hK:K₀≤m^4:=(le_max_left _ _).trans ((le_of_not_ge hsmall).trans (by nlinarith[pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hm1 3,mul_nonneg hm0 (show 0≤m^3-1 by nlinarith[pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hm1 3])]))
  obtain ⟨S,hS,hBr⟩:=hBroad E hE hVol hm1 G hGW φ hφ hφM H χ f (hAt _ hK)
  let h:=fun j:ℕ=>cubicScale m (annularFreqWidth j)
  let U:=fun j:ℕ=>(h j)⁻¹
  let T:=fun j:ℕ=>G.R/(U j)^2
  have hmass':m≤Cmass*G.R:=by
    have Hm:=G.spatial_mass_bound X Q hQ hX
    have H':volume E≤ENNReal.ofReal (Cmass*G.R):=Hm.trans (ENNReal.ofReal_le_ofReal (by unfold Cmass;gcongr))
    have H'' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
    rw[ENNReal.toReal_ofReal (by positivity)] at H''
    exact H''
  have hRm:m/Cmass≤G.R:=(div_le_iff₀ hMass0).mpr (by simpa [mul_comm] using hmass')
  have hScale':∀j∈S,0<h j∧h j≤1/8∧1≤G.R*(h j)^2∧4*Real.sqrt m/Cmass≤G.R*(h j)^2:=by
    intro j hj
    exact hScale m ((le_max_left M₁ M₂).trans ((le_max_right K₀ _).trans (le_of_not_ge hsmall))) G.R hRm _ (annularFreqWidth_pos j) (hS j hj).2
  have hU:∀j∈S,8≤U j:=by
    intro j hj
    unfold U
    rw[←one_div]
    exact (le_div_iff₀ (hScale' j hj).1).mpr (by linarith[(hScale' j hj).2.1])
  have hTeq:∀j,T j=G.R*(h j)^2:=by intro j;unfold T U;rw[inv_pow,div_inv_eq_mul]
  have hUwidth:∀j∈S,U j*annularFreqWidth j≤1:=by
    intro j hj
    unfold U
    have hh:=hScale' j hj
    rw[inv_mul_eq_div]
    apply (div_le_iff₀ hh.1).mpr
    unfold h cubicScale
    nlinarith[le_max_left (annularFreqWidth j) (m^(-1/4:ℝ)),(annularFreqWidth_pos j).le]
  let P:=annularPhaseOfClass C c φ hc hφ
  have hEach:∀j∈S,(∫u in E,P.dyadicMax G χ.χ (annularPhysicalInput f) j u/(2*Real.pi))≤
    A*H₀*(h j)^(2*ε)*Z+Mfar*D*‖f‖*m*(T j)^(-20:ℝ):=by
    intro j hj
    have H1:=hWidth W Q D B H ε A M₀ hQ hQL hD hH hε hA (hM.trans hM₀ |>.trans' (by norm_num)) χ₀ hχ₀ N hN hRec
      E hE hVol hm G hGW φ hφ hφM hcG χ f hf X hX j (U j) (hU j hj) (hUwidth j hj) (by rw[←show T j=G.R/(U j)^2 from rfl,hTeq];exact (hScale' j hj).2.2.1)
    have hUp:(U j)^(-2*ε)=(h j)^(2*ε):=by unfold U;rw[Real.inv_rpow (hScale' j hj).1.le,←Real.rpow_neg (hScale' j hj).1.le];congr 1;ring
    have hUerr:(U j)^(-1/2:ℝ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith[hU j hj]) (by norm_num)
    change _≤A*H₀*(U j)^(-2*ε)*m^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)+Mfar*(T j)^(-20:ℝ)*(U j)^(-1/2:ℝ)*D*‖f‖*m at H1
    rw[hUp] at H1
    refine H1.trans ?_
    unfold Z
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUerr (show 0≤Mfar*(T j)^(-20:ℝ) by positivity))
      (show 0≤D*‖f‖*m by positivity)
    nlinarith
  have hAbs':H₀*(∑j∈S,(annularFreqWidth j)^(-ζ)*(h j)^(2*ε))≤1/2:=by
    have H:=hAbs m ((le_max_right M₁ M₂).trans ((le_max_right K₀ _).trans (le_of_not_ge hsmall))) S hS
    exact (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) H₀) (Finset.sum_nonneg fun j hj=>mul_nonneg (Real.rpow_nonneg (annularFreqWidth_pos j).le _) (Real.rpow_nonneg (hScale' j hj).1.le _))).trans H
  have hErr:=cubic_error_sum S m ζ ε Cmass hm1 hζ hε hε1 hζε hMass0 T
    (fun j hj=>by rw[hTeq];exact (hScale' j hj).2.2.2) (fun j hj=>(hS j hj).1)
  have hAll:(∑j∈S,(annularFreqWidth j)^(-ζ)*(∫u in E,P.dyadicMax G χ.χ (annularPhysicalInput f) j u/(2*Real.pi)))≤
    (A/2)*Z+Econst*m^(2/3+ε)*‖f‖:=by
    calc
      _≤∑j∈S,(annularFreqWidth j)^(-ζ)*(A*H₀*(h j)^(2*ε)*Z+Mfar*D*‖f‖*m*(T j)^(-20:ℝ)):=by
        exact Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hEach j hj) (Real.rpow_nonneg (annularFreqWidth_pos j).le _))
      _=A*Z*(H₀*(∑j∈S,(annularFreqWidth j)^(-ζ)*(h j)^(2*ε)))+
        (Mfar*D*‖f‖*m)*(∑j∈S,(annularFreqWidth j)^(-ζ)*(T j)^(-20:ℝ)):=by
        simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring
      _≤A*Z*(1/2)+(Mfar*D*‖f‖*m)*((4/Cmass)^(-20:ℝ)/(1-(2:ℝ)^(-ζ))*m^(2/3+ε-1)):=by
        exact add_le_add (mul_le_mul_of_nonneg_left hAbs' (by positivity)) (mul_le_mul_of_nonneg_left hErr (by positivity))
      _= _:=by
        unfold Econst
        have he:m*m^(2/3+ε-1)=m^(2/3+ε):=by
          conv_lhs=>enter [1]; rw[←Real.rpow_one m]
          rw[←Real.rpow_add hmpos]
          congr 1;ring
        calc
          _=A/2*Z+(Mfar*D*((4/Cmass)^(-20:ℝ)/(1-(2:ℝ)^(-ζ))))*‖f‖*(m*m^(2/3+ε-1)):=by ring
          _=_:=by rw[he];ring
  have hBr':(∫u in E,‖physicalForward φ G χ.χ f u‖)≤J₁*m^(2/3+ε/2)*‖f‖+(A/2)*Z+Econst*m^(2/3+ε)*‖f‖:=by
    have HH:=hBr.trans (add_le_add_right hAll _)
    linarith
  have hL2:=cubic_input_L2_bound f hf Y (Q*G.R) (by positivity) hSupp
  have hL2':‖f‖≤(2*Q)^(1/6:ℝ)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    refine hL2.trans_eq ?_
    rw[show 2*(Q*G.R)=(2*Q)*G.R by ring,Real.mul_rpow (by positivity) hR0.le]
  have hMpow:m^(2/3+ε/2)≤m^(2/3+ε):=Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  apply hBr'.trans
  change _≤(J+A/2)*m^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)
  have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow hJ₁) (norm_nonneg f)
  have H2:=mul_le_mul_of_nonneg_left hL2' (show 0≤(J₁+Econst)*m^(2/3+ε) by positivity)
  have H3:(J₁+Econst)*(2*Q)^(1/6:ℝ)≤J:=by unfold J;exact le_add_of_nonneg_right (by positivity)
  have H4:=mul_le_mul_of_nonneg_right H3 hZ
  unfold Z at *
  nlinarith

end
end R532
