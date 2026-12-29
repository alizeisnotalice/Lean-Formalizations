module
public import R532.ActualAnnularCubicLocalStatement

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual one-width recursive receiver, with exact disjoint output
partition, mass contraction, and finite physical source overlap. -/
theorem cubic_width_receiver (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hc0:0<c)
    :∃M≥0,∀(W Q D B H ε A M₀:ℝ)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0<D)(hH:0≤H)(hε:0<ε)(hA:0≤A)(hM₀:0≤M₀)
    (χ₀:CubicCutoff D B H)(hχ₀:χ₀.χ=localFrequencyCutoff)
    (N:ℕ)(hN:cubicRetainFactor C+2<(N:ℝ))
    (hRec:CubicLocalBound C c W Q D B H ε A M₀),
    ∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(hm:volume.real E≤2*M₀)
      (G:AnnularGraph E)(hW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hc:G.phaseCompatible φ)(χ:CubicCutoff D B H)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)
      (X:ℝ)(hX:∀u∈E,|G.X u-X|≤Q*G.R)
      (j:ℕ)(S:ℝ)(hS:8≤S)(hWidth:S*annularFreqWidth j≤1)(hR:1≤G.R/S^2),
      let P:=annularPhaseOfClass C c φ hc0 hφ
      (∫u in E,P.dyadicMax G χ.χ (annularPhysicalInput f) j u/(2*Real.pi))≤
        A*((2*(N:ℝ)+1)*H)^(1/3:ℝ)*S^(-2*ε)*(volume.real E)^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)+
        M*(G.R/S^2)^(-20:ℝ)*S^(-1/2:ℝ)*D*‖f‖*volume.real E:=by
  obtain ⟨M,hM,hPiece⟩:=cubic_piece_integral C c hC hC₀ hC₁ hc0
  refine ⟨M,hM,?_⟩
  intro W Q D B H ε A M₀ hQ hQL hD hH hε hA hM₀ χ₀ hχ₀ N hN hRec
  intro E hE hVol hm G hW φ hφ hφM hc χ f hf X hX j S hS hWidth hR
  let P:=annularPhaseOfClass C c φ hc0 hφ
  have hS0:0<S:=by linarith
  have hR0:0<G.R:=by linarith[G.hR]
  let L:=G.R/S
  have hL:0<L:=div_pos hR0 hS0
  let Q0:=cubicRetainFactor C
  have hQ0:0≤Q0:=by unfold Q0 cubicRetainFactor;have h:=le_max_left (1:ℝ) (C 1);linarith
  obtain ⟨part⟩:=cubic_width_partition P G χ.χ f χ.smooth.continuous.measurable hφM j L hL X Q hQ hX
  obtain ⟨hProjI,hProj⟩:=cubic_projection_real_mass f hf χ.χ χ.smooth (cubic_cutoff_compact χ) D hD.le χ.normBound χ.band j
  let m:=fun i:ℕ×ℤ=>volume.real (part.piece i)
  let V:=fun i:ℕ×ℤ=>∫y in actualSpatialWindow (cubicGridCenter L i.2) (Q0*L),‖cubicProjection f χ.χ j i.1 y‖^3
  let δ:=M*(G.R/S^2)^(-20:ℝ)*S^(-1/2:ℝ)*D*‖f‖
  have hMass:=part.mass_sum hE hVol hL
  have hVm:∀i,0≤V i:=by intro i;unfold V;positivity
  have hVm' : (∑i∈part.roster,V i)≤((2*(N:ℝ)+1)*H)*cubicInputMass f:=by
    have H1:=cubic_piece_window_sum hL hQ0 N hN (2^j) part.roster part.hRoster
      (fun k y=>‖cubicProjection f χ.χ j k y‖^3) hProjI (fun _ _=>by positivity)
    have H2:=hProj.trans (mul_le_mul_of_nonneg_right χ.projBound (cubicInputMass_nonneg f))
    exact H1.trans ((mul_le_mul_of_nonneg_left H2 (by positivity)).trans_eq (by ring))
  have hEach:∀i∈part.roster,
      (∫u in part.piece i,physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ.χ) (G.planeMap u)
        (annularFreqLeft j i.1) (annularFreqLeft j (i.1+1)))≤
      A*S^(-2*ε)*(m i)^(2/3+ε)*G.R^(1/6:ℝ)*(V i)^(1/3:ℝ)+δ*m i:=by
    intro i hi
    let Eᵢ:=part.piece i
    have hsub:Eᵢ⊆E:=part.piece_sub i
    have hEᵢ:MeasurableSet Eᵢ:=part.piece_measurable hE i
    have hVolᵢ:volume Eᵢ≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hsub)
    let Gᵢ:=G.restrictGraph hsub
    have hCompᵢ:Gᵢ.phaseCompatible φ:=G.restrictGraph_compatible hsub φ hc
    have hk:i.1<2^j:=part.hRoster i hi
    let ν:=annularFreqCenter j i.1
    let Xᵢ:=cubicGridCenter L i.2
    have hXᵢ:∀u∈Eᵢ,|Gᵢ.X u+Gᵢ.T u*deriv φ ν-Xᵢ|≤Gᵢ.R/S:=by
      intro u hu
      have H:=part.center_bound hL i hu
      change |G.X u+G.T u*deriv φ ν-Xᵢ|≤L/2 at H
      change _≤L
      exact H.trans (by linarith)
    let G':=Gᵢ.parabolicScale φ ν S hS (annularFreqCenter_bounds j i.1 hk) hCompᵢ hR
    let F:=cubicRetainedInput C f χ.χ χ.smooth.continuous.measurable D hD.le χ.normBound j i.1 S hS0 Xᵢ G.R
    have hE':MeasurableSet (AnnularGraph.rescaledSet Eᵢ S):=AnnularGraph.rescaledSet_measurable Eᵢ hEᵢ S
    have hScale:=AnnularGraph.rescaledSet_mass Eᵢ hEᵢ S hS0
    have hVol':volume (AnnularGraph.rescaledSet Eᵢ S)≠⊤:=by
      rw[hScale];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVolᵢ
    have hm':volume.real (AnnularGraph.rescaledSet Eᵢ S)=m i/S^2:=by
      unfold Measure.real
      rw[hScale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      change _= (volume Eᵢ).toReal/S^2
      ring
    have hmᵢ:m i≤volume.real E:=measureReal_mono hsub hVol
    have hm'B:volume.real (AnnularGraph.rescaledSet Eᵢ S)≤M₀:=by
      rw[hm']
      apply (div_le_iff₀ (pow_pos hS0 2)).mpr
      nlinarith[mul_le_mul_of_nonneg_left (show 2≤S^2 by nlinarith) hM₀,hmᵢ.trans hm]
    have hφ':ActualCFJLZPhaseClass C c (scaledPhaseReal φ ν S):=
      scaled_phase_class hφ hC hC₀ hC₁ hS (annularFreqCenter_bounds j i.1 hk)
    have hφ'M:Measurable (scaledPhaseReal φ ν S):=(scaledPhaseReal_smooth hφ.smooth ν S).continuous.measurable
    have hComp':G'.phaseCompatible (scaledPhaseReal φ ν S):=
      Gᵢ.parabolicScale_compatible C c φ hφ ν S hS (annularFreqCenter_bounds j i.1 hk) hCompᵢ hR
    have hF:MemLp (F:ℝ→ℂ) 3:=
      cubicRetained_mem3 C f χ.χ χ.smooth.continuous.measurable D hD.le χ.normBound j i.1 S hS0 hWidth Xᵢ G.R (hProjI i.1 hk)
    have hSupp:∀ᵐy∂volume,y∈actualSpatialWindow (Xᵢ/S) (Q*G'.R)∨F y=0:=by
      filter_upwards[retain_support_ae (physicalScaledVector f χ.χ χ.smooth.continuous.measurable D hD.le χ.normBound j i.1 S hS0)
        (Xᵢ/S) (Q0*(G.R/S^2))] with y hy
      rcases hy with hy|hy
      · left
        have hRad:Q0*(G.R/S^2)≤Q*(G.R/S^2):=mul_le_mul_of_nonneg_right hQL (by positivity)
        change y∈actualSpatialWindow (Xᵢ/S) (Q*(G.R/S^2))
        unfold actualSpatialWindow at hy ⊢
        exact ⟨((div_le_div_of_nonneg_right (by linarith) Real.two_pi_pos.le).trans hy.1),
          hy.2.trans (div_le_div_of_nonneg_right (by linarith) Real.two_pi_pos.le)⟩
      · exact Or.inr hy
    have hX':∀u∈AnnularGraph.rescaledSet Eᵢ S,|G'.X u-Xᵢ/S|≤Q*G'.R:=by
      intro u hu
      have H:=hXᵢ (S^2*u) hu
      change |(G.X (S^2*u)+G.T (S^2*u)*deriv φ ν)/S-Xᵢ/S|≤Q*(G.R/S^2)
      rw[←sub_div,abs_div,abs_of_pos hS0]
      have H': |G.X (S^2*u)+G.T (S^2*u)*deriv φ ν-Xᵢ|/S≤(G.R/S)/S:=
        div_le_div_of_nonneg_right H hS0.le
      exact H'.trans (by rw[div_div,←pow_two];exact le_mul_of_one_le_left (by positivity) hQ)
    have IH:=hRec (AnnularGraph.rescaledSet Eᵢ S) hE' hVol' hm'B G' hW
      (scaledPhaseReal φ ν S) hφ' hφ'M hComp' χ₀ F hF (Xᵢ/S) (Xᵢ/S) hX' hSupp
    rw[hχ₀,hm'] at IH
    have hFmass:cubicInputMass F=S⁻¹*V i:=by
      unfold cubicInputMass V
      simpa [F,L,Q0,Real.rpow_natCast] using (cubicRetained_power C f χ.χ χ.smooth.continuous.measurable D hD.le χ.normBound
        j i.1 S hS0 hWidth Xᵢ G.R (3:ℝ) (by norm_num))
    rw[hFmass] at IH
    have hPI:=hPiece Eᵢ hEᵢ hVolᵢ Gᵢ φ hφ hφM f χ.χ χ.smooth.continuous.measurable D hD.le χ.normBound χ.band
      j i.1 hk S hS hWidth hCompᵢ hR Xᵢ hXᵢ
    dsimp only at hPI
    change _≤_
    apply hPI.trans
    change S^2*(∫u in AnnularGraph.rescaledSet Eᵢ S,‖physicalForward _ G' localFrequencyCutoff F u‖)+δ*m i≤_
    have H:=mul_le_mul_of_nonneg_left IH (sq_nonneg S)
    have he:S^2*(A*(m i/S^2)^(2/3+ε)*(G.R/S^2)^(1/6:ℝ)*(S⁻¹*V i)^(1/3:ℝ))=
        A*S^(-2*ε)*(m i)^(2/3+ε)*G.R^(1/6:ℝ)*(V i)^(1/3:ℝ):=by
      rw[show S⁻¹*V i=V i/S by ring]
      calc
        _=A*(S^2*(m i/S^2)^(2/3+ε)*(G.R/S^2)^(1/6:ℝ)*(V i/S)^(1/3:ℝ)):=by ring
        _=_:=by rw[AnnularGraph.cubic_parabolic_power S G.R (m i) (V i) ε hS0 hR0.le measureReal_nonneg (hVm i) hε.le];ring
    change _ ≤ S^2*(A*(m i/S^2)^(2/3+ε)*(G.R/S^2)^(1/6:ℝ)*(S⁻¹*V i)^(1/3:ℝ)) at H
    rw[he] at H
    exact add_le_add_left H _
  change (∫u in E,P.dyadicMax G χ.χ (annularPhysicalInput f) j u/(2*Real.pi))≤_
  rw[part.partition_integral hL hE hVol χ.smooth.continuous.measurable hφM D hD.le χ.normBound χ.band]
  apply (Finset.sum_le_sum hEach).trans
  have hHolder:=cubic_mass_holder part.roster m V (2/3+ε) (volume.real E)
    (((2*(N:ℝ)+1)*H)*cubicInputMass f) (by linarith) (fun _ _=>measureReal_nonneg) (fun i _=>hVm i)
    hMass.le hVm'
  have hSum: (∑i∈part.roster,(A*S^(-2*ε)*(m i)^(2/3+ε)*G.R^(1/6:ℝ)*(V i)^(1/3:ℝ)+δ*m i))=
      (A*S^(-2*ε)*G.R^(1/6:ℝ))*(∑i∈part.roster,(m i)^(2/3+ε)*(V i)^(1/3:ℝ))+δ*volume.real E:=by
    have hMass':∑i∈part.roster,m i=volume.real E:=hMass
    have he: (∑i∈part.roster,δ*m i)=δ*volume.real E:=by
      rw[←Finset.mul_sum,hMass']
    rw[Finset.sum_add_distrib,he,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw[hSum]
  have H:=mul_le_mul_of_nonneg_left hHolder (show 0≤A*S^(-2*ε)*G.R^(1/6:ℝ) by positivity)
  apply add_le_add_left _ _
  refine H.trans_eq ?_
  rw[Real.mul_rpow (by positivity) (cubicInputMass_nonneg f)]
  ring

end
end R532
