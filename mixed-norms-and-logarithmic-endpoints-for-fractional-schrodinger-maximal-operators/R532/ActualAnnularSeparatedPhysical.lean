module
public import R532.ActualAnnularSeparatedUniform

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

theorem separated_mass_gain_physical (C:ℕ→ℝ)(c W D B H d b Cb ζ K₀ cSep:ℝ)
    (hc:0<c)(hW:1≤W)(hD:0<D)(hB:0≤B)(hd:0≤d)(hd1:d<1/24)(hb:0<b)(hCb:0<Cb)
    (hζ:0<ζ)(hζ1:ζ<1/800)(hSep0:0<cSep)
    (hAt:∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K)
    (χ ψ:CubicCutoff D B H)(s t s' t':ℝ)(hs:-2≤s)(ht:t≤2)(hst:s≤t)(hs':-2≤s')(ht':t'≤2)(hst':s'≤t')
    (hχ:∀ξ∉Ioc s t,χ.χ ξ=0)(hψ:∀ξ∉Ioc s' t',ψ.χ ξ=0):
    ∃η∈Ioc (0:ℝ) (1/4),∃J>0,
    ∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(G:AnnularGraph E)(hGW:G.W≤W)
      (φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hSep:∀x∈Icc s t,∀y∈Icc s' t',cSep≤|deriv φ x-deriv φ y|)
      (g f:LineL2),
      (∫u in E,‖physicalForward φ G χ.χ g u‖*‖physicalForward φ G ψ.χ f u‖)≤
        J*(volume.real E)^(1/2-η)*‖g‖*‖f‖:=by
  obtain ⟨η,hη,J,hJ,hGain⟩:=separated_mass_gain_uniform C c W D B H d b Cb ζ K₀ cSep hc hW hD hB hd hd1 hb hCb hζ hζ1 hSep0 hAt χ ψ s t s' t' hs ht hst hs' ht' hst' hχ hψ
  refine ⟨η,hη,J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hSep g f
  let P:=annularPhaseOfClass C c φ hc hφ
  have HH:=hGain E hE hVol G hGW φ hφ hφM hSep (annularPhysicalInput g) (annularPhysicalInput f)
  change _≤J*(volume.real E)^(1/2-η)*‖annularPhysicalInput g‖*‖annularPhysicalInput f‖ at HH
  change (∫u in E,‖physicalForward P.phi G χ.χ g u‖*‖physicalForward P.phi G ψ.χ f u‖)≤_
  have hEq:(fun u=>‖physicalForward P.phi G χ.χ g u‖*‖physicalForward P.phi G ψ.χ f u‖)=
    fun u=>(‖P.fullForward G χ.χ (annularPhysicalInput g) u‖*‖P.fullForward G ψ.χ (annularPhysicalInput f) u‖)/((2*Real.pi)^2):=by
    funext u
    rw[physicalForward_full P G χ.χ g χ.band,physicalForward_full P G ψ.χ f ψ.band,
      norm_div,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    ring
  rw[hEq,integral_div]
  apply (div_le_div_of_nonneg_right HH (sq_nonneg _)).trans
  have hn:1≤(2*Real.pi)^2:=by nlinarith[Real.two_le_pi]
  have H0:=div_le_self (show 0≤J*(volume.real E)^(1/2-η)*‖annularPhysicalInput g‖*‖annularPhysicalInput f‖ by positivity) hn
  exact H0.trans (mul_le_mul (mul_le_mul_of_nonneg_left (annularPhysicalInput_norm g) (by positivity)) (annularPhysicalInput_norm f) (norm_nonneg _) (by positivity))

theorem cubic_product_mass (C:ℕ→ℝ)(c W ε:ℝ)(hc:0<c)(hε:0<ε)(hε1:ε<1/20)
    (D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)(J L:ℝ)(hJ:0≤J)(hL:0≤L)
    (hMass:CubicGlobalMassBound C c W ε χ.χ J)(hMass':CubicGlobalMassBound C c W ε ψ.χ L)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (hComp:G.phaseCompatible φ)(f g:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)(hg:MemLp (g:ℝ→ℂ) 3):
    (∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
      (3*J*L)*(volume.real E)^(1/3+2*ε)*G.R^(1/3:ℝ)*(cubicInputMass f)^(1/3:ℝ)*(cubicInputMass g)^(1/3:ℝ):=by
  let P:=annularPhaseOfClass C c φ hc hφ
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hLP(ξ:CubicCutoff D B H)(f:LineL2):MemLp (physicalForward P.phi G ξ.χ f) (ENNReal.ofReal 2) μ:=by
    apply (memLp_const (D*‖f‖)).mono'
    · exact (physicalForward_measurable P G ξ.χ f ξ.band ξ.smooth.continuous.measurable hφM).aestronglyMeasurable
    · exact ae_of_all _ fun u=>physicalForward_sup P G ξ.χ f ξ.band ξ.smooth.continuous.measurable hφM D hD ξ.normBound u
  have HB:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (μ:=μ) (by norm_num[Real.holderConjugate_iff]) (hLP χ f) (hLP ψ g)
  simp only[Real.rpow_two] at HB
  have H1:=cubic_global_square_of_mass C c W ε hc hε hε1 D B H hD χ J hJ hMass E hE hVol G hW φ hφ hφM hComp f hf
  have H2:=cubic_global_square_of_mass C c W ε hc hε hε1 D B H hD ψ L hL hMass' E hE hVol G hW φ hφ hφM hComp g hg
  have hR:0≤G.R:=by linarith[G.hR]
  have hm:0≤volume.real E:=measureReal_nonneg
  have he₁:(3*J^2*(volume.real E)^(1/3+2*ε)*G.R^(1/3:ℝ)*(cubicInputMass f)^(2/3:ℝ))^(1/2:ℝ)=
      Real.sqrt 3*J*(volume.real E)^((1/3+2*ε)/2)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    rw[Real.mul_rpow (by positivity) (Real.rpow_nonneg (cubicInputMass_nonneg f) _),Real.mul_rpow (by positivity) (Real.rpow_nonneg hR _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hm _),Real.mul_rpow (by norm_num) (sq_nonneg J),
      ←Real.rpow_mul (cubicInputMass_nonneg f),←Real.rpow_mul hR,←Real.rpow_mul hm,
      ←Real.rpow_natCast_mul hJ]
    rw[←Real.sqrt_eq_rpow 3,show (1/3+2*ε)*(1/2)=(1/3+2*ε)/2 by ring]
    norm_num only[Nat.cast_ofNat,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one,show (1/3:ℝ)*(1/2)=1/6 by norm_num,show (2/3:ℝ)*(1/2)=1/3 by norm_num]
  have he₂:(3*L^2*(volume.real E)^(1/3+2*ε)*G.R^(1/3:ℝ)*(cubicInputMass g)^(2/3:ℝ))^(1/2:ℝ)=
      Real.sqrt 3*L*(volume.real E)^((1/3+2*ε)/2)*G.R^(1/6:ℝ)*(cubicInputMass g)^(1/3:ℝ):=by
    rw[Real.mul_rpow (by positivity) (Real.rpow_nonneg (cubicInputMass_nonneg g) _),Real.mul_rpow (by positivity) (Real.rpow_nonneg hR _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hm _),Real.mul_rpow (by norm_num) (sq_nonneg L),
      ←Real.rpow_mul (cubicInputMass_nonneg g),←Real.rpow_mul hR,←Real.rpow_mul hm,
      ←Real.rpow_natCast_mul hL]
    rw[←Real.sqrt_eq_rpow 3,show (1/3+2*ε)*(1/2)=(1/3+2*ε)/2 by ring]
    norm_num only[Nat.cast_ofNat,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one,show (1/3:ℝ)*(1/2)=1/6 by norm_num,show (2/3:ℝ)*(1/2)=1/3 by norm_num]
  have H1':=(Real.rpow_le_rpow (integral_nonneg (fun u=>sq_nonneg ‖physicalForward φ G χ.χ f u‖)) H1 (by norm_num:0≤(1/2:ℝ)))
  have H2':=(Real.rpow_le_rpow (integral_nonneg (fun u=>sq_nonneg ‖physicalForward φ G ψ.χ g u‖)) H2 (by norm_num:0≤(1/2:ℝ)))
  rw[he₁] at H1';rw[he₂] at H2'
  apply HB.trans
  refine (mul_le_mul H1' H2' (Real.rpow_nonneg (integral_nonneg fun _=>sq_nonneg _) _) (by positivity[cubicInputMass_nonneg f])).trans_eq ?_
  have hMa:((volume.real E)^((1/3+2*ε)/2))^2=(volume.real E)^(1/3+2*ε):=by rw[←Real.rpow_mul_natCast hm];congr 1 <;> push_cast <;> ring
  have hRa:(G.R^(1/6:ℝ))^2=G.R^(1/3:ℝ):=by rw[←Real.rpow_mul_natCast hR];norm_num
  calc
    _=(Real.sqrt 3)^2*J*L*((volume.real E)^((1/3+2*ε)/2))^2*(G.R^(1/6:ℝ))^2*(cubicInputMass f)^(1/3:ℝ)*(cubicInputMass g)^(1/3:ℝ):=by ring
    _=_:=by rw[Real.sq_sqrt (by norm_num),hMa,hRa]

end
end R532
