module
public import R532.ActualCFJLZFrequencyNormalization

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

theorem actual_CFJLZ_prop26_physical_of_incidence
    (a D γ₁ b₁ e Cb:ℝ)(ha:1<a)(ha':a<5/4)(hD:0  ≤  D)(hγ₁:0<γ₁)(hγ₁':4*γ₁<1/2)
    (hb₁:0<b₁)(he:0<e)(he1:e  ≤  1)(hCb:0 ≤ Cb)(Bnorm:ℝ)(hBnorm:1 ≤ Bnorm)
    (hGap₁:20<100*(1/2-4*γ₁))(hGap₂:100*(4*γ₁)<e)
    (Cphase Ctest:ℕ  →  ℝ)(c:ℝ)(hCphase:∀j,0  ≤  Cphase j)(hCtest:∀j,0  ≤  Ctest j)
    (hC₀:9*Cphase 2/2  ≤  Cphase 0)(hC₁:3*Cphase 2  ≤  Cphase 1)
    (hBroad:ActualBroadBound a D γ₁ b₁ Cb Cphase Ctest c)
    (L₀ β d τ θ η η' δ₀ C₀ C₁ Cg v b₀ c₀ L cInc V F:ℝ)(m:ℕ)
    (hL₀:1  ≤  L₀)(hβ:0  ≤  β)(hβ2:β  ≤  1/2)(hβd:β  ≤  min d (2-d))(hd:d=3*β)
    (hη:0<η)(hη':0<η')(hηle:η'  ≤  η)(hηa:η'  ≤  (b₀*τ/4)*η)
    (hδ:0<δ₀)(hδ1:δ₀  ≤  1)(hc:0<c)(hSep₀:10*δ₀  ≤  88*c/12)
    (hθ:0<θ)(hθgap:θ<(b₀*τ/4)*η'^3)(hC₀':0<C₀)(hC₁':0<C₁)(hCg:0<Cg)
    (hE:2*η'<2*e)(hcInc:0<cInc)(hF:1  ≤  F)(hFδ:1  ≤  F*δ₀)(hm:1+V  ≤  m)(hCV:Cphase 1  ≤  V)
    (hInc₁:CFJLZIncidenceUniform 1 η' V δ₀ cInc)(hInc₂:CFJLZIncidenceUniform d η' V δ₀ cInc)
    (hτ:0<τ)(hb₀:0<b₀)(hL:0<L)(hev:5*e+2*v  ≤  6*e)(hv:v<13)(hc₀:0<c₀)(hGap:6*e+4*c₀<29*b₀*τ/120)
    (γ b u₀ p:ℝ)(hγ:η<γ)(hb:b<θ/η)(hu:η<u₀/4)(hp:0<p)(hps:p<θ*γ/η):
    ∃Cparent:ℕ  →  ℝ,(∀j,0<Cparent j)  ∧  ∀ᶠK:ℝ in atTop,∀(hK:0<K)(T:BetaFrequencyTree)
      (hBranch:T.branching  ≤  L₀)(hHK:T.H  ≤  K)(hHlb:K^b₀/L  ≤  T.H)
      (μ:Measure Plane)[IsFiniteMeasure μ](E₀ E:Set Plane)(hE₀:MeasurableSet E₀)(hE:MeasurableSet E)
      (hEE:E⊆E₀)(o:Plane)(hQ:E₀⊆halfOpenSquare o (K^2))(hM:0<μ.real E₀)
      (R₀ lam:ℝ)(hR₀:0  ≤  R₀)(hLam:K^(-5:ℝ)  ≤  lam)
      (hBound:∀z  ∈  E₀,|z.1|  ≤  R₀  ∧  |z.2|  ≤  R₀)(hTime:∀z  ∈  E₀,|z.2|  ≤  K^2)
      (hLinear:∀c l,1  ≤  l  →  μ.real (closedSquare c l)  ≤  l)
      (hDim:∀c l,K  ≤  l  →  l  ≤  K^2  →  μ.real (E₀∩closedSquare c l)  ≤  Cg*μ.real E₀*T.H^(τ/100)*(l/K^2)^d)
      (DNodes:Plane  →  Finset FrequencyNode)(hDNodes:∀z,DNodes z⊆T.nodes)(hDM:∀I  ∈  T.nodes,MeasurableSet {z|I  ∈  DNodes z})
      (hCount:∀z  ∈  E,∀r  ≤  T.depth,((DNodes z).filter (fun I=>I.1=r)).card  ≤  C₁*T.H^(-τ/2)*(T.scale r)^β)
      (hAnc:∀z  ∈  E,∀r  ≤  T.depth,∀J,T.validNode J  →  r  ≤  J.1  →  
        (((DNodes z).filter (fun I=>I.1=r  ∧  T.ancestor I J)).card:ℝ)  ≤  C₀*T.H^(τ/100)*(T.scale r/T.scale J.1)^β)
      (φ:ℝ  →  ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
      (h:ℝ  →  ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)  ≤  Bnorm^2)
      (hSupp:∀ᵐ ξ∂volume,ξ  ∈  Icc (-a) a∨h ξ=0)
      (hBroadE:E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Cparent)
      (hAmp:∀z  ∈  E,‖actualPhaseEvolution φ h (fun _=>1) z‖  ≤  2*lam)
      (hLarge:K^(D-2*c₀)<lam^2*(μ.real E₀)^(2/3:ℝ)),
      ∃bad⊆E,MeasurableSet bad  ∧   μ.real bad<μ.real E₀/(Real.log (2*K))^2  ∧  
        ∃records:Plane  →  Finset FrequencyNode,
          (∀I,MeasurableSet {z|I  ∈  records z})  ∧  
          ∀z  ∈  E\bad,(∀I  ∈  records z,T.validNode I)  ∧  
            (↑(records z):Set FrequencyNode).PairwiseDisjoint T.nodeInterval  ∧  
            ((records z).card:ℝ)  ≤  K^(u₀/4)  ∧  
            (∑J  ∈  records z,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z‖)  ≤  2*K^(-p)*lam  ∧  
            (∑I  ∈  (DNodes z).filter (fun I=>∀J  ∈  records z,¬T.ancestor I J),T.intervalScore φ h I z)  ≤  K^(-v)*lam:=by
  have hB:0<Bnorm:=by linarith
  have hBase:=actual_CFJLZ_prop26_six_of_incidence a D γ₁ b₁ e Cb ha ha' hD hγ₁ hγ₁' hb₁ he he1 hCb hGap₁ hGap₂
    Cphase Ctest c hCphase hCtest hC₀ hC₁ hBroad L₀ β d τ θ η η' δ₀ C₀ C₁ Cg v b₀ (2*c₀) L cInc V F m
    hL₀ hβ hβ2 hβd hd hη hη' hηle hηa hδ hδ1 hc hSep₀ hθ hθgap hC₀' hC₁' hCg hE hcInc hF hFδ hm hCV hInc₁ hInc₂
    hτ hb₀ hL hev hv (by linarith) γ b u₀ p hγ hb hu hp hps
  obtain ⟨Cparent,hParent,hBase⟩:=hBase
  have hBig:∀ᶠK:ℝ in atTop,Bnorm^2 ≤ K^(2*c₀):=(tendsto_rpow_atTop (by positivity:0<2*c₀)).eventually (eventually_ge_atTop _)
  refine ⟨Cparent,hParent,?_⟩
  filter_upwards [hBase,hBig,eventually_ge_atTop Bnorm] with K hBase hBig hKB hK T hBranch hHK hHlb μ _ E₀ E hE₀ hE hEE o hQ hM R₀ lam hR₀ hLam hBound hTime hLinear hDim DNodes hDNodes hDM hCount hAnc φ hφM hφ h hh hLp hEn hSupp hBroadE hAmp hLarge
  let g:=normalizeFrequency Bnorm h
  let l:=lam/Bnorm
  have hLam0:0<lam:=(Real.rpow_pos_of_pos hK _).trans_le hLam
  have hNorm:=normalizeFrequency_energy hB h hEn
  have hSupp':∀ᵐξ∂volume,ξ ∈ Icc (-a) a∨g ξ=0:=by
    filter_upwards [hSupp] with ξ H
    exact H.imp_right (fun hi=>by simp [g,normalizeFrequency,hi])
  have hL:K^(-6:ℝ) ≤ l:=by
    unfold l
    calc
      _=K^(-5:ℝ)/K:=by rw [show (-6:ℝ)=-5-1 by norm_num,Real.rpow_sub hK,Real.rpow_one]
      _ ≤ K^(-5:ℝ)/Bnorm:=div_le_div_of_nonneg_left (Real.rpow_nonneg hK.le _) hB hKB
      _ ≤ _:=div_le_div_of_nonneg_right hLam hB.le
  have hLarge':K^(D-2*(2*c₀))<l^2*(μ.real E₀)^(2/3:ℝ):=by
    have H:=mul_le_mul_of_nonneg_left hBig (Real.rpow_nonneg hK.le (D-4*c₀))
    rw [←Real.rpow_add hK,show D-4*c₀+2*c₀=D-2*c₀ by ring] at H
    have HH:=H.trans_lt hLarge
    rw [show D-2*(2*c₀)=D-4*c₀ by ring]
    exact ((lt_div_iff₀ (sq_pos_of_pos hB)).mpr HH).trans_eq (by unfold l;field_simp <;> ring)
  have hBroadE':E⊆actualBroadSet φ g (halfOpenSquare o (K^2)) K b γ Cparent:=
    hBroadE.trans (normalizeFrequency_broad hB h φ _ K b γ Cparent)
  have hAmp':∀z ∈ E,‖actualPhaseEvolution φ g (fun _=>1) z‖ ≤ 2*l:=by
    intro z hz
    unfold g l
    rw [normalizeFrequency_evolution,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (mul_le_mul_of_nonneg_left (hAmp z hz) (inv_nonneg.mpr hB.le)).trans_eq (by ring)
  obtain ⟨bad,hBadSub,hBadM,hBadMass,records,hRecM,hRec⟩:=hBase hK T hBranch hHK hHlb μ E₀ E hE₀ hE hEE o hQ hM R₀ l hR₀ hL hBound hTime
    hLinear hDim DNodes hDNodes hDM hCount hAnc φ hφM hφ g (normalizeFrequency_measurable Bnorm h hh)
    (normalizeFrequency_memLp Bnorm h hLp) hNorm hSupp' hBroadE' hAmp' hLarge'
  refine ⟨bad,hBadSub,hBadM,hBadMass,records,hRecM,?_⟩
  intro z hz
  have H:=hRec z hz
  refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
  · have H':=(H.2.2.2.1)
    change (∑J ∈ records z,‖actualPhaseEvolution φ (normalizeFrequency Bnorm h) (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z‖) ≤ 2*K^(-p)*l at H'
    simp_rw [normalizeFrequency_evolution,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le),←Finset.mul_sum] at H'
    have HH:=mul_le_mul_of_nonneg_left H' hB.le
    rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] at HH
    exact HH.trans_eq (by unfold l;field_simp <;> ring)
  · have H':=H.2.2.2.2
    have hScore (I:FrequencyNode):T.intervalScore φ g I z=Bnorm⁻¹*T.intervalScore φ h I z:=
      normalizeFrequency_sup hB h φ hφM hh hLp hEn (T.plus_lt I).le z
    simp_rw [hScore,←Finset.mul_sum] at H'
    have HH:=mul_le_mul_of_nonneg_left H' hB.le
    rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] at HH
    exact HH.trans_eq (by unfold l;field_simp <;> ring)

end R532.CFJLZSelection
