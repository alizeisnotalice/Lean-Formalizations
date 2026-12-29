module
public import R532.ActualCFJLZBadSelectionProducer

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Literal Proposition 2.6 with explicit admissible fixed parameters,
actual Fourier frequency density normalized to unit L² energy, and
the exactly formulated Lemma 2.3 callback. All of (2.15),(2.16) now
follow from the actual physical inputs. The callback and B(D) are
explicit, not asserted as proved by this module. -/
theorem actual_CFJLZ_prop26_of_incidence
    (a D γ₁ b₁ e Cb:ℝ)(ha:1<a)(ha':a<5/4)(hD:0 ≤ D)(hγ₁:0<γ₁)(hγ₁':4*γ₁<1/2)
    (hb₁:0<b₁)(he:0<e)(he1:e ≤ 1)(hCb:0 ≤ Cb)
    (hGap₁:20<100*(1/2-4*γ₁))(hGap₂:100*(4*γ₁)<e)
    (Cphase Ctest:ℕ → ℝ)(c:ℝ)(hCphase:∀j,0 ≤ Cphase j)(hCtest:∀j,0 ≤ Ctest j)
    (hC₀:9*Cphase 2/2 ≤ Cphase 0)(hC₁:3*Cphase 2 ≤ Cphase 1)
    (hBroad:ActualBroadBound a D γ₁ b₁ Cb Cphase Ctest c)
    (L₀ β d τ θ η η' δ₀ C₀ C₁ Cg v b₀ c₀ L cInc V F:ℝ)(m:ℕ)
    (hL₀:1 ≤ L₀)(hβ:0 ≤ β)(hβ2:β ≤ 1/2)(hβd:β ≤ min d (2-d))(hd:d=3*β)
    (hη:0<η)(hη':0<η')(hηle:η' ≤ η)(hηa:η' ≤ (b₀*τ/4)*η)
    (hδ:0<δ₀)(hδ1:δ₀ ≤ 1)(hc:0<c)(hSep₀:10*δ₀ ≤ 88*c/12)
    (hθ:0<θ)(hθgap:θ<(b₀*τ/4)*η'^3)(hC₀':0<C₀)(hC₁':0<C₁)(hCg:0<Cg)
    (hE:2*η'<2*e)(hcInc:0<cInc)(hF:1 ≤ F)(hFδ:1 ≤ F*δ₀)(hm:1+V ≤ m)(hCV:Cphase 1 ≤ V)
    (hInc₁:CFJLZIncidenceUniform 1 η' V δ₀ cInc)(hInc₂:CFJLZIncidenceUniform d η' V δ₀ cInc)
    (hτ:0<τ)(hb₀:0<b₀)(hL:0<L)(hev:5*e+2*v ≤ 6*e)(hv:v<14)(hGap:6*e+2*c₀<29*b₀*τ/120)
    (γ b u₀ p:ℝ)(hγ:η<γ)(hb:b<θ/η)(hu:η<u₀/4)(hp:0<p)(hps:p<θ*γ/η):
    ∃Cparent:ℕ → ℝ,(∀j,0<Cparent j) ∧ ∀ᶠK:ℝ in atTop,∀(hK:0<K)(T:BetaFrequencyTree)
      (hBranch:T.branching ≤ L₀)(hHK:T.H ≤ K)(hHlb:K^b₀/L ≤ T.H)
      (μ:Measure Plane)[IsFiniteMeasure μ](E₀ E:Set Plane)(hE₀:MeasurableSet E₀)(hE:MeasurableSet E)
      (hEE:E⊆E₀)(o:Plane)(hQ:E₀⊆halfOpenSquare o (K^2))(hM:0<μ.real E₀)
      (R₀ lam:ℝ)(hR₀:0 ≤ R₀)(hLam:K^(-5:ℝ) ≤ lam)
      (hBound:∀z ∈ E₀,|z.1| ≤ R₀ ∧ |z.2| ≤ R₀)(hTime:∀z ∈ E₀,|z.2| ≤ K^2)
      (hLinear:∀c l,1 ≤ l → μ.real (closedSquare c l) ≤ l)
      (hDim:∀c l,K ≤ l → l ≤ K^2 → μ.real (E₀∩closedSquare c l) ≤ Cg*μ.real E₀*T.H^(τ/100)*(l/K^2)^d)
      (DNodes:Plane → Finset FrequencyNode)(hDNodes:∀z,DNodes z⊆T.nodes)(hDM:∀I ∈ T.nodes,MeasurableSet {z|I ∈ DNodes z})
      (hCount:∀z ∈ E,∀r ≤ T.depth,((DNodes z).filter (fun I=>I.1=r)).card ≤ C₁*T.H^(-τ/2)*(T.scale r)^β)
      (hAnc:∀z ∈ E,∀r ≤ T.depth,∀J,T.validNode J → r ≤ J.1 → 
        (((DNodes z).filter (fun I=>I.1=r ∧ T.ancestor I J)).card:ℝ) ≤ C₀*T.H^(τ/100)*(T.scale r/T.scale J.1)^β)
      (φ:ℝ → ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
      (h:ℝ → ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2) ≤ 1)
      (hSupp:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0)
      (hBroadE:E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Cparent)
      (hAmp:∀z ∈ E,‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*lam)
      (hLarge:K^(D-2*c₀)<lam^2*(μ.real E₀)^(2/3:ℝ)),
      ∃bad⊆E,MeasurableSet bad ∧  μ.real bad<μ.real E₀/(Real.log (2*K))^2 ∧ 
        ∃records:Plane → Finset FrequencyNode,
          (∀I,MeasurableSet {z|I ∈ records z}) ∧ 
          ∀z ∈ E\bad,(∀I ∈ records z,T.validNode I) ∧ 
            (↑(records z):Set FrequencyNode).PairwiseDisjoint T.nodeInterval ∧ 
            ((records z).card:ℝ) ≤ K^(u₀/4) ∧ 
            (∑J ∈ records z,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z‖) ≤ 2*K^(-p)*lam ∧ 
            (∑I ∈ (DNodes z).filter (fun I=>∀J ∈ records z,¬T.ancestor I J),T.intervalScore φ h I z) ≤ K^(-v)*lam:=by
  obtain ⟨Cd,hCd,hSelect⟩:=exists_prop26_bad_selection a β τ b₀ L C₀ C₁ θ η v γ₁ e
    (by linarith) ha' hβ hβ2 hτ hb₀ hL hC₀' hC₁' hv hγ₁ hγ₁' hGap₁ hGap₂
  have hConsts:=prop26Constants_pos
  have hNo:=CFJLZ_bad_selection_impossible a D γ₁ b₁ e Cd Cb ha hD hγ₁ (by linarith) hb₁ he he1 hCd.le hCb
    Cphase Ctest c hCphase hCtest hC₀ hC₁ hBroad L₀ β d τ θ η η' δ₀ (b₀*τ/4) C₀ C₁ Cg
    prop26RadiusConst prop26LossConst prop26AmplitudeConst 6 2 v b₀ c₀ L cInc V F m
    hL₀ hβ (by linarith) hβd hd hη hη' hηle hηa hδ hδ1 hc hSep₀ hθ.le hθgap hC₀' hC₁' hCg
    hConsts.2.2.2.2.2.1 hConsts.2.2.2.2.2.2.2 hConsts.2.2.2.2.2.2.1.le (by norm_num) (by norm_num)
    hE hcInc hF hFδ hm hCV hInc₁ hInc₂ hτ hb₀ hL hev hGap
  obtain ⟨Cparent,hParent,hRec⟩:=actual_records_broad_small θ η γ b u₀ p prop26AmpBinsConst
    hθ hη hγ hb hu hp hps hConsts.2.1.le
  refine ⟨Cparent,hParent,?_⟩
  filter_upwards [hSelect,hNo,hRec,eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℝ)] with K hSelect hNo hRec hKlog hK2 hK T hBranch hHK hHlb μ _ E₀ E hE₀ hE hEE o hQ hM R₀ lam hR₀ hLam hBound hTime hLinear hDim DNodes hDNodes hDM hCount hAnc φ hφM hφ h hh hLp hEn hSupp hBroadE hAmp hLarge
  obtain ⟨J,Nsize,hJ,hNsize,hJtop,hNtop,hJlog,hNlog⟩:=prop26_bin_roster K hKlog
  let bad:=prop26BadSet T (θ:=θ) (η:=η) hK J E DNodes φ h v lam
  have hBadM:MeasurableSet bad:=prop26BadSet_measurable T hK J E hE DNodes hDNodes hDM φ h hφM hh hLp v lam
  have hBad:μ.real bad<μ.real E₀/(Real.log (2*K))^2:=by
    by_contra! H
    have hPack:=hSelect hK T hHK hHlb μ E₀ E hE hEE hM DNodes hDNodes hDM hCount hAnc φ h hφM hh hLp hEn hSupp lam hLam J Nsize hJ hNsize hJtop hNtop hJlog hNlog H
    exact hNo T hBranch μ E₀ hE₀ o hQ hM R₀ T.H lam hR₀ T.H_pos hHlb
      ((Real.rpow_pos_of_pos hK _).trans_le hLam).le hBound hTime hLinear hDim φ hφM hφ h hh hLp hEn hLarge hPack
  let recordFn:=fun z=>actualMaximalRecords T (θ:=θ) (η:=η) hK J (DNodes z) (fun I=>T.intervalScore φ h I z) (K^(-20:ℝ))
  let allRec:=fun z=>actualGroupRecords T (θ:=θ) (η:=η) hK J (DNodes z) (fun I=>T.intervalScore φ h I z) (K^(-20:ℝ))
  have hValid:∀z,∀I ∈ DNodes z,T.validNode I:=fun z I hi=>(T.nodes_mem_iff I).mp (hDNodes z hi)
  have hAll:∀z,allRec z⊆T.nodes:=fun z I hi=>(T.nodes_mem_iff I).mpr (actualGroupRecords_valid T hK J (DNodes z) (hValid z) _ _ I hi)
  have hMRec:∀I,MeasurableSet {z|I ∈ recordFn z}:=fun I=>
    finiteChoice_property_measurable T.nodes allRec hAll
      (fun Q _=>actualGroupRecords_mem_measurable T hK J DNodes hDNodes hDM (T.intervalScore φ h)
        (T.intervalScore_measurable φ h hφM hh hLp) _ Q) (fun R=>I ∈ maximalFrequencyRecords T R)
  refine ⟨bad,inter_subset_left,hBadM,hBad,recordFn,hMRec,?_⟩
  intro z hz
  have hV:∀I ∈ recordFn z,T.validNode I:=fun I hi=>actualGroupRecords_valid T hK J (DNodes z) (hValid z) _ _ I (Finset.mem_filter.mp hi).1
  have hDis:=actualMaximalRecords_disjoint T (θ:=θ) (η:=η) hK J (DNodes z) (hValid z) (fun I=>T.intervalScore φ h I z) (K^(-20:ℝ))
  obtain ⟨R,hR,hCard,hSum⟩:=hRec hK2 T hHK J hJlog (DNodes z) (hValid z)
    (fun I=>T.intervalScore φ h I z) (K^(-20:ℝ)) φ h (halfOpenSquare o (K^2)) z (hBroadE hz.1)
  have hR':R=recordFn z:=hR
  rw [hR'] at hCard hSum
  refine ⟨hV,hDis,hCard,?_,?_⟩
  · exact hSum.trans (by
      have H:=mul_le_mul_of_nonneg_left (hAmp z hz.1) (Real.rpow_nonneg hK.le (-p))
      convert H using 1 <;> ring)
  · by_contra! H
    exact hz.2 ⟨hz.1,H⟩

end R532.CFJLZSelection
