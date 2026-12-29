module
public import R532.ActualCFJLZDimZero
public import R532.ActualCFJLZFreePieceSelection

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem betaTreeMassWeight_congr_point {X ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ){z z':X}(he:∀i∈S,e i z=e i z'):
    ∀r k,betaTreeMass T S leaf e β Λ r k z=betaTreeMass T S leaf e β Λ r k z'∧
      betaTreeWeight T S leaf e β Λ r k z=betaTreeWeight T S leaf e β Λ r k z':=by
  intro r
  induction r with
  |zero=>
    intro k
    have H:betaTreeMass T S leaf e β Λ 0 k z=betaTreeMass T S leaf e β Λ 0 k z':=by
      unfold betaTreeMass
      exact Finset.sum_congr rfl (fun i hi=>he i (Finset.mem_filter.mp hi).1)
    exact ⟨H,by simp only [betaTreeWeight_min,H]⟩
  |succ r ih=>
    intro k
    have H:betaTreeMass T S leaf e β Λ (r+1) k z=betaTreeMass T S leaf e β Λ (r+1) k z':=by
      unfold betaTreeMass
      exact Finset.sum_congr rfl (fun j hj=>(ih (T.child k j)).2)
    exact ⟨H,by simp only [betaTreeWeight_min,H]⟩

theorem firstHeavy_congr_point {X ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ){z z':X}(he:∀i∈S,e i z=e i z'):
    firstHeavyNodes T S leaf e β Λ θ z=firstHeavyNodes T S leaf e β Λ θ z':=by
  unfold firstHeavyNodes
  simp_rw [(betaTreeMassWeight_congr_point T S leaf e β Λ he _ _).1]

theorem cfjlzLowDim_global_bound (b₀ L V ω B b b' u v γ γ₀ p:ℝ)
    (hb₀:0<b₀)(hL:1≤L)(hV:0≤V)(hω:0<ω)(hB:0≤B)
    (hb':0<b')(hb'1:b'≤1)(hb:b≤b'/2)(hu:0<u)(hv:v>γ₀+u/2)
    (hγ₀:0<γ₀)(hγ:γ₀<γ)(hGap:u/2<b'*(γ-γ₀)/2)(h95:γ₀+u/2<95)(hp:0<p)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hCT:∀j,0≤Ctest j)(hCT0:1≤Ctest 0)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hVphase:Cphase 1≤V):
    ∃Cparent:ℕ→ℝ,(∀j,0<Cparent j)∧
    ∀ᶠ K:ℝ in atTop,∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (hEn:(∫ξ,‖h ξ‖^2)≤B^2)(a a':ℝ)(ha:1<a)(ha':a<5/4)(haA:a+3/T.H≤a')
      (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ),
      16≤T.H→T.H≤K→K^b₀/L≤T.H→T.branching≤L→
      ∀(o:Plane)(μ:Measure Plane)[IsFiniteMeasure μ](hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s)
      (A E:Set Plane)(hA:MeasurableSet A)(hSub:A⊆E)(hE:E⊆halfOpenSquare o (K^2))(hMass:0<μ.real A)
      (d step β Λ κ:ℝ)(hΛ:0<Λ)(hκ:0<κ)
      (hCnt:((occupiedGridKeys E o (K^2/T.H) T.Hnat).card:ℝ)≤T.H^(d+step))
      (lam:ℝ)(hLam:K^(-5:ℝ)≤lam)
      (hBroadA:A⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Cparent)
      (hTime:∀z∈A,|z.2|≤K^2)
      (hAmp:∀z∈A,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam)
      (R:Plane→Finset FrequencyNode)
      (hR:∀z∈A,∀I∈R z,T.validNode I)
      (hDis:∀z∈A,(↑(R z):Set FrequencyNode).PairwiseDisjoint T.nodeInterval)
      (hCard:∀z∈A,((R z).card:ℝ)≤K^(u/4))
      (hSmall:∀z∈A,(∑I∈R z,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖)≤2*K^(-p)*lam)
      (hScore:∀z∈A,
        (∑I∈(firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf
          (cfjlzRetainedMass o T h (K^2/T.H) V ω φ) β Λ (T.H^(-κ)) z).filter
            (fun I=>∀J∈R z,¬T.ancestor I J),T.intervalScore φ h I z)≤K^(-v)*lam)
      (Dexp Cb:ℝ)(hCb:0≤Cb)(hBroad:ActualBroadBound a' Dexp γ₀ b' Cb Cphase Ctest c),
      (K^(-u/2)*lam)^2*(μ.real A*T.H^(-(d+step)))^(2/3:ℝ)≤
        Cb*(K/Real.sqrt T.H)^Dexp*20*(T.depth+1:ℝ)*Λ:=by
  obtain ⟨N,hN,hNω,Cparent,hCP,hPoint⟩:=cfjlzLowDim_actual_broad b₀ L V ω B b b' u v γ γ₀ hb₀ (by linarith) hV hω hB hb' hb'1 hb hu hv hγ₀ hγ hGap h95
    Cphase Ctest c hC hCT hCT0 hC₀ hC₁ hVphase
  refine ⟨Cparent,hCP,?_⟩
  filter_upwards [hPoint,actual_large_free_piece L u p hL hu hp,eventually_ge_atTop (4:ℝ)] with K hPoint hLarge hK
    T h hh hLp hEn a a' ha ha' haA hSupp φ hφM hφ hH hHK hHlb hTL o μ _ hMu A E hA hSub hE hMass d step β Λ κ hΛ hκ hCnt lam hLam hBroadA hTime hAmp R hR hDis hCard hSmall hScore Dexp Cb hCb hBroad
  let W:=K^2/T.H
  let e:=cfjlzRetainedMass o T h W V ω φ
  let D:=fun z=>firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ (T.H^(-κ)) z
  have hW:0<W:=by unfold W;positivity [T.H_pos,show 0<K by linarith]
  obtain ⟨z₀,hz₀,hSq⟩:=exists_occupied_square_mass T K (by linarith) o μ A E hA hSub hE hMass d step hCnt
  let A':=A∩gridSquareAt o W z₀
  have hA':MeasurableSet A':=hA.inter (gridSquare_measurable _ _ _)
  have hLam0:0<lam:=(Real.rpow_pos_of_pos (by linarith) _).trans_le hLam
  have hValid:∀z,∀I∈D z,T.validNode I:=fun z I hi=>(T.nodes_mem_iff I).mp (Finset.mem_filter.mp hi).1
  have hCov:∀z∈A',∃P∈T.nodes,
      K^(-u/2)*lam≤‖actualPhaseEvolution φ (cfjlzSmallFrequency o T h W V ω φ (D z₀) P z₀) (fun _=>1) z‖∧
      z∈actualBroadSet φ (cfjlzSmallFrequency o T h W V ω φ (D z₀) P z₀)
        (gridSquareAt o W z₀) (K/Real.sqrt T.H) b' γ₀ Ctest:=by
    intro z hz
    have hGrid:gridKey o W z=gridKey o W z₀:=(gridKey_eq_iff o hW z _).mpr hz.2
    have hEq:D z=D z₀:=firstHeavy_congr_point T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ _ (fun i _=>cfjlzRetainedMass_const o T h W V ω φ i hGrid)
    obtain ⟨P,hP,hPvalid,hAmpP,hScoreP⟩:=hLarge T hTL hHK (by linarith) (R z) (D z) (hR z hz.1) (hDis z hz.1)
      (hCard z hz.1) φ h hφM hh hLp a ha ha' hSupp z lam v hLam0 (hAmp z hz.1).1 (hSmall z hz.1) (hScore z hz.1)
    rw [hEq] at hScoreP
    exact ⟨P,(T.nodes_mem_iff P).2 hPvalid,hPoint T h hh hLp hEn a hSupp φ hφM hφ hH hHK hHlb o z z₀ o
      (hTime z hz.1) hGrid (D z₀) (hValid z₀) P hPvalid lam hLam (hBroadA hz.1) (hAmp z hz.1).2 hAmpP hScoreP⟩
  have hk:2≤K/Real.sqrt T.H:=by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr T.H_pos)).mpr
    have H:=Real.sqrt_le_sqrt hK
    norm_num at H
    calc
      _≤2*Real.sqrt K:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHK) (by norm_num)
      _≤Real.sqrt K*Real.sqrt K:=mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)
      _=K:=Real.mul_self_sqrt (by linarith)
  have hBound:=cfjlzLowDim_square_bound o z₀ T K V ω a a' β Λ Cb Dexp b' γ₀ lam u (by linarith) hk haA φ hφM h hSupp
    Cphase Ctest hCT c hφ hCb hBroad (D z₀) μ hMu A' hA' hLam0.le hCov
  have hEnRoot:=cfjlzOutsideHeavy_mass_le_root o T h hW V ω φ β Λ κ hΛ hκ (by linarith) z₀
  have hRoot:betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z₀≤Λ:=by
    rw [betaTreeWeight_min,betaTreeCap,BetaFrequencyTree.scale,Nat.sub_self,pow_zero,Real.one_rpow,mul_one]
    exact min_le_right _ _
  have hPow:=Real.rpow_le_rpow (mul_nonneg measureReal_nonneg (Real.rpow_nonneg T.H_pos.le _)) hSq (by norm_num:(0:ℝ)≤2/3)
  calc
    _≤(K^(-u/2)*lam)^2*(μ.real A')^(2/3:ℝ):=mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
    _≤_:=hBound.trans (mul_le_mul_of_nonneg_left (hEnRoot.trans hRoot) (by positivity [Real.rpow_nonneg (show 0≤K/Real.sqrt T.H by linarith) Dexp]))

end R532.CFJLZSelection
