module
public import R532.ActualCFJLZBroadProperty

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff
set_option maxHeartbeats 12000000

/-- Original induction (2.6), with fixed dimension-independent exponent
gain chosen before D, and the actual endpoint incidence interface as the
sole separately proved geometric estimate. -/
theorem actual_broad_induction_step {D₀:ℝ}(hD₀:0<D₀)(hD₀':D₀<1/10)(P:BroadFixedParameters D₀)
    (D:ℝ)(hD:D₀≤D)(Cphase:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hCphase:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hInc:CFJLZAllIncidence (Cphase 1))(hPrev:CFJLZBroadProperty D Cphase c):
    CFJLZBroadProperty (D-P.c₀/2) Cphase c:=by
  intro a ha γstar hγstar
  have ha1:1<a:=ha.1
  have ha2:a<5/4:=ha.2
  let a':ℝ:=(a+5/4)/2
  have haa:a<a':=by unfold a';linarith
  have ha':a'∈Ioo (1:ℝ) (5/4):=⟨by linarith,by unfold a';linarith⟩
  let V:=Cphase 1
  have hV:0≤V:=hCphase _
  let γ:=min γstar (1/2)
  have hγ:0<γ:=lt_min hγstar (by norm_num)
  have hγstar':γ≤γstar:=min_le_left _ _
  have hγ1:γ≤1:= (min_le_right _ _).trans (by norm_num)
  obtain ⟨N,hN⟩:=exists_nat_gt (20/P.ω+2)
  have hN1:1<N:=by
    have H:2<(N:ℝ):=lt_of_le_of_lt (by linarith [div_nonneg (by norm_num:0≤(20:ℝ)) P.ω_pos.le]) hN
    exact_mod_cast (show (1:ℝ)<(N:ℝ) by linarith)
  have hNω:20≤P.ω*N:=by
    have H:20/P.ω≤N:=by linarith
    have H':20≤(N:ℝ)*P.ω:=(div_le_iff₀ P.ω_pos).mp H
    simpa [mul_comm] using H'
  let Mphase:=∑j∈Finset.range (max 3 N+1),Cphase j
  have hMphase:0≤Mphase:=Finset.sum_nonneg (fun j _=>hCphase j)
  have hDerPhase:∀j≤max 3 N,Cphase j≤Mphase:=fun j hj=>Finset.single_le_sum (fun i _=>hCphase i) (Finset.mem_range.mpr (by omega))
  have hδ:0<P.δ:=by rw [P.hδ];positivity
  have hδ1:P.δ≤1:=by rw [P.hδ];linarith
  obtain ⟨n,Ctop,hLn,hCtop,hTop⟩:=actual_CFJLZ_d32_finish (P.τ/100) P.δ Mphase c N (by positivity [P.hτ]) hδ hδ1 hMphase hc hN1
  let L:ℕ:=2^n
  have hLcast:(L:ℝ)=(2:ℝ)^n:=by unfold L;push_cast;rfl
  have hLr:8≤(L:ℝ):=hLcast ▸ hLn
  have hL:2≤L:=by exact_mod_cast (show (2:ℝ)≤(L:ℝ) by linarith)
  have hL0:0<(L:ℝ):=by linarith
  obtain ⟨γ₁,hγ₁,b₁,hb₁,Cb₁,hCb₁,Ctest₁,hCT₁,hB₁⟩:=hPrev a ha (P.e/2000) (by positivity [P.e_pos])
  have hγ₁s:γ₁<P.e/1000:=by linarith [hγ₁.2,P.e_pos]
  obtain ⟨γ₀,hγ₀,b',hb',Cb,hCb,Ctest0,hCT0,hBroad0⟩:=hPrev a' ha' (min (γ/4) (P.v/8)) (lt_min (by positivity) (by positivity [P.hv]))
  have hγ₀a:γ₀≤γ/4:=hγ₀.2.trans (min_le_left _ _)
  have hγ₀v:γ₀≤P.v/8:=hγ₀.2.trans (min_le_right _ _)
  let Ctest:=fun j=>max 1 (Ctest0 j)
  have hCT:∀j,0≤Ctest j:=fun j=>zero_le_one.trans (le_max_left _ _)
  have hCT1:1≤Ctest 0:=le_max_left _ _
  have hB₂:ActualBroadBound a' D γ₀ b' Cb Cphase Ctest c:=
    broadBound_param_mono a' a' D γ₀ b' Cb Cphase Ctest0 Ctest c le_rfl hb'.1.le hCT (fun j=>le_max_right _ _) hBroad0
  let u:=min (P.v/20) (min (P.c₀/2) (γ*b'/100))
  have hu:0<u:=lt_min (by positivity [P.hv]) (lt_min (by positivity [P.c₀_pos]) (by positivity [hb'.1]))
  have huv:u<P.v/10:=lt_of_le_of_lt (min_le_left _ _) (by linarith [P.hv])
  have huc₀:u≤P.c₀:=(min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [P.c₀_pos]))
  have hu1:u<1:=(huv.trans (by linarith [P.v_small_absolute hD₀']))
  have hγu:u≤γ*b'/100:=(min_le_right _ _).trans (min_le_right _ _)
  have hGap:u/2<b'*(γ-γ₀)/2:=by
    nlinarith only [hγu,mul_le_mul_of_nonneg_left hγ₀a hb'.1.le,mul_pos hγ hb'.1]
  have hVsmall:P.v>γ₀+u/2:=by linarith
  have hγ95:γ₀+u/2<95:=by linarith
  obtain ⟨b,p,hb,hbM,hb1,hp,hRecord⟩:=all_record_producers hD₀ hD₀' P L hL N hNω a D γ₁ b₁ Cb₁ c V γ u (b'/2)
    ha1 ha2 hD hγ₁.1 hγ₁s hb₁.1 hCb₁.le hc hV hγ hγ1 hu huv (by positivity [hb'.1])
    Cphase Ctest₁ hCphase (fun j=>(hCT₁ j).le) hC₀ hC₁ le_rfl hB₁ hInc
  choose CR hCR hR using hRecord
  obtain ⟨CL,hCL,hLow⟩:=cfjlzLowDim_global_bound P.b₀ L V P.ω 1 b b' u P.v γ γ₀ p
    P.b₀_pos (by linarith) hV P.ω_pos (by norm_num) hb'.1 hb'.2.le hbM hu hVsmall hγ₀.1 (by linarith) hGap hγ95 hp
    Cphase Ctest c hCphase hCT hCT1 hC₀ hC₁ le_rfl
  let CP:=fun j=>1+Ctest j+CL j+∑i:Fin P.m,CR i j
  have hSum:∀j,0≤∑i:Fin P.m,CR i j:=fun j=>Finset.sum_nonneg (fun i _=>(hCR i j).le)
  have hCP:∀j,0<CP j:=fun j=>by unfold CP;linarith [hCT j,hCL j,hSum j]
  have hCtest:∀j,Ctest j≤CP j:=fun j=>by unfold CP;linarith [hCL j,hSum j]
  have hCL':∀j,CL j≤CP j:=fun j=>by unfold CP;linarith [hCT j,hSum j]
  have hCR':∀i j,CR i j≤CP j:=by
    intro i j
    have H:CR i j≤∑i':Fin P.m,CR i' j:=Finset.single_le_sum (fun i _=>(hCR i j).le) (Finset.mem_univ _)
    unfold CP
    linarith [hCT j,hCL j]
  -- The finite family of record producers is imposed at once.
  have hRecEvt:∀ᶠK:ℝ in atTop,∀i:Fin P.m,
      (∀(T:BetaFrequencyTree),T.branching=L→K^P.b₀/(L:ℝ)≤T.H→T.H≤K→
      ∀(μ:Measure Plane)[IsFiniteMeasure μ](o:Plane),o.2=0→
      (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
      ∀(E:Set Plane)(M Q:ℝ),0<M→0<Q→MeasurableSet E→E⊆halfOpenSquare o (K^2)→
      μ.real E≤M→M/Q≤μ.real E→Q≤T.H^P.ζ→4*Q≤(Real.log (2*K))^2→
      (∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤(4*(L:ℝ)^2)*M*T.H^P.ζ*(l/K^2)^(P.dim (i.val+1)))→
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      ∀lam:ℝ,K^(-5:ℝ)≤lam→
      E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ (CR i)→
      (∀z∈E,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam)→
      K^(D-2*P.c₀)<lam^2*(μ.real E)^(2/3:ℝ)→
      ∃A⊆E,MeasurableSet A∧M/(2*Q)≤μ.real A∧0<μ.real A∧
        ∀z∈A,InductionRecordGood (P.dim (i.val+1)) o T h K V P.ω P.δ P.τ φ N u P.v p lam z):=
    eventually_all.mpr hR
  have hZeroNum:=lowdim_final_contradiction hD₀ P L Cb 0 hL0 hCb.le le_rfl P.c₀_pos.le
  have hLowNum:=lowdim_final_contradiction hD₀ P L (20*Cb) u hL0 (by positivity) hu.le huc₀
  have hTopNum:=topdim_final_contradiction hD₀ P Ctop u hCtop hu.le huv
  have hTopEvt:=hTop u P.v p hu hu1 (by linarith) hp
  have hLevel:ActualCenteredLevelBound a (D-P.c₀) γ b Cphase CP c:=by
    filter_upwards [hRecEvt,hLow,hTopEvt,hZeroNum,hLowNum,hTopNum,eventually_ge_atTop (4:ℝ),
      eventual_selection_loss_power P.m P.b₀ L P.ζ P.b₀_pos hL0 P.ζ_pos,
      eventual_loss_log_budget P.m P.c₀ P.c₀_pos,
      eventual_depth_loss P L hL0,
      eventual_tree_large P.b₀ L (max 16 (3/(a'-a))) P.b₀_pos hL0] with K hRec hLow hTop hZeroNum hLowNum hTopNum hK hLoss hPlog hDepth hHlarge
      o ho μ _ hMu φ h hφM hφ hh hLp hEn hSupp E₀ hE₀ hParent lam hLam hM0 hAmp
    let M:=μ.real E₀
    have hK0:0<K:=by linarith
    have hM:0<M:=(Real.rpow_pos_of_pos hK0 _).trans_le hM0
    have hLam0:0<lam:=(Real.rpow_pos_of_pos hK0 _).trans_le hLam
    by_contra! hContr
    have hSub:E₀⊆halfOpenSquare o (K^2):=fun z hz=>(hParent hz).1
    obtain ⟨j,T,E,hj,hTL,hE,hESub,hMass,hME,hHlb,hHK,hGrowth,hCnt,hHmax⟩:=
      cfjlz_select_induction P.m L P.hm hL P.ζ P.ζ_pos (by linarith [P.ζ_small]) K (by linarith) μ E₀ o hE₀ hSub hM
    have hHlb':K^P.b₀/(L:ℝ)≤T.H:=by simpa only [P.hb₀] using hHlb
    have hH16:16≤T.H:=(le_max_left _ _).trans (hHlarge T.H hHlb')
    have hSuppGap:a+3/T.H≤a':=by
      have H:3/(a'-a)≤T.H:=(le_max_right _ _).trans (hHlarge T.H hHlb')
      have H':3≤T.H*(a'-a):=(div_le_iff₀ (by linarith:0<a'-a)).mp H
      have H'':3/T.H≤a'-a:=(div_le_iff₀ T.H_pos).mpr (by simpa [mul_comm] using H')
      linarith
    have hLossP:selectionLoss P.m K≤T.H^P.ζ:=hLoss T.H T.H_pos hHlb'
    have hPosP:0<selectionLoss P.m K:=selectionLoss_pos (by linarith)
    have hAmpE:∀z∈E,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam:=fun z hz=>hAmp z (hESub hz)
    have hTime:∀z∈E,|z.2|≤K^2:=by
      intro z hz
      have H:0≤z.2∧z.2<K^2:=by simpa [halfOpenSquare,ho] using (hSub (hESub hz)).2
      rw [abs_of_nonneg H.1];exact H.2.le
    have hLargeE:=selection_large_preserved (by linarith) hM hME.le hPosP P.c₀_pos hLam0.le hMass hPlog.1 hContr
    have hCnt':j<P.m→((occupiedGridKeys E o (K^2/T.H) T.Hnat).card:ℝ)≤T.H^(P.dim j+3/(2*(P.m:ℝ))):=hCnt
    have hTLr:(T.branching:ℝ)=(L:ℝ):=by exact_mod_cast hTL
    by_cases hj0:j=0
    · have hZero:0<P.m:=P.hm
      have hOcc:=hCnt' (by omega)
      have hDim0:P.dim j=0:=by rw [hj0,BroadFixedParameters.dim,Nat.cast_zero,zero_mul]
      rw [hDim0,zero_add] at hOcc
      obtain ⟨z₀,hz₀,hSq⟩:=exists_occupied_square_mass T K hK0 o μ E E hE subset_rfl (hESub.trans hSub) hME 0 (3/(2*(P.m:ℝ))) (by simpa only [zero_add] using hOcc)
      let A:=E∩gridSquareAt o (K^2/T.H) z₀
      have hA:MeasurableSet A:=hE.inter (gridSquare_measurable _ _ _)
      have hAsub:A⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest∩gridSquareAt o (K^2/T.H) z₀:=by
        intro z hz
        exact ⟨actualBroadSet_mono_parameters φ h _ K b b γ γ (by linarith) le_rfl hb.le le_rfl CP Ctest hCtest (hParent (hESub hz.1)),hz.2⟩
      have hSqB:=d0_square_bound T K hK (by linarith) hHK o z₀ o a a' D Cb b b' γ γ₀ lam haa.le hb'.1 hbM hb'.2.le (by linarith)
        Cphase Ctest Ctest hCT (fun _=>le_rfl) c hB₂ φ hφM hφ h hh hLp hSupp μ hMu A hA hLam0.le hAsub (fun z hz=>(hAmpE z hz.1).1)
      have hMass':M/(2*selectionLoss P.m K)≤μ.real E:=(div_le_div_of_nonneg_left hM.le hPosP (by linarith)).trans hMass
      have hPow:=Real.rpow_le_rpow (mul_nonneg measureReal_nonneg (Real.rpow_nonneg T.H_pos.le _)) hSq (by norm_num:(0:ℝ)≤2/3)
      have hTerm:lam^2*(μ.real E*T.H^(-(0+3/(2*(P.m:ℝ)))))^(2/3:ℝ)≤Cb*(K/Real.sqrt T.H)^D*T.H^(-2*(0/3)+P.δ+P.ζ):=by
        calc
          _≤lam^2*(μ.real A)^(2/3:ℝ):=mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
          _≤Cb*(K/Real.sqrt T.H)^D:=hSqB.trans (by nlinarith only [mul_le_mul_of_nonneg_left hEn (mul_nonneg hCb.le (Real.rpow_nonneg (by positivity :0≤K/Real.sqrt T.H) D))])
          _≤_:=le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by linarith [P.ζ_pos]))
      have H:=hZeroNum T hHlb' hHK D hD 0 M (μ.real E) lam hM.le hME.le hLam0.le hMass' hLossP (by simpa using hTerm)
      exact (not_lt_of_ge H.le) hContr
    · have hjpos:0<j:=Nat.pos_of_ne_zero hj0
      let i:Fin P.m:=⟨j-1,by omega⟩
      have hi:i.val+1=j:=by unfold i;dsimp;omega
      have hDimj:P.dim (i.val+1)=P.dim j:=by rw [hi]
      have hCgrow:∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤4*(L:ℝ)^2*M*T.H^P.ζ*(l/K^2)^(P.dim (i.val+1)):=by
        intro x l hl hl'
        rw [hDimj]
        have hPow: (L:ℝ)^(P.ζ+P.dim j)≤(L:ℝ)^2:=by rw [←Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [P.ζ_small,P.dim_le hj])
        have H:=hGrowth x l hl hl'
        change μ.real (E∩closedSquare x l)≤4*(L:ℝ)^(P.ζ+P.dim j)*M*T.H^P.ζ*(l/K^2)^(P.dim j) at H
        exact H.trans (by gcongr; exact Real.rpow_nonneg (div_nonneg (hK0.le.trans hl) (sq_nonneg K)) _)
      have hParentR:E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ (CR i):=
        hESub.trans (hParent.trans (actualBroadSet_mono_parameters φ h _ K b b γ γ (by linarith) le_rfl hb.le le_rfl CP (CR i) (hCR' i)))
      obtain ⟨A,hASub,hA,hAMass,hAM,hGood⟩:=hRec i T hTL hHlb' hHK μ o ho hMu E M (selectionLoss P.m K) hM hPosP hE
        (hESub.trans hSub) (measureReal_mono hESub) hMass hLossP hPlog.2 hCgrow φ h hφM hφ hh hLp hEn hSupp lam hLam hParentR hAmpE hLargeE
      by_cases hjm:j=P.m
      · have hd32:P.dim (i.val+1)=3/2:=by rw [hi,hjm,P.dim_max]
        have hGood':∀z∈A,D32RecordGood T h φ K (P.τ/100) P.δ u P.v p lam N z:=by
          intro z hz
          have H:=hGood z hz
          rw [hd32] at H
          unfold InductionRecordGood inductionHeavyNodes inductionTubeMass at H
          rw [if_neg (lt_irrefl _),show (3/2:ℝ)/3=1/2 by norm_num,show -2*(1/2:ℝ)+P.δ= -1+P.δ by ring] at H
          exact H
        have H:=hTop T (hTLr.trans hLcast) hHK (by simpa only [←hTLr] using hHmax hjm) φ hφ.smooth hφM
          (fun x hx j hj=>(hφ.bounds j x hx).trans (hDerPhase j hj)) hφ.nondegenerate h hh hLp hEn a ha1 ha2 hSupp μ hMu A hA o
          ((hASub.trans (hESub.trans hSub)).trans (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))
          (fun z hz=>hTime z (hASub hz)) lam hLam (fun z hz=>(hAmpE z (hASub hz)).1) hGood'
        have hFinal:=hTopNum D hD M (μ.real A) lam hM.le hAM.le hAMass H
        exact (not_lt_of_ge hFinal.le) hContr
      · have hjlt:j<P.m:=lt_of_le_of_ne hj hjm
        have hd32:P.dim (i.val+1)<3/2:=by rw [hi];exact P.dim_lt hjlt
        let dt:=P.dim (i.val+1)
        have hD₁:dt=P.dim j:=hDimj
        have hRecords:∀z∈A,∃R:Finset FrequencyNode,
            (∀I∈R,T.validNode I)∧(↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval∧
            (R.card:ℝ)≤K^(u/4)∧
            (∑I∈R,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖)≤2*K^(-p)*lam∧
            (∑I∈(firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf
              (cfjlzRetainedMass o T h (K^2/T.H) V P.ω φ) (dt/3) (T.H^(-2*(dt/3)+P.δ)) (T.H^(-(P.τ/100))) z).filter
              (fun I=>∀J∈R,¬T.ancestor I J),T.intervalScore φ h I z)≤K^(-P.v)*lam:=by
          intro z hz
          have H:=hGood z hz
          unfold InductionRecordGood inductionHeavyNodes inductionTubeMass at H
          rw [if_pos hd32] at H
          exact H
        let R:=fun z=>if hz:z∈A then Classical.choose (hRecords z hz) else ∅
        have hRspec:∀z∈A,
            (∀I∈R z,T.validNode I)∧(↑(R z):Set FrequencyNode).PairwiseDisjoint T.nodeInterval∧
            ((R z).card:ℝ)≤K^(u/4)∧
            (∑I∈R z,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖)≤2*K^(-p)*lam∧
            (∑I∈(firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf
              (cfjlzRetainedMass o T h (K^2/T.H) V P.ω φ) (dt/3) (T.H^(-2*(dt/3)+P.δ)) (T.H^(-(P.τ/100))) z).filter
              (fun I=>∀J∈R z,¬T.ancestor I J),T.intervalScore φ h I z)≤K^(-P.v)*lam:=by
          intro z hz
          unfold R
          simp only [dif_pos hz]
          exact Classical.choose_spec (hRecords z hz)
        have hParentLow:A⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ CL:=
          hASub.trans (hESub.trans (hParent.trans (actualBroadSet_mono_parameters φ h _ K b b γ γ (by linarith) le_rfl hb.le le_rfl CP CL hCL')))
        have hLowB:=hLow T h hh hLp (by simpa using hEn) a a' ha1 ha2 hSuppGap hSupp φ hφM hφ
          hH16 hHK hHlb' hTLr.le o μ hMu A E hA hASub (hESub.trans hSub) hAM
          dt (3/(2*(P.m:ℝ))) (dt/3) (T.H^(-2*(dt/3)+P.δ)) (P.τ/100)
          (Real.rpow_pos_of_pos T.H_pos _) (by positivity [P.hτ])
          (by rw [hD₁];exact hCnt' hjlt) lam hLam hParentLow (fun z hz=>hTime z (hASub hz))
          (fun z hz=>hAmpE z (hASub hz)) R (fun z hz=>(hRspec z hz).1) (fun z hz=>(hRspec z hz).2.1)
          (fun z hz=>(hRspec z hz).2.2.1) (fun z hz=>(hRspec z hz).2.2.2.1) (fun z hz=>(hRspec z hz).2.2.2.2)
          D Cb hCb.le hB₂
        have hDepthB:=hDepth T hHlb' hHK
        have hTerm:(K^(-u/2)*lam)^2*(μ.real A*T.H^(-(dt+3/(2*(P.m:ℝ)))))^(2/3:ℝ)≤
            (20*Cb)*(K/Real.sqrt T.H)^D*T.H^(-2*(dt/3)+P.δ+P.ζ):=by
          apply hLowB.trans
          rw [Real.rpow_add T.H_pos (-2*(dt/3)+P.δ) P.ζ]
          have H:=mul_le_mul_of_nonneg_right hDepthB (Real.rpow_nonneg T.H_pos.le (-2*(dt/3)+P.δ))
          have H':=mul_le_mul_of_nonneg_left H (show 0≤20*Cb*(K/Real.sqrt T.H)^D by positivity)
          convert H' using 1 <;> ring
        have hFinal:=hLowNum T hHlb' hHK D hD dt M (μ.real A) lam hM.le hAM.le hLam0.le hAMass hLossP hTerm
        exact (not_lt_of_ge hFinal.le) hContr
  have hLevel':ActualCenteredLevelBound a (D-2*(P.c₀/2)) γ b Cphase CP c:=by
    rw [show D-2*(P.c₀/2)=D-P.c₀ by ring]
    exact hLevel
  obtain ⟨Cbout,hCbout,hOut⟩:=broadLevel_sum a D (P.c₀/2) γ b ha2 (by nlinarith [P.c₀_small,hD]) (by positivity [P.c₀_pos])
    Cphase CP c (fun j=>(hCP j).le) hLevel'
  refine ⟨γ,⟨hγ,hγstar'⟩,b,⟨hb,hb1⟩,Cbout,hCbout,CP,hCP,?_⟩
  exact unitBroadBound_homogeneous a (D-P.c₀/2) γ b Cbout Cphase CP c (fun j=>(hCP j).le) hCbout.le
    (centeredUnitBroadBound_translate a (D-P.c₀/2) γ b Cbout Cphase CP c (fun j=>(hCP j).le) hOut)

end R532.CFJLZSelection
