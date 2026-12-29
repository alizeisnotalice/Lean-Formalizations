module
public import R532.CFJLZTel.PhysicalAux

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform R532.Decoupling
open scoped Classical BigOperators Topology ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

def d32SelectedNodes (T:BetaFrequencyTree)(h:ℝ → ℂ)(φ:ℝ → ℝ)
    (K κ δ:ℝ)(N:ℕ)(z:Plane):Finset FrequencyNode:=
  firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf
    (cfjlzWeightedMass T h (K^2/T.H) φ N) (1/2) (T.H^(-1+δ)) (T.H^(-κ)) z

/-- Physical selected sets supplied by the actual Proposition 2.6 and
Lemma 2.5, with precisely the true first-heavy family. -/
def D32RecordGood (T:BetaFrequencyTree)(h:ℝ → ℂ)(φ:ℝ → ℝ)
    (K κ δ u v p lam:ℝ)(N:ℕ)(z:Plane):Prop:=
  ∃R:Finset FrequencyNode,
    (∀J ∈ R,T.validNode J) ∧ (↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval ∧ 
      (R.card:ℝ) ≤ K^(u/4) ∧ 
      (∑J ∈ R,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z‖) ≤ 2*K^(-p)*lam ∧ 
      (∑I ∈ (d32SelectedNodes T h φ K κ δ N z).filter (fun I=>∀J ∈ R,¬T.ancestor I J),
        T.intervalScore φ h I z) ≤ K^(-v)*lam

theorem d32Data_cap_eq (T:BetaFrequencyTree)(h:ℝ → ℂ)(φ:ℝ → ℝ)
    (hf:ContDiffOn ℝ ∞ φ phaseDomain)(Ω:LinePacket)(K R κ δ:ℝ)(N:ℕ)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ → ℂ) ⊆ Icc (-R) R)(r:ℕ):
    (d32Data T h φ hf Ω K R κ δ N hK hΩ).cap r=betaTreeCap T (1/2) (T.H^(-1+δ)) r:=by
  simp only [d32Data,literalTreeData,CFJLZTreeData.cap,treeCap,betaTreeCap,BetaFrequencyTree.decouplingTree]
  rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring]
  rfl

/-- Actual normalized physical d=3/2 completion of CFJLZ Proposition
2.2 after (2.12), (2.15), (2.16). No broad or cutoff conclusion
is assumed. The branching choice is made before u,v,p. -/
theorem actual_CFJLZ_d32_finish (κ δ M c:ℝ)(N:ℕ)(hκ:0<κ)(hδ:0<δ)(hδ1:δ ≤ 1)
    (hM:0 ≤ M)(hc:0<c)(hN:1<N):
    ∃n:ℕ,∃C:ℝ,8 ≤ (2:ℝ)^n ∧ 0 ≤ C ∧ 
      ∀(u v p:ℝ),0<u → u<1 → u/2<v → 0<p → 
      ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),(T.branching:ℝ)=(2:ℝ)^n → T.H ≤ K → K ≤ (T.branching:ℝ)*T.H → 
      ∀(φ:ℝ → ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(hφ:Measurable φ),
      (∀x ∈ phaseDomain,∀j ≤ max 3 N,|iteratedDeriv j φ x| ≤ M) → 
      (∀x ∈ phaseDomain,c ≤ |iteratedDeriv 2 φ x|) → 
      ∀(h:ℝ → ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume),
      (∫ξ,‖h ξ‖^2) ≤ 1 → ∀a:ℝ,1<a → a<5/4 → 
      (∀ᵐξ∂volume,ξ ∈ Icc (-a) a ∨ h ξ=0) → 
      ∀(μ:Measure Plane)[IsFiniteMeasure μ],(∀x s,1 ≤ s → μ.real (closedSquare x s) ≤ s) → 
      ∀(E:Set Plane)(hE:MeasurableSet E)(o:Plane),E ⊆ closedSquare o (K^2) → 
      (∀z ∈ E,|z.2| ≤ K^2) → ∀lam:ℝ,K^(-5:ℝ) ≤ lam → 
      (∀z ∈ E,lam ≤ ‖actualPhaseEvolution φ h (fun _=>1) z‖) → 
      (∀z ∈ E,D32RecordGood T h φ K κ δ u v p lam N z) → 
      lam^2*(μ.real E)^(2/3:ℝ) ≤ C*K^(u+δ):=by
  obtain ⟨Ω,R,n,Cm,hR,hn,hCm,hWin,hΩ,hMeasure⟩:=d32_measure_receiver κ δ M c N hκ hδ hM hc hN
  obtain ⟨H₀,Ccut,hH₀,hCcut,hRapid⟩:=d32_cutoff_rapid κ δ M 102 N hκ hM (by norm_num) (by omega)
  obtain ⟨Cscore,hCscore,hScoreUniform⟩:=tel_actual_score_uniform
  let L:ℝ:=(2:ℝ)^n
  let BΩ:ℝ:=max 1 (SchwartzMap.seminorm ℝ 0 0 Ω)
  let B:ℝ:=BΩ*(5/(2*Real.pi))
  let A:ℝ:=BΩ*Cscore
  let C:ℝ:=Cm^(1/3:ℝ)*L^((2-2*δ)/3:ℝ)
  have hL:1 ≤ L:=by dsimp [L];linarith only [hn]
  have hL0:0<L:=by linarith
  have hBΩ:0 ≤ BΩ:=by unfold BΩ;exact zero_le_one.trans (le_max_left _ _)
  have hΩB:∀t,‖Ω t‖ ≤ BΩ:=fun t=>(SchwartzMap.norm_le_seminorm ℝ Ω t).trans (le_max_right _ _)
  have hB:0 ≤ B:=by unfold B;positivity
  have hA:0 ≤ A:=mul_nonneg hBΩ hCscore.le
  have hC:0 ≤ C:=by unfold C;positivity
  refine ⟨n,C,hn,hC,?_⟩
  intro u v p hu hu' hv hp
  filter_upwards [eventually_ge_atTop (L*max 8 H₀),
    eventually_ge_atTop (2:ℝ),actual_large_free_piece L u p hL hu hp,
    actual_tel_pointwise_large L u v Ccut B A hL hu hu' hv hCcut hB hA] with K hKlarge hK hFree hTel
  intro T hTL hHK hKH φ hf hφ hDer hCurv h hh hLp hEn a ha ha' hSupp μ inst hMu E hE o hEsub hTime lam hLam hAmp hGood
  let hK0:0<K:=by linarith
  have hLam0:0<lam:=(Real.rpow_pos_of_pos hK0 _).trans_le hLam
  have hKH':K ≤ L*T.H:=by simpa only [hTL] using hKH
  have hHH:max 8 H₀ ≤ T.H:=le_of_mul_le_mul_left (hKlarge.trans hKH') hL0
  have hH:8 ≤ T.H:=(le_max_left _ _).trans hHH
  have hH₀':H₀ ≤ T.H:=(le_max_right _ _).trans hHH
  have hRatio:K/T.H ≤ T.branching:=(div_le_iff₀ T.H_pos).mpr hKH
  have hInt:=compact_frequency_integrable h hLp hSupp
  have hL1:=tel_l1_frequency_bound h hLp hEn (by linarith :a ≤ 2) hSupp
  let D:=d32Data T h φ hf Ω K R κ δ N hK0 hΩ
  let S:=d32Set T h (K^2/T.H)
  have hSeries:=d32_data_series T h hh hLp φ hf Ω K R κ δ M N hN hM hH hHK hΩ
    (fun x hx j hj hj'=>hDer x hx j (hj'.trans (max_le_max_right N (by norm_num))))
  have hCov:∀z ∈ E,∃r ≤ T.depth,∃k<T.nodeCount r,K^(-u/2)*lam ≤ ‖infiniteTreeY D S r k (planeChart.symm z)‖:=by
    intro z hz
    let e:=cfjlzWeightedMass T h (K^2/T.H) φ N
    let G:=d32SelectedNodes T h φ K κ δ N z
    let F:=fun k=>∑'i:TubeIndex,if i ∈ S ∧ D.leaf i ∈ D.T.block 0 k then D.F i (planeChart.symm z) else 0
    let χ:=fun r k=>infiniteTreeχ D S r k (planeChart.symm z)
    have hMass:=d32_mass_weight_crosswalk T h φ hf Ω K R κ δ N hK0 hΩ z
      (fun k=>(hSeries k (planeChart.symm z)).1)
    have hRawEq:=d32_raw_all_crosswalk T h hh hLp hInt φ hφ hf Ω K R κ δ N hH hK0 hΩ z
      (fun k=>(hSeries k (planeChart.symm z)).2)
    have hRaw:∀I,T.validNode I → rawTree (telTree T) F I.1 I.2=
        Ω (z.2/K^2)*actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z:=by
      intro I hI
      exact hRawEq I.1 hI.1 I.2
    have hCut:∀I,T.validNode I → 
        ‖χ I.1 I.2‖ ≤ 1 ∧ ‖1-χ I.1 I.2‖ ≤ 1 ∧ 
        (betaTreeCap T (1/2) (T.H^(-1+δ)) I.1 ≤ betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf e (1/2)
             (T.H^(-1+δ)) I.1 I.2 z → ‖χ I.1 I.2‖ ≤ Ccut*T.H^(-102:ℝ)) ∧ 
        (betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf e (1/2) (T.H^(-1+δ)) I.1 I.2 z
 ≤ T.H^(-κ)*betaTreeCap T (1/2) (T.H^(-1+δ)) I.1 → ‖1-χ I.1 I.2‖ ≤ Ccut*T.H^(-102:ℝ)):=by
      intro I hI
      have H:=hRapid T h φ hf Ω K R hH₀' hHK hΩ
        (fun x hx=>hDer x hx 2 (by omega)) I.1 I.2 hI.1 hI.2
        (fun k z=>(hSeries k z).1) (planeChart.symm z)
      have hCap:=d32Data_cap_eq T h φ hf Ω K R κ δ N hK0 hΩ I.1
      change D.cap I.1=_ at hCap
      have hMass':infiniteTreeMass D S I.1 I.2 (planeChart.symm z)=
          betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf e (1/2) (T.H^(-1+δ)) I.1 I.2 z:=(hMass I.1 I.2).1
      change ‖χ I.1 I.2‖ ≤ 1 ∧ ‖1-χ I.1 I.2‖ ≤ 1 ∧ 
        (D.cap I.1 ≤ infiniteTreeMass D S I.1 I.2 (planeChart.symm z) → ‖χ I.1 I.2‖ ≤ Ccut*T.H^(-102:ℝ)) ∧ 
        (infiniteTreeMass D S I.1 I.2 (planeChart.symm z) ≤ T.H^(-κ)*D.cap I.1 → ‖1-χ I.1 I.2‖ ≤ Ccut*T.H^(-102:ℝ)) at H
      rwa [hCap,hMass'] at H
    have hAllRaw:∀I,T.validNode I → ‖rawTree (telTree T) F I.1 I.2‖ ≤ B:=by
      intro I hI
      rw [hRaw I hI,norm_mul]
      apply mul_le_mul (hΩB _) (tel_interval_rawBound T I hI φ h hInt hL1 z) (norm_nonneg _) hBΩ
    obtain ⟨Rs,hRs,hDis,hCount,hRsum,hSsum⟩:=hGood z hz
    have hL':T.branching ≤ L:=by exact hTL.le
    obtain ⟨P,hPfree,hP,hPamp,hPscore⟩:=hFree T hL' hHK (by linarith) Rs G hRs hDis hCount φ h hφ hh hLp a ha ha' hSupp z lam v hLam0 (hAmp z hz) hRsum hSsum
    have hWin':1 ≤ ‖Ω (z.2/K^2)‖:=by
      apply hWin
      apply abs_le.mp
      rw [abs_div,abs_of_pos (sq_pos_of_pos hK0),div_le_one (sq_pos_of_pos hK0)]
      exact hTime z hz
    have hRawP:2*K^(-u/2)*lam ≤ ‖rawTree (telTree T) F P.1 P.2‖:=by
      rw [hRaw P hP,norm_mul]
      exact hPamp.trans (le_mul_of_one_le_left (norm_nonneg _) hWin')
    let score:=fun I=>A*T.intervalScore φ h I z
    have hPos:∀I ∈ G,0 ≤ score I:=fun I _=>mul_nonneg hA ENNReal.toReal_nonneg
    have hSc:∀I ∈ G,T.validNode I → (T.nodeInterval I∩T.nodeInterval P).Nonempty → 
        ‖telIntersectRaw T P I F‖ ≤ score I:=by
      intro I hI hV hMeet
      exact hScoreUniform T P I hP hV hMeet F (Ω (z.2/K^2)) BΩ hBΩ (hΩB _) φ h hφ hh hLp hEn z hRaw
    have hSum:∑I ∈ G.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),score I ≤ A*K^(-v)*lam:=by
      unfold score
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hPscore hA).trans_eq (by ring)
    have H:=hTel T hHK hKH' ℕ Plane T.freqKeys BetaFrequencyTree.freqLeaf e (1/2) (T.H^(-1+δ)) (T.H^(-κ))
      z P hP F χ lam hLam hRawP (fun I hI=>⟨(hCut I hI).1,(hCut I hI).2.1⟩)
      (fun I hI=>(hCut I hI).2.2.1) (fun I hI=>(hCut I hI).2.2.2) hAllRaw score hPos hSc hSum
    refine ⟨P.1,hP.1,P.2,hP.2,?_⟩
    rw [infiniteTreeY_cutoffTree D S (planeChart.symm z)]
    exact H
  have hEnergy:=hMeasure T K hH hHK hTL hRatio φ hf hDer hCurv h hh hLp hEn μ hMu E hE (K^(-u/2)*lam)
    (mul_nonneg (Real.rpow_nonneg hK0.le _) hLam0.le) hCov
  have hMass:μ.real E ≤ K^2:=(measureReal_mono hEsub).trans (hMu o (K^2) (by nlinarith only [hK]))
  exact d32_numeric_finish (by linarith) T.H_pos hHK hL0 (by simpa [hTL] using hRatio) hLam0.le
    ENNReal.toReal_nonneg hMass hu.le hδ.le hδ1 hCm hEnergy

end
end R532.CFJLZSelection
