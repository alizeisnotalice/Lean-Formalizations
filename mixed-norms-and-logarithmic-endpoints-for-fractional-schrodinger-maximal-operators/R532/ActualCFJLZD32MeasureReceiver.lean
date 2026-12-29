module
public import R532.ActualCFJLZD32CutoffRapid

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

/-- Genuine d=3/2 measure estimate, after the pointwise selected
cutoff-cover step of (2.27). The same physical tube bank, time window and
cutoffs enter both estimates. -/
theorem d32_measure_receiver (κ δ M c:ℝ)(N:ℕ)(hκ:0<κ)(hδ:0<δ)(hM:0≤M)(hc:0<c)(hN:1<N):
    ∃(Ω:R532.Decoupling.LinePacket)(R:ℝ)(n:ℕ)(C:ℝ),0≤R∧8≤(2:ℝ)^n∧0≤C∧
      (∀t∈Icc (-1:ℝ) 1,1≤‖Ω t‖)∧
      ∃hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R,
      ∀(T:BetaFrequencyTree)(K:ℝ)(hH:8≤T.H)(hHK:T.H≤K)(hL:(T.branching:ℝ)=(2:ℝ)^n)
      (hRatio:K/T.H≤T.branching)
      (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)
      (hDer:∀x∈R532.Decoupling.phaseDomain,∀j≤max 3 N,|iteratedDeriv j φ x|≤M)
      (hCurv:∀x∈R532.Decoupling.phaseDomain,c≤|iteratedDeriv 2 φ x|)
      (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤1)
      (μ:Measure Plane)[IsFiniteMeasure μ](hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s)
      (E:Set Plane)(hE:MeasurableSet E)(amp:ℝ)(hAmp:0≤amp),
      let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
      let S:=d32Set T h (K^2/T.H)
      (∀z∈E,∃r≤T.depth,∃k<T.nodeCount r,amp≤‖R532.Decoupling.infiniteTreeY D S r k (R532.Decoupling.planeChart.symm z)‖)→
      amp^6*μ.real E≤C*T.H^(-2+2*δ)*K^δ:=by
  obtain ⟨Ω,R,hRp,hΩ,hWin⟩:=R532.Decoupling.exists_original_timeWindow
  have hR:=hRp.le
  obtain ⟨n,hn,C,hC,hMain⟩:=R532.Decoupling.actual_CFJLZ_d32_measure_bound d32Cutoff Ω d32Cutoff_compact d32Cutoff_support
    hδ hκ (M:=1/4) (by norm_num) hM hR hc hδ.le hΩ hN
  let B:=R532.Decoupling.treeMeasureConstant (R532.Decoupling.treeGlobalBandRadius M R)
    (R532.Decoupling.treeGlobalBandRadius_pos hM hR) (2:ℝ≥0∞)
  refine ⟨Ω,R,n,B.toReal*C,hR,hn,mul_nonneg ENNReal.toReal_nonneg hC,(fun t ht=>hWin t (abs_le.mpr ht)),hΩ,?_⟩
  intro T K hH hHK hL hRatio φ hf hDer hCurv h hh hLp hEn μ inst hMu E hE amp hAmp
  dsimp only
  let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
  let S:=d32Set T h (K^2/T.H)
  intro hCover
  let ν:=Measure.map R532.Decoupling.planeChart.symm μ
  haveI:IsFiniteMeasure ν:=Measure.isFiniteMeasure_map μ _ 
  have hE':MeasurableSet (R532.Decoupling.planeChart ⁻¹' E):=R532.Decoupling.planeChart.measurable hE
  have hMap:ν (R532.Decoupling.planeChart ⁻¹' E)=μ E:=by
    unfold ν
    rw [Measure.map_apply R532.Decoupling.planeChart.symm.measurable hE']
    congr 1
  have hMass:∀s:Finset R532.Decoupling.TubeIndex,
    (∑i∈s.filter (fun i=>i∈S),D.p i)≤1/4:=fun s=>
      (d32_mass_budget T h hh hLp (by positivity [T.H_pos,show 0<K by linarith]) s).trans (by linarith)
  have hG:∀y:R532.Decoupling.Plane,∀r:ℝ,1≤r→ν (Metric.closedBall y r)≤2*ENNReal.ofReal r:=d32MeasureGrowth μ hMu
  have hUp:=hMain T.decouplingTree K hHK hH hL hRatio φ hf hDer hCurv
    (d32J T (K^2/T.H)) (d32Coef T h) S (d32Leaf T)
    (fun i hi j hj=>d32_group_property T _ i j hj) (fun i hi=>hi.2) hMass
    (fun i hi=>(d32_leaf_valid T i hi.1).1) (fun i hi=>(d32_leaf_valid T i hi.1).2)
    ν (G:=2) (by simp) hG
  have hs:=d32_data_series T h hh hLp φ hf Ω K R κ δ M N hN hM hH hHK hΩ
    (fun x hx j hj hj'=>hDer x hx j (hj'.trans (max_le_max_right N (by norm_num))))
  have hwp:∀i∈S,∀z,0≤D.w i z:=fun i hi z=>(R532.Decoupling.tubeWeight_pos
    (show 0<K^2/T.H by positivity [T.H_pos,show 0<K by linarith]) _ _ _ _).le
  have hwm:∀i∈S,Measurable (D.w i):=fun i hi=>(R532.Decoupling.tubeWeight_continuous
    (show 0<K^2/T.H by positivity [T.H_pos,show 0<K by linarith]) _ _ _).measurable
  have hCover':∀z∈R532.Decoupling.planeChart ⁻¹' E,∃r≤D.T.depth,∃k<D.T.nodeCount r,
      amp≤‖R532.Decoupling.infiniteTreeY D S r k z‖:=by
    intro z hz
    obtain ⟨r,hr,k,hk,hAmp⟩:=hCover (R532.Decoupling.planeChart z) hz
    exact ⟨r,hr,k,hk,by simpa only [MeasurableEquiv.symm_apply_apply] using hAmp⟩
  have hLow:=R532.Decoupling.actual_countable_tree_measure_lower D S
    (fun i hi=>hi.2.le) hwp hwm (fun k z=>(hs k z).1) (fun k z=>(hs k z).2)
    ν (R532.Decoupling.planeChart ⁻¹' E) hE' hAmp hCover'
  have hBoth:=hLow.trans hUp
  rw [hMap] at hBoth
  have hReal:=ENNReal.toReal_mono (by
    change B*ENNReal.ofReal ((T.H^(-1+δ))^2)*ENNReal.ofReal (C*K^δ)≠⊤
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · unfold B
        exact (R532.Decoupling.treeMeasureConstant_lt_top _ _ (by simp : (2:ℝ≥0∞)<⊤)).ne
      · exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top) hBoth
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hAmp _),Measure.real,
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg (T.H_pos.trans_le hHK).le _))] at hReal
  change amp^6*μ.real E≤B.toReal*(T.H^(-1+δ))^2*(C*K^δ) at hReal
  rw [←Real.rpow_mul_natCast T.H_pos.le,show (-1+δ)*((2:ℕ):ℝ)= -2+2*δ by push_cast;ring] at hReal
  nlinarith only [hReal]

end R532.CFJLZSelection
