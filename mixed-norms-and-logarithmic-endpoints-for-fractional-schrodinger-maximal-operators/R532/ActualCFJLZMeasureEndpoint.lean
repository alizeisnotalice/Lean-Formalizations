module
public import R532.ActualCFJLZMeasureFatou

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Actual original d=3/2 final analytic weighted measure bound:
all countably constructed Y_I simultaneously, with the literal Λ²
gain and true singular measure growth. -/
theorem actual_CFJLZ_d32_measure_bound (q Ω:LinePacket)
    (hq:HasCompactSupport (q:ℝ→ℂ))(hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    {ε κ M Nbound R c δ:ℝ}(hε:0<ε)(hκ:0<κ)(hM:0≤M)(hNb:0≤Nbound)(hR:0≤R)(hc:0<c)(hδ:0≤δ)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R){N:ℕ}(hN:1<N):
    ∃n:ℕ,8≤(2:ℝ)^n ∧ ∃C:ℝ,0≤C ∧
    ∀(T:CFJLZTree)(K:ℝ)(hHK:T.H≤K)(hH:8≤T.H)(hL:(T.branching:ℝ)=(2:ℝ)^n)
      (hRatio:K/T.H≤T.branching)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
      (hφ:∀x∈phaseDomain,∀j≤max 3 N,|iteratedDeriv j φ x|≤Nbound)
      (hcurv:∀x∈phaseDomain,c≤|iteratedDeriv 2 φ x|)
      (J:TubeIndex→Finset ℤ)(coef:TubeIndex→ℤ→ℂ)(S:Set TubeIndex)(leaf:TubeIndex→ℕ)
      (hgroup:∀i∈S,∀j∈J i,(i.2:ℝ)*(K^2/T.H)≤tubeTranslation T.H j ∧
        tubeTranslation T.H j≤((i.2:ℝ)+1)*(K^2/T.H))
      (hpos:∀i∈S,0<literalGroupMass T J coef i)
      (hmass:∀s:Finset TubeIndex,∑i∈s.filter (fun i=>i∈S),literalGroupMass T J coef i≤M)
      (hLeaf:∀i∈S,leaf i<T.nodeCount 0)
      (hFreq:∀i∈S,literalTubeFreq T i∈T.interval 0 (leaf i))
      (μ:Measure Plane)[IsFiniteMeasure μ]{G:ℝ≥0∞}(hG:G<⊤)
      (hμ:∀y:Plane,∀r:ℝ,1≤r→μ (Metric.closedBall y r)≤G*ENNReal.ofReal r),
    ∑r∈Finset.range (T.depth+1),∑k∈Finset.range (T.nodeCount r),
      (∫⁻z,sixthDensity (infiniteTreeY
        (literalTreeData T q Ω φ hf K R κ δ N (T.H_pos.trans_le hHK) hS hΩ J coef ∅ leaf) S r k) z ∂μ)≤
      treeMeasureConstant (treeGlobalBandRadius Nbound R) (treeGlobalBandRadius_pos hNb hR) G*
      ENNReal.ofReal ((T.H^(-1+δ))^2)*ENNReal.ofReal (C*K^ε):=by
  obtain ⟨n,hn,C,hC,hfinite⟩:=actual_CFJLZ_lemma27_grouped_finite q Ω hq hS hε hκ hM hNb hR hc hδ hΩ hN
  obtain ⟨Cp,hCp,hpacket⟩:=actualGroupedPhysical_decay q Ω hq hS hNb N
  refine ⟨n,hn,C,hC,?_⟩
  intro T K hHK hH hL hRatio φ hf hφ hcurv J coef S leaf hgroup hpos hmass hLeaf hFreq μ inst G hG hμ
  let D:=literalTreeData T q Ω φ hf K R κ δ N (T.H_pos.trans_le hHK) hS hΩ J coef ∅ leaf
  let W:=K^2/T.H
  have hW:0<W:=div_pos (sq_pos_of_pos (T.H_pos.trans_le hHK)) T.H_pos
  have hw (i:TubeIndex)(hi:i∈S):D.w i=tubeWeight W (D.slope (literalTubeFreq T i)) ((i.2:ℝ)*W) N:=rfl
  have hF:∀i∈S,∀z,‖D.F i z‖≤Cp*Real.sqrt (W*D.p i)/T.H*leafTimeDecay K z*D.w i z:=by
    intro i hi z
    have hν:=T.interval_bound (hLeaf i hi) (hFreq i hi)
    have hder:∀x∈phaseDomain,∀j:ℕ,2≤j→j≤max 2 N→|iteratedDeriv j φ x|≤Nbound:=
      fun x hx j hj hj' => hφ x hx j (hj'.trans (max_le_max_right N (by norm_num)))
    have hJ:∀j∈J i,(i.2:ℝ)*W≤tubeTranslation T.H j ∧
        tubeTranslation T.H j≤(i.2:ℝ)*W+W:=by
      intro j hj
      obtain ⟨ha,hb⟩:=hgroup i hi j hj
      exact ⟨ha,by dsimp [W]; linarith [hb]⟩
    exact hpacket φ hf (literalTubeFreq T i) T.H K W ((i.2:ℝ)*W) R hH hHK rfl hν hder hΩ (J i) (coef i) hJ z
  have hseries:=actual_tree_leaf_series D S (literalTubeFreq T) Prod.fst Prod.snd
    hW T.H_pos hCp hM hN rfl (fun i hi=>(hpos i hi).le) hmass (fun i hi=>rfl) hFreq hw
    (fun i hi j hj=>literalTubeFreq_pair_inj T i j) hF
  let PP (s:Finset TubeIndex):CFJLZPhysicalData (partialTree D S s) φ K M Nbound R N:={
    freq:=literalTubeFreq T
    intercept:=Prod.snd
    W:=W
    hH:=hH
    hHK:=hHK
    hW:=rfl
    hΛ:=Real.rpow_pos_of_pos T.H_pos _
    hκ:=hκ
    hp:=fun i hi=>hpos i (Finset.mem_filter.mp hi).2
    hmass:=hmass s
    hfreq:=fun i hi=>hFreq i (Finset.mem_filter.mp hi).2
    hleaf:=fun i hi=>hLeaf i (Finset.mem_filter.mp hi).2
    hslope:=rfl
    hw:=fun i hi=>by
      change D.w i=tubeWeight W (deriv φ (literalTubeFreq T i)) (W*(i.2:ℝ)) N
      rw [hw i (Finset.mem_filter.mp hi).2,mul_comm W]
      rfl
    hf:=hf
    hφ:=hφ
    hR:=hR
    hcap:=fun r hr=>by
      change T.H^(-3:ℝ)≤T.H^(-1+δ)*T.scale r^(-1/2:ℝ)
      rw [show (-1/2:ℝ)=-(1/2) by ring]
      exact literal_cap_lower (by linarith) (T.scale_pos r) (T.scale_le_H r) hδ le_rfl
    hF:=fun i hi=>actualGroupedPhysical_support q Ω φ hf (literalTubeFreq T i) T.H K R
      T.H_pos (T.H_pos.trans_le hHK) hS hΩ (J i) (coef i)
  }
  apply actual_countable_tree_measure_fatou D S φ K M Nbound R N hNb hR PP
    (fun i hi=>(hpos i hi).le)
    (fun i hi z=>by rw [hw i hi]; exact (tubeWeight_pos hW _ _ _ _).le)
    (fun i hi=>by rw [hw i hi]; exact (tubeWeight_continuous hW _ _ _).measurable)
    (fun k z=>(hseries k z).1) (fun k z=>(hseries k z).2) μ hG hμ
  intro s
  exact hfinite T K hHK hH hL hRatio φ hf hφ hcurv J coef (s.filter (fun i=>i∈S)) leaf
    (fun i hi=>hgroup i (Finset.mem_filter.mp hi).2) (fun i hi=>hpos i (Finset.mem_filter.mp hi).2)
    (hmass s) (fun i hi=>hLeaf i (Finset.mem_filter.mp hi).2) (fun i hi=>hFreq i (Finset.mem_filter.mp hi).2)

end
end R532.Decoupling
