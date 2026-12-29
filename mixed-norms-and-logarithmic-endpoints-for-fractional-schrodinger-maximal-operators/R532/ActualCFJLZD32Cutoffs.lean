module
public import R532.ActualCFJLZD32RawCrosswalk

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

theorem d32_comparable_mass (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R κ δ M:ℝ)(N:ℕ)(hM:0≤M)(hHK:T.H≤K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (hDer:∀x∈R532.Decoupling.phaseDomain,|iteratedDeriv 2 φ x|≤M)
    (r k:ℕ)(hr:r≤T.depth)(hk:k<T.nodeCount r)
    (hSeries:let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
      let S:=d32Set T h (K^2/T.H)
      ∀k z,Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0)):
    let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
    let S:=d32Set T h (K^2/T.H)
    R532.Decoupling.weightComparable (R532.Decoupling.infiniteTreeMass D S r k) (1+2*M)
      (deriv φ (T.center r k)) (T.scale r) T.H N ∧
    (∀z,0≤R532.Decoupling.infiniteTreeMass D S r k z) ∧
    Measurable (R532.Decoupling.infiniteTreeMass D S r k):=by
  dsimp only
  let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
  let W:=K^2/T.H
  let S:=d32Set T h W
  have hWH:T.H≤W:=by
    unfold W
    apply (le_div_iff₀ T.H_pos).mpr
    nlinarith only [pow_le_pow_left₀ T.H_pos.le hHK 2]
  have hw(i:R532.Decoupling.TubeIndex)(hi:i∈S):D.w i=R532.Decoupling.tubeWeight W
      (deriv φ (R532.Decoupling.literalTubeFreq T.decouplingTree i)) ((i.2:ℝ)*W) N:=rfl
  have hwM:∀i∈S,Measurable (D.w i):=fun i hi=>by rw [hw i hi];exact (R532.Decoupling.tubeWeight_continuous (T.H_pos.trans_le hWH) _ _ _).measurable
  refine ⟨?_,?_,R532.Decoupling.infiniteTreeMass_measurable D S hwM hSeries r k⟩
  · intro x y
    let C:ℝ:=(1+(1+2*M)*R532.Decoupling.shearDistance (deriv φ (T.center r k)) (T.scale r) (y-x)/T.H)^N
    have hFin (s:Finset R532.Decoupling.TubeIndex):
        (R532.Decoupling.partialTree D S s).mass r k y≤C*(R532.Decoupling.partialTree D S s).mass r k x:=by
      have hComp:=R532.Decoupling.treeMassWeight_comparable D.T (s.filter (fun i=>i∈S)) D.leaf D.p D.w D.Λ
        (Real.rpow_nonneg T.H_pos.le _) (fun i hi=>(Finset.mem_filter.mp hi).2.2.le)
        (by linarith:0≤1+2*M) (D.T.scale_pos r) D.T.H_pos (N:=N) (v:=deriv φ (T.center r k)) r k
      apply (hComp ?_).1 x y
      intro i hi
      have hi':i∈s.filter (fun i=>i∈S)∧D.leaf i∈D.T.block r k:=Finset.mem_filter.mp hi
      have hSi:i∈S:=(Finset.mem_filter.mp hi'.1).2
      rw [hw i hSi]
      apply R532.Decoupling.tubeWeight_comparable (T.scale_pos r) T.H_pos hWH (by linarith:1≤1+2*M)
      have hFreq:= (d32_leaf_valid T i hSi.1).2
      have hν:=D.T.interval_bound (d32_leaf_valid T i hSi.1).1 hFreq
      have hC:=D.T.center_bound hk
      change |T.center r k|≤2 at hC
      have hSlope:=R532.Decoupling.phase_slope_lipschitz (hf.of_le (by simp)) hDer
        (show T.center r k∈R532.Decoupling.phaseDomain from ⟨by linarith [(abs_le.mp hC).1],by linarith [(abs_le.mp hC).2]⟩)
        (show R532.Decoupling.literalTubeFreq T.decouplingTree i∈R532.Decoupling.phaseDomain from ⟨by linarith [(abs_le.mp hν).1],by linarith [(abs_le.mp hν).2]⟩)
      have hdist:=D.T.interval_center_dist (D.T.leaf_in_block_interval hr hi'.2 hFreq)
      calc
        _≤M*|R532.Decoupling.literalTubeFreq T.decouplingTree i-T.center r k|:=hSlope
        _≤M*(2/T.scale r):=mul_le_mul_of_nonneg_left hdist hM
        _≤_:=by rw [←mul_div_assoc];apply div_le_div_of_nonneg_right (by linarith) (T.scale_pos r).le
    have htX: Tendsto (fun s:Finset R532.Decoupling.TubeIndex=>(R532.Decoupling.partialTree D S s).mass r k x) atTop
      (𝓝 (R532.Decoupling.infiniteTreeMass D S r k x)):=(R532.Decoupling.infiniteTreeMassWeight_tendsto D S hSeries r k x).1
    have htY: Tendsto (fun s:Finset R532.Decoupling.TubeIndex=>(R532.Decoupling.partialTree D S s).mass r k y) atTop
      (𝓝 (R532.Decoupling.infiniteTreeMass D S r k y)):=(R532.Decoupling.infiniteTreeMassWeight_tendsto D S hSeries r k y).1
    exact le_of_tendsto_of_tendsto htY (tendsto_const_nhds.mul htX) (Eventually.of_forall hFin)
  · intro z
    have hPos (s:Finset R532.Decoupling.TubeIndex):0≤(R532.Decoupling.partialTree D S s).mass r k z:=by
      have H:=R532.Decoupling.treeMassWeight_bounds D.T (s.filter (fun i=>i∈S)) D.leaf D.p D.w D.Λ
        (Real.rpow_nonneg T.H_pos.le _) (fun i hi=>(Finset.mem_filter.mp hi).2.2.le)
        (fun i hi z=>by
          rw [hw i (Finset.mem_filter.mp hi).2]
          exact ⟨(R532.Decoupling.tubeWeight_pos (T.H_pos.trans_le hWH) _ _ _ _).le,
            R532.Decoupling.tubeWeight_le_one (T.H_pos.trans_le hWH) _ _ _ _⟩) r k z
      exact H.1.trans H.2.1
    exact ge_of_tendsto (R532.Decoupling.infiniteTreeMassWeight_tendsto D S hSeries r k z).1 (Eventually.of_forall hPos)

end R532.CFJLZSelection
