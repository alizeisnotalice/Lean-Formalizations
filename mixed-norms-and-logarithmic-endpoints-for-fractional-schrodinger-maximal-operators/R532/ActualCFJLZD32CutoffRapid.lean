module
public import R532.ActualCFJLZD32Cutoffs

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

theorem d32_cutoff_rapid (κ δ M B:ℝ)(N:ℕ)(hκ:0<κ)(hM:0≤M)(hB:0≤B)(hN:0<N):
    ∃H₀ C:ℝ,1<H₀∧0≤C∧∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R:ℝ)(hH:H₀≤T.H)(hHK:T.H≤K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (hDer:∀x∈R532.Decoupling.phaseDomain,|iteratedDeriv 2 φ x|≤M)
    (r k:ℕ)(hr:r≤T.depth)(hk:k<T.nodeCount r)
    (hSeries:let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
      let S:=d32Set T h (K^2/T.H)
      ∀k z,Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0)),
    let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
    let S:=d32Set T h (K^2/T.H)
    ∀z:R532.Decoupling.Plane,
      ‖R532.Decoupling.infiniteTreeχ D S r k z‖≤1∧‖1-R532.Decoupling.infiniteTreeχ D S r k z‖≤1∧
      (D.cap r≤R532.Decoupling.infiniteTreeMass D S r k z→‖R532.Decoupling.infiniteTreeχ D S r k z‖≤C*T.H^(-B))∧
      (R532.Decoupling.infiniteTreeMass D S r k z≤T.H^(-κ)*D.cap r→‖1-R532.Decoupling.infiniteTreeχ D S r k z‖≤C*T.H^(-B)):=by
  obtain ⟨H₀,C,hH₀,hC,hRapid⟩:=R532.Decoupling.massCutoff_rapid (C:=1+2*M) (by linarith) hκ hB hN
  refine ⟨H₀,C,hH₀,hC,?_⟩
  intro T h φ hf Ω K R hH hHK hΩ hDer r k hr hk hSeries
  dsimp only
  let D:=d32Data T h φ hf Ω K R κ δ N (T.H_pos.trans_le hHK) hΩ
  let S:=d32Set T h (K^2/T.H)
  obtain ⟨hComp,hPos,hMeas⟩:=d32_comparable_mass T h φ hf Ω K R κ δ M N hM hHK hΩ hDer r k hr hk hSeries
  let P:=R532.Decoupling.infiniteTreeMass D S r k
  let v:=deriv φ (T.center r k)
  let A:=T.scale r
  let H:=T.H
  let E:=R532.Decoupling.lowMassRegion P H κ (D.cap r)
  have hA:0<A:=T.scale_pos r
  have hCap:0<D.cap r:=R532.Decoupling.treeCap_pos _ (Real.rpow_pos_of_pos T.H_pos _) _
  have hE:MeasurableSet E:=R532.Decoupling.lowMassRegion_measurable hMeas _ _ _
  intro z
  have hχ:R532.Decoupling.infiniteTreeχ D S r k z=R532.Decoupling.actualCutoff v A hA E z:=rfl
  refine ⟨?_,?_,?_⟩
  · rw [hχ]
    exact R532.Decoupling.actualCutoff_norm_le_one v A hA E z
  · rw [hχ,←R532.Decoupling.actualCutoff_compl v A hA hE z]
    exact R532.Decoupling.actualCutoff_norm_le_one v A hA Eᶜ z
  · exact hRapid P v A H (D.cap r) hA hH (T.scale_le_H _) hCap hMeas hPos hComp z

end R532.CFJLZSelection
