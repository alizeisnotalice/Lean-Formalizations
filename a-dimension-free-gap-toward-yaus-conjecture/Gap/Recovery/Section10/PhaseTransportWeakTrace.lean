module
public import Gap.Recovery.Section10.PhaseTransportFixedEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem phase_weak_positive_trace_fixedSpace (hn:0<n)
    {W:Amb n→ℝ}(hW:Integrable W (round n))(hW₀:0≤ᵐ[round n] W)
    {U:Amb n→V}(hU:ContDiff ℝ ∞ U){l B:ℝ}(hl:0<l)(hB:0≤B)
    (hJ:∀ᵐ x ∂round n,positiveHeatPrimitive n l W x≤ENNReal.ofReal B):
    (∫x,W x*‖U x‖^2∂round n)≤B/(1-Real.exp (-1))*
      (∫x,l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x∂round n):=by
  let b:=stdOrthonormalBasis ℝ V
  let f:=fun i=>innerSL ℝ (b i) ∘ U
  have hf i:ContDiff ℝ ∞ (f i):=(innerSL ℝ (b i)).contDiff.comp hU
  have h:=Finset.sum_le_sum (s:= (Finset.univ:Finset (Fin (Module.finrank ℝ V)))) (fun i _=>
    round_positive_trace_integrable hn hW hW₀ (hf i) hl hB hJ)
  have hI₁(i:Fin (Module.finrank ℝ V)):Integrable (fun x=>W x*(f i x)^2) (round n):=by
    obtain ⟨M,hM⟩:=norm_ae_bounded_round (round_support n) ((hf i).continuous.pow 2).continuousOn
    exact hW.mul_bdd ((hf i).continuous.pow 2).aestronglyMeasurable hM
  have hI₂(i:Fin (Module.finrank ℝ V)):Integrable (fun x=>l⁻¹*(f i x)^2+‖gradS (f i) x‖^2) (round n):=
    round_integrable_of_continuous ((((hf i).continuous.pow 2).const_mul l⁻¹).add
      ((contDiff_gradS (hf i)).continuous.norm.pow 2))
  rw [←Finset.mul_sum,←integral_finsetSum _ (fun i _=>hI₁ i),←integral_finsetSum _ (fun i _=>hI₂ i)] at h
  have he₀(x:Amb n):(∑i,(f i x)^2)=‖U x‖^2:=by
    simpa only [f,Function.comp_apply,innerSL_apply_apply,Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (U x)
  have he₁(x:Amb n):(∑i,W x*(f i x)^2)=W x*‖U x‖^2:=by rw [←Finset.mul_sum,he₀]
  have he₂(x:Amb n):(∑i,(l⁻¹*(f i x)^2+‖gradS (f i) x‖^2))=
      l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x:=by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,he₀]
    exact congrArg (l⁻¹*‖U x‖^2+·) (fixedSpaceGradientEnergy_coordinates hU x)
  simp_rw [he₁,he₂] at h
  exact h
end YauGap.Recovery
