module
public import Gap.Recovery.Section10.ActualPhaseP32PrimitiveBound
public import Gap.Endpoint.GraphPhaseExterior
public import Gap.Recovery.ActualDefectProfiles
@[expose] public noncomputable section
namespace YauGap.Endpoint
open Set Filter MeasureTheory Geometry Heat Moving Selection Mixed Recovery
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {n:ℕ}

theorem bounded_round_profile_first_jet (hn:0<n)(u:RoundDomain n){B:ℝ}(hB:0≤B)
    (hu:∀ᵐx∂round n,|roundH2Value u x|≤B){q:ℝ→ℝ}(hq:ContDiff ℝ 2 q)
    {C:ℝ}(hC:0≤C)(hQ:∀v,|v|≤B→|q v|≤C):
    ∃ z:RoundDomain n,(∀ᵐ x∂round n,|roundH2Value z x|≤C)∧
      roundH2Value z=ᵐ[round n] weakProfile u q ∧
      roundH2Gradient z=ᵐ[round n] weakProfileGradient u q:=by
  let b:=fullBoundBump (B:=B+1) (by positivity)
  let f:ℝ→ℝ:=fun x=>b x*q x
  have hf:ContDiff ℝ 2 f:=b.contDiff.mul hq
  have hfc:HasCompactSupport f:=b.hasCompactSupport.mul_right
  obtain ⟨z,hz,hd,_⟩:=bounded_round_graph_profile hn u hB hu hf hfc
  have he (v:ℝ)(hv:|v|≤B): f v=q v ∧ deriv f v=deriv q v:=by
    have he:f=ᶠ[𝓝 v] q:=by
      have hv':|v|<B+1:=by linarith
      have hb:∀ᶠ y in 𝓝 v,|y|<B+1:= (isOpen_lt continuous_abs continuous_const).mem_nhds hv'
      filter_upwards [hb] with y hy
      unfold f b
      rw [fullBoundBump_one (by positivity) hy.le,one_mul]
    exact ⟨he.eq_of_nhds,he.deriv_eq⟩
  refine ⟨z,?_,?_,?_⟩
  · filter_upwards [hu,hz] with x hx hz
    rw [hz]
    change |f (roundH2Value u x)|≤C
    rw [(he _ hx).1]
    exact hQ _ hx
  · filter_upwards [hu,hz] with x hx hz
    exact hz.trans (he _ hx).1
  · filter_upwards [hu,hd] with x hx hd
    rw [hd]
    unfold weakProfileGradient
    rw [(he _ hx).2]

theorem phase_three_profile_exterior (hn:0<n)(u v w L:RoundDomain n)
    {B₁ B₂ B₃ E C₁ C₂ C₃:ℝ}(hB₁:0≤B₁)(hB₂:0≤B₂)(hB₃:0≤B₃)
    (hE:0≤E)(hC₁:0≤C₁)(hC₂:0≤C₂)(hC₃:0≤C₃)
    (hu:∀ᵐx∂round n,|roundH2Value u x|≤B₁)
    (hv:∀ᵐx∂round n,|roundH2Value v x|≤B₂)
    (hw:∀ᵐx∂round n,|roundH2Value w x|≤B₃)
    (hL:∀ᵐx∂round n,|roundH2Value L x|≤E)
    {χ Φ ζ:ℝ→ℝ}(hχ:ContDiff ℝ 2 χ)(hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ)
    (hχB:∀v,|v|≤B₁→|χ v|≤C₁)(hΦB:∀v,|v|≤B₂→|Φ v|≤C₂)(hζB:∀v,|v|≤B₃→|ζ v|≤C₃):
    ∃ (a:Form n)(da:Two n),
      (a=ᵐ[round n] fun x=>(weakProfile u χ x*weakProfile v Φ x*weakProfile w ζ x) • roundH2Gradient L x)∧
      (da=ᵐ[round n] fun x=>
        wedgeComponents ((weakProfile w ζ x) •
          ((weakProfile v Φ x) • weakProfileGradient u χ x +
            (weakProfile u χ x) • weakProfileGradient v Φ x)+
          (weakProfile u χ x*weakProfile v Φ x) • weakProfileGradient w ζ x) (roundH2Gradient L x))∧
      Exterior a da:=by
  obtain ⟨u',hU,hUv,hUd⟩:=bounded_round_profile_first_jet hn u hB₁ hu hχ hC₁ hχB
  obtain ⟨v',hV,hVv,hVd⟩:=bounded_round_profile_first_jet hn v hB₂ hv hΦ hC₂ hΦB
  obtain ⟨w',hW,hWv,hWd⟩:=bounded_round_profile_first_jet hn w hB₃ hw hζ hC₃ hζB
  obtain ⟨z,hz,hzd,_⟩:=bounded_round_graph_product hn u' v' hC₁ hC₂ hU hV
  have hZ:∀ᵐx∂round n,|roundH2Value z x|≤C₁*C₂:=by
    filter_upwards [hz,hU,hV] with x hx hu hv
    rw [hx,abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) hC₁
  obtain ⟨m,hm,hmd,_⟩:=bounded_round_graph_product hn z w' (mul_nonneg hC₁ hC₂) hC₃ hZ hW
  have hM:∀ᵐx∂round n,|roundH2Value m x|≤C₁*C₂*C₃:=by
    filter_upwards [hm,hZ,hW] with x hx hz hw
    rw [hx,abs_mul]
    exact mul_le_mul hz hw (abs_nonneg _) (mul_nonneg hC₁ hC₂)
  obtain ⟨a,da,ha,hda,hExt⟩:=bounded_round_graph_exterior_product hn m L
    (mul_nonneg (mul_nonneg hC₁ hC₂) hC₃) hE hM hL
  refine ⟨a,da,?_,?_,hExt⟩
  · filter_upwards [ha,hm,hz,hUv,hVv,hWv] with x ha hm hz hu hv hw
    rw [ha,hm,hz,hu,hv,hw]
  · filter_upwards [hda,hmd,hzd,hz,hUv,hUd,hVv,hVd,hWv,hWd] with x ha hm hzd hz hu hdu hv hdv hw hdw
    rw [ha,hm,hzd,hz,hu,hdu,hv,hdv,hw,hdw]
end YauGap.Endpoint
