module
public import Gap.Recovery.Section10.ActualPhaseBivectorConvergence
public import Gap.Recovery.RoundDensityMassApproximation
public import Gap.Recovery.AnnulusRootApproximation

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Interval

variable {n:ℕ}

set_option maxHeartbeats 1700000 in
/-- Actual weak physical M19 exterior-angle budget: remove smoothing
without requiring pointwise continuity of the weighted graph charge. -/
theorem actual_phase_weak_bivector_angle (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (h:SmoothPair ρ A)(D:RoundDensityBounds ρ)
    (hV:MemLp V 2 (round n))(hVm:Measurable V)
    {l M B:ℝ}(hl:0<l)(hM:0≤M)(hB:0≤B)
    (hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc 0 M)
    (hVJ:∀ᵐx∂round n,Endpoint.roundHeatPrimitive n l (ρ*V) x≤B):
    (∫ t in l/2..l,RoundNormal.angularIHat n hn ρ A t (V∘radial n) (V∘radial n))≤
      2*(∫ t in l/2..l,RoundNormal.angularI n hn ρ A t (V∘radial n) (V∘radial n))+
        4096*l*B*(∫x,V x∂weighted ρ):=by
  let μ:=round n
  obtain ⟨x₀,hx₀⟩:=(round_support n).exists
  have hUp:0<D.upper:=(D.lower_pos.trans_le (D.lower_le _ hx₀)).trans_le (D.le_upper _ hx₀)
  let t:=fun j:ℕ=>((j:ℝ)+1)⁻¹
  have ht (j:ℕ):0<t j:=by dsimp [t];positivity
  let W j:=regularizedCharge D (t j) V
  have hρB:∀ᵐx∂μ,|ρ x|≤D.upper:=(round_support n).mono fun x hx=>by
    rw [abs_of_nonneg ((h.2.2.2 x hx).1.le)];exact D.le_upper _ hx
  have hρV:MemLp (ρ*V) 2 μ:=memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable hV hρB
  have hV₀:0≤ᵐ[μ] V:=(round_support n).mono fun x hx=>(hVB x hx).1
  have hVb:∀ᵐx∂μ,|ρ x*V x|≤D.upper*M:=by
    filter_upwards [round_support n,hρB] with x hx hy
    rw [abs_mul,abs_of_nonneg (hVB x hx).1]
    exact mul_le_mul hy (hVB x hx).2 (hVB x hx).1 hUp.le
  have hWS (j:ℕ):ContDiff ℝ ∞ (W j):=regularizedCharge_smooth hn D h.1 (ht j) (hρV.integrable (by norm_num))
  have hWM:Tendsto (fun j=>∫x,(W j x-V x)^2∂μ) atTop (𝓝 0):=
    regularizedCharge_ltwo_convergence hn D h.1 hV hρV
  have hWL (j:ℕ):MemLp (W j) 2 μ:=memLp_roundSupport (round_support n) (hWS j).continuous
  have hWpos (j:ℕ)(x:Amb n)(hx:‖x‖=Real.sqrt n):0≤W j x:=regularizedCharge_nonneg hn D (ht _) hV₀ hx
  let M':=max M (D.upper*M/D.lower)
  have hM':0≤M':=hM.trans (le_max_left _ _)
  have hWb (j:ℕ)(x:Amb n)(hx:‖x‖=Real.sqrt n):|W j x|≤M':=
    (regularizedCharge_abs_le hn D (ht _) (mul_nonneg hUp.le hM) (hρV.integrable (by norm_num)) hVb hx).trans
      (le_max_right _ _)
  have hVB' (x:Amb n)(hx:‖x‖=Real.sqrt n):|V x|≤M':=
    (abs_of_nonneg (hVB x hx).1).le.trans ((hVB x hx).2.trans (le_max_left _ _))
  have hWJ (j:ℕ)(x:RoundSupport n):Endpoint.roundHeatPrimitive n l (ρ*W j) x.1≤B:=
    regularizedCharge_primitive hn D h.1 hl.le (ht _) (mul_nonneg hUp.le hM) hρV hVb hVJ x.2
  have hStep (j:ℕ): (∫t in l/2..l,RoundNormal.angularIHat n hn ρ A t (W j∘radial n) (W j∘radial n))≤
    2*(∫t in l/2..l,RoundNormal.angularI n hn ρ A t (W j∘radial n) (W j∘radial n))+
      4096*l*B*(∫x,W j x∂weighted ρ):=
    actual_annulus_angle_integrated hn h (hWS j) (hWpos j) hl hB (hWJ j)
  have hL:=round_bounded_lone_of_ltwo hWL hV hWM
  have hA:=weak_annulus_angle_convergence hn h hl hM' hWS hVm hWb hVB' hL
  have hAh:=weak_annulus_bivector_angle_convergence hn h hl hM' hWS hVm hWb hVB' hL
  have hMass:=weak_weighted_integral_convergence D hWL hV hWM
  exact le_of_tendsto_of_tendsto' hAh ((hA.const_mul 2).add (hMass.const_mul _)) hStep

end YauGap.Recovery
