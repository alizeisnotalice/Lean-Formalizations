module

public import R543.ActualCurveModel

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Uniform curve-group exponent chosen before any physical cutoff,
diameter, curve or partial measure. This is the precise analytic
receiver required for both image and parameter versions. -/
theorem actual_curve_model_uniform_moment (n m:ℕ)(hm:0< m)
    {βtan Cline αline ε:ℝ}(hβ:0< βtan)(hCline:0≤ Cline)(hαline:0< αline)(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∀P:CurveGroupModel (n+1) m βtan Cline αline,
      ∃K:ℝ,0≤ K ∧ ∀R≥ 1,ballFourierMoment (P.μ.map P.g) p R≤ K*R^ε :=by
  let η:=min ε (1/2)
  have hη:0< η:=lt_min hε (by norm_num)
  have hη1:η< 1:=(min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨h,hh,hAmbient⟩:=actual_euclidean_ANC_bounded_diameter_moment (by omega :0< n+1)
    51 (by norm_num) (productANCModulus (n+1) Cline αline) (productANCModulus_small (by omega) Cline αline hαline)
    (η/2) (by positivity)
  let a:=βtan/(n+1:ℝ)
  let B:=(n+1:ℝ)*(m:ℝ)
  let κ:=groupKappa η B 1 h
  let M:=groupCount (n+1) h a κ
  let p:=2*(n+1)*M
  have ha:0< a:=by unfold a;positivity
  have hB:0≤ B:=by unfold B;positivity
  have hM:0< M:=hh.trans_le (groupCount_ge _ _ _ _)
  refine ⟨p,by unfold p;positivity,⟨(n+1)*M,by unfold p;ring⟩,?_⟩
  intro P
  letI:=P.μFinite
  letI:=P.νProb
  let F (u:ℝ)(hu:u∈Ioo (0:ℝ) 1):ActualGroupAt (P.μ.map P.g) (n+1) u a B 1 (curveModelGroupC P) 1:=
    Classical.choose (curveModel_groups hm hβ.le hCline hαline P hu.1 hu.2)
  have hF (u:ℝ)(hu:u∈Ioo (0:ℝ) 1):
      ∀i,wideEuclideanANC ((F u hu).ν i) 51 P.r₀ (productANCModulus (n+1) Cline αline) ∧
        ∃z:EVec (n+1),∀ᵐx∂(F u hu).ν i,dist x z≤ 2*(n+1:ℝ)*P.R :=
    Classical.choose_spec (curveModel_groups hm hβ.le hCline hαline P hu.1 hu.2)
  let R₀:=⌈2*(n+1:ℝ)*P.R⌉₊
  obtain ⟨Q,hQ,hA⟩:=hAmbient P.r₀ P.r₀pos R₀
  have hMom:∀u(hu:u∈Ioo (0:ℝ) 1)(i:Fin (F u hu).n) R,1≤ R→ballFourierMoment ((F u hu).ν i) (2*h) R≤ Q*R^(η/2) :=by
    intro u hu i R hR
    letI:= (F u hu).prob i
    obtain ⟨hAnc,z,hSupp⟩:=hF u hu i
    exact hA _ (fun x _=>hAnc x) z (hSupp.mono fun x hx=>hx.trans (Nat.le_ceil _)) R hR
  have hμ:(P.μ.map P.g) univ≤ 1:=by rw [Measure.map_apply P.gMeas MeasurableSet.univ,preimage_univ];exact P.μMass
  obtain ⟨K,hK,hK'⟩:=actual_grouped_convolution_at_order (P.μ.map P.g) hμ (by omega :0< n+1)
    ha hB zero_le_one (le_max_left _ _) zero_lt_one zero_lt_one F hη hη1 hh hQ.le hMom
  refine ⟨K,hK,?_⟩
  intro R hR
  exact (hK' R hR).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _)) hK)

end
end R543.Actual
