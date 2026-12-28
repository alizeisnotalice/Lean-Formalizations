module
public import R545.ActualCompactMapMoment
public import R545.ActualBlockTransversality

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

/-- Physical C^k maps on an open neighborhood of the actual support.
The moment order is chosen before the support, map and derivative data.
The ordered standard-coordinate partials encode the positive finite jets. -/
theorem actual_compact_finite_map {d n k:ℕ}(hd:0 < d) (hk:2 ≤ k)
    (c:ℝ) (φ:ℝ → ℝ) (hmod:ancModulus φ){ε:ℝ}(hε:0 < ε):
    ∃p:ℕ,0 < p∧Even p∧∀(μ:Measure (EVec d))[IsProbabilityMeasure μ],∀(r₀:ℝ),0 < r₀ → 
      supportedEuclideanANC μ c r₀ φ → ∀(F:EVec d → EVec (n+1)) (K U:Set (EVec d)),
        IsCompact K → μ Kᶜ=0 → IsOpen U → K⊆U → ContDiffOn ℝ k F U → 
        finiteJetSpanning (k:=k) F hd K → 
        ∃Q:ℝ,0 ≤ Q∧∀R≥1,ballFourierMoment (μ.map F) p R ≤ Q*R^ε:=by
  obtain ⟨ell₀,ρ,C₀,hell₀,hρ,hC₀,hPert⟩:=actual_local_perturbation (d:=d) c φ hmod
  let ell:NNReal:=min ell₀ 1
  let C:ℝ:=max 1 C₀
  let α:=mapSmallExponent ρ k
  let a:=α/(n+1:ℝ)
  have hell:0 < ell:=lt_min hell₀ zero_lt_one
  have hell1:(ell:ℝ) ≤ 1:=by exact_mod_cast min_le_right ell₀ (1:NNReal)
  have hC:1 ≤ C:=le_max_left _ _
  have hα:0 < α:=mapSmallExponent_pos hρ _
  have ha:0 < a:=by dsimp[a];positivity
  obtain ⟨p,hp,hpEven,hMoment⟩:=actual_compact_map_model_moment (b:=n) hd (by omega :0 < n+1)
    hell hell1 hρ hC ha hε
  refine ⟨p,hp,hpEven,?_⟩
  intro μ _ r₀ hr₀ hANC F K U hK hFull hU hKU hF hSpan
  have hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d) (r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)):=by
    intro e he b E hE z r t hr hr₀ ht htl
    exact (hPert μ r₀ hANC e he b E (hE.weaken (min_le_left _ _)) z r t hr hr₀ ht htl).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))) _)
  have hKn:K.Nonempty:=by
    by_contra! h
    rw[h,compl_empty,measure_univ] at hFull
    exact one_ne_zero hFull
  obtain ⟨m,hm,hJet⟩:=actual_compact_jet_lower F hd (by omega :0 < n+1) (by omega:0 < k) K U hK hKn hU hKU hF hSpan
  obtain ⟨Qdir,hQdir,hDir⟩:=actual_finite_map_directional hd hk μ hell hρ hC hr₀ hpert
    F K U hK hU hKU hFull hF hm hJet
  let F':EVec d → EVec (n+1):=U.indicator F
  let DF:EVec d → EVec d→L[ℝ]EVec (n+1):=U.indicator (fun x=>fderiv ℝ F x)
  have hFm:Measurable F':=by
    unfold F'
    exact hF.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hDFcont:ContinuousOn (fun x=>fderiv ℝ F x) U:=hF.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast (show 1 ≤ k by omega))
  have hDFm:Measurable DF:=by
    unfold DF
    exact hDFcont.measurable_piecewise continuousOn_const hU.measurableSet
  have hDFeq (x:EVec d) (hx:x∈U):DF x=fderiv ℝ F x:=indicator_of_mem hx _
  have hFMap:μ.map F'=μ.map F:=Measure.map_congr (by
    filter_upwards[(show ∀ᵐx∂μ,x∈K from ae_iff.mpr hFull)] with x hx
    exact indicator_of_mem (hKU hx) _)
  have hC2:ContDiffOn ℝ 2 F U:=hF.of_le (by exact_mod_cast hk)
  obtain ⟨a₀,ha₀,B,hB,hBall,hDer,hUni,hVar⟩:=actual_vector_jet_data F (fun _=>0) K U hK hU hKU 1 hC2
  obtain ⟨M₀,hM₀⟩:=hK.exists_bound_of_continuousOn (hDFcont.mono hKU)
  let M:=max 1 M₀
  have hM:∀x∈K,‖DF x‖ ≤ M:=by
    intro x hx;rw[hDFeq x (hKU hx)];exact (hM₀ x hx).trans (le_max_right _ _)
  have hDer':∀x∈K,∀y∈ball x a₀,HasFDerivAt F' (DF y) y:=by
    intro x hx y hy
    have hyU:=hBall x hx hy
    rw[hDFeq y hyU]
    have hh:=hDer 0 (by norm_num) y hyU
    change HasFDerivAt F (fderiv ℝ F y) y at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards[hU.mem_nhds hyU] with z hz
    exact indicator_of_mem hz _
  have hVar':∀x∈K,∀y∈ball x a₀,‖DF y-DF x‖ ≤ B*dist y x:=by
    intro x hx y hy
    rw[hDFeq y (hBall x hx hy),hDFeq x (hKU hx)]
    exact hVar 0 (by norm_num) x hx y hy
  let D:EVec d → Fin d → EVec (n+1):=fun x i=>DF x (EuclideanSpace.basisFun (Fin d) ℝ i)
  have hDm (i:Fin d):Measurable (fun x=>D x i):=(ContinuousLinearMap.apply ℝ (EVec (n+1)) (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.measurable.comp hDFm
  have hDs (θ:EVec (n+1)) (hθ:‖θ‖=1) (v:ℝ) (hv:0 < v) (hv1:v < 1):
      μ {x|∀i:Fin d,|⟪θ,D x i⟫| < v} ≤ ENNReal.ofReal (Qdir*v^α):=by
    have hh:μ {x|∀i:Fin d,|⟪θ,D x i⟫| < v}=μ {x|∀i:Fin d,|⟪θ,firstCoordinateJet F i x⟫| < v}:=by
      apply measure_congr
      filter_upwards[(show ∀ᵐx∂μ,x∈K from ae_iff.mpr hFull)] with x hx
      simp[D,firstCoordinateJet,hDFeq x (hKU hx)]
    rw[hh];exact hDir θ hθ v hv hv1
  let Cbad:ℝ:=((n+1)*d^(n+1):ℕ)*Qdir
  have hBad (u:ℝ) (hu:0 < u) (hu1:u < 1):((Measure.pi (fun _:Fin (n+1)=>μ)) (badSampleGroup DF u)).toReal ≤ Cbad*u^a:=by
    let s:=u^(1/(n+1:ℝ))
    have hs:0 < s:=by dsimp[s];positivity
    have hs1:s < 1:=Real.rpow_lt_one hu.le hu1 (by positivity)
    have huS:s^(n+1)=u:=by
      rw[←Real.rpow_natCast,←Real.rpow_mul hu.le]
      rw[show (1/(n+1:ℝ))*((n+1:ℕ):ℝ)=1 by push_cast;field_simp,Real.rpow_one]
    have hh:=actual_rectangular_bad_mass hd μ D hDm hs (ENNReal.ofReal (Qdir*s^α))
      (fun θ hθ=>hDs θ hθ s hs hs1)
    have hSub:badSampleGroup (b:=n+1) DF u⊆
      {x|∀j:Fin (n+1) → Fin d,|(actualMinor (derivativeBlockMatrix D x) (fun k=>(k,j k))).det| < s^(n+1)}:=by
      intro x hx j
      rw[huS]
      exact hx (fun k=>(k,j k))
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) ((measure_mono hSub).trans hh)).trans_eq ?_
    rw[ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]
    dsimp[Cbad,s,a]
    rw[←Real.rpow_mul hu.le]
    push_cast
    ring
  obtain ⟨R,hR,hRbound⟩:=hK.isBounded.subset_ball_lt 0 (0:EVec d)
  let P:CompactMapGroupModel d (n+1) (n+1) ell ρ C a:=
    ⟨μ,inferInstance,F',hFm,DF,hDFm,K,hK,hFull,0,R,hR,hRbound,r₀,hr₀,hpert,
      M,le_max_left _ _,a₀,ha₀,B,hB,hM,hDer',hVar',Cbad,hBad⟩
  obtain ⟨Q,hQ,hQm⟩:=hMoment P
  refine ⟨Q,hQ,fun T hT=>?_⟩
  rw[←hFMap]
  exact hQm T hT

end
end R545.Actual
