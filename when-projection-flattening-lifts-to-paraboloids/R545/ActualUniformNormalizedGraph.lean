module
public import R545.ActualNormalizedGraphSpanning
public import R545.ActualUniformMapMoment
public import R545.ActualUniformDirectional
public import R545.ActualBlockTransversality

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem actual_normalizedGraph_fderiv_lipschitz {d k:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ k g)(hk:2 ≤  k)
    {B:ℝ}(hB:0 ≤  B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤ B)
    (z x y:EVec d):
    ‖fderiv ℝ (normalizedGraph g z) y-fderiv ℝ (normalizedGraph g z) x‖≤ B*dist y x:=by
  let F:=normalizedGraph g z
  have hF:=normalizedGraph_contDiff g hg z
  have hD:Differentiable ℝ (fderiv ℝ F):=
    (hF.fderiv_right (m:=1) (by exact_mod_cast hk)).differentiable (by norm_num)
  apply (convex_univ :Convex ℝ (univ:Set (EVec d))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _=>(hD v).hasFDerivAt.hasFDerivWithinAt)
    (fun v _=>?_) (mem_univ x) (mem_univ y)
  have hEq : ‖fderiv ℝ (fderiv ℝ F) v‖=‖iteratedFDeriv ℝ 2 F v‖:=by
    rw[iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,norm_iteratedFDeriv_one]
  rw[hEq]
  exact (normalizedGraph_high_deriv_norm g hg z v 2 (by norm_num) hk).trans (hDer _)

theorem actual_normalizedGraph_fderiv_bound {d k:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ k g)(hk:2 ≤  k)
    {B:ℝ}(hB:0 ≤  B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤ B)(z x:EVec d)(hx:x∈unitCube):
    ‖fderiv ℝ (normalizedGraph g z) x‖≤1+B*Real.sqrt d:=by
  have h:=actual_normalizedGraph_fderiv_lipschitz g hg hk hB hDer z 0 x
  rw[dist_zero_right] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left (unitCube_norm_bound x hx) hB))
    (normalizedGraph_derivative_zero_bound g hg (by omega) z)) |>.trans_eq (add_comm _ _)

theorem actual_normalizedGraph_uniform_continuity {d k:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ k g)(hk:2 ≤  k)
    {B:ℝ}(hB:0 ≤  B)(hDer:∀j:ℕ,2 ≤  j → j ≤  k → ∀x,‖iteratedFDeriv ℝ j g x‖≤ B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g)):
    ∀ε>0,∃r > 0,∀z:EVec d,∀j:ℕ,0 <  j → j ≤  k → ∀x y:EVec d,dist y x <  r → 
      ‖iteratedFDeriv ℝ j (normalizedGraph g z) y-iteratedFDeriv ℝ j (normalizedGraph g z) x‖≤ε:=by
  intro ε hε
  obtain ⟨δ,hδ,H⟩:=Metric.uniformContinuous_iff.mp hTop ε hε
  let r:=min δ (ε/(1+B))
  have hr:0 <  r:=lt_min hδ (by positivity)
  refine ⟨r,hr,fun z j hj hjk x y hxy=>?_⟩
  by_cases h:j=k
  · subst j
    have hxy':dist (z+y) (z+x)<δ:=by simpa using hxy.trans_le (min_le_left δ _)
    exact (normalizedGraph_high_deriv_difference g hg z x y k hk le_rfl).trans
      (by simpa[dist_eq_norm] using (H hxy').le)
  · have hjk':j <  k:=lt_of_le_of_ne hjk h
    have hDist:dist y x ≤ ε/(1+B):=hxy.le.trans (min_le_right _ _)
    have hProd:= (mul_le_mul_of_nonneg_left hDist hB)
    have hProd':B*(ε/(1+B))≤ε:=by
      apply (mul_le_mul_iff_right₀ (show 0 < 1+B by positivity)).mp
      field_simp
      nlinarith
    exact (normalizedGraph_derivative_uniform_Lipschitz g hg hB hDer z j (by omega) hjk' x y).trans
      (hProd.trans hProd')

/-- Common Fourier moment across the entire normalized graph family
and all true compact unit-cube ANC input probabilities. -/
theorem actual_uniform_normalizedGraph_moment {d k:ℕ}(hd:0 <  d)(hk:2 ≤  k)
    (g:EVec d → ℝ)(hg:ContDiff ℝ k g)
    {B m:ℝ}(hB:0 ≤  B)(hm:0 <  m)
    (hDer:∀j:ℕ,2 ≤  j → j ≤  k → ∀x,‖iteratedFDeriv ℝ j g x‖≤ B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g))
    (hJet:uniformGraphJet (k:=k) g hd m)
    (c r₀:ℝ)(φ:ℝ → ℝ)(hr₀:0 <  r₀)(hφ:ancModulus φ){ε:ℝ}(hε:0 < ε):
    ∃p:ℕ,0 <  p∧Even p∧∃Q≥0,∀z:EVec d,∀ (μ:Measure (EVec d)) [IsProbabilityMeasure μ],
      μ (unitCube (d:=d))ᶜ=0 → supportedEuclideanANC μ c r₀ φ → 
      ∀R≥1,ballFourierMoment (μ.map (normalizedGraph g z)) p R ≤  Q*R^ε:=by
  obtain ⟨ell₀,ρ,C₀,hell₀,hρ,hC₀,hPert⟩:=actual_local_perturbation (d:=d) c φ hφ
  let ell:NNReal:=min ell₀ 1
  let C:=max 1 C₀
  let α:=mapSmallExponent ρ k
  let a:=α/(d+1:ℝ)
  have hell:0 <  ell:=lt_min hell₀ zero_lt_one
  have hell1:(ell:ℝ)≤1:=by exact_mod_cast min_le_right ell₀ (1:NNReal)
  have hC:1 ≤  C:=le_max_left _ _
  have hα:0 < α:=mapSmallExponent_pos hρ _
  have ha:0 <  a:=by dsimp[a];positivity
  obtain ⟨m',hm',hJ⟩:=actual_normalizedGraph_jet_lower g hg hd hk hB hm
    (hDer 2 (by norm_num) hk) hJet
  have hUni:=actual_normalizedGraph_uniform_continuity g hg hk hB hDer hTop
  obtain ⟨R',hR',hRtop⟩:=hUni ((ell:ℝ)*m') (by positivity)
  obtain ⟨Qdir,hQdir,hDirectional⟩:=actual_finite_map_directional_uniform (n:=d+1) hd hk hell hρ hC hr₀ hB hm' hR'
  let K:=unitCube (d:=d)
  let R₁:=1+Real.sqrt d
  let M₁:=1+B*Real.sqrt d
  let bad₁:ℝ:=((d+1)*d^(d+1):ℕ)*Qdir
  have hR₁:0 <  R₁:=by dsimp[R₁];positivity
  have hM₁:1 ≤  M₁:=by dsimp[M₁];exact le_add_of_nonneg_right (mul_nonneg hB (Real.sqrt_nonneg _))
  obtain ⟨p,hp,hpEven,hM⟩:=actual_uniform_compact_map_model_moment (b:=d) hd (by omega:0 <  d+1)
    hell hell1 hρ hC ha hε
  obtain ⟨Q,hQ,hMoment⟩:=hM (R₁:=R₁) (r₀:=r₀) (M₁:=M₁) (a₁:=1) (B₁:=B) (bad₁:=bad₁)
    hR₁ hr₀ hM₁ zero_lt_one hB
  refine ⟨p,hp,hpEven,Q,hQ,?_⟩
  intro z μ _ hFull hANC
  have hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ)(E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d)(r t:ℝ),0 <  r → r ≤  r₀ → 0 <  t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)):=by
    intro e he b E hE x r t hr hrr ht htl
    exact (hPert μ r₀ hANC e he b E (hE.weaken (min_le_left _ _)) x r t hr hrr ht htl).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))) _)
  let F:=normalizedGraph g z
  have hF:ContDiff ℝ k F:=normalizedGraph_contDiff g hg z
  let DF:=fderiv ℝ F
  have hDF:Continuous DF:=hF.continuous_fderiv (by exact_mod_cast (show k≠0 by omega))
  have hDer':∀x∈K,∀y∈ball x 1,HasFDerivAt F (DF y) y:=
    fun x hx y hy=>(hF.differentiable (by exact_mod_cast (show k≠0 by omega)) y).hasFDerivAt
  have hVar':∀x∈K,∀y∈ball x 1,‖DF y-DF x‖≤ B*dist y x:=
    fun x hx y hy=> actual_normalizedGraph_fderiv_lipschitz g hg hk hB (hDer 2 (by norm_num) hk) z x y
  have hM':∀x∈K,‖DF x‖≤ M₁:=
    fun x hx=> actual_normalizedGraph_fderiv_bound g hg hk hB (hDer 2 (by norm_num) hk) z x hx
  have hDir:=hDirectional μ hpert F K (unitCube_compact d) hFull hF
      (fun j hj hjk x hx y hy=> normalizedGraph_derivative_uniform_Lipschitz g hg hB hDer z j (by omega) hjk x y)
      (fun ε hε=> by
        obtain ⟨r,hr,H⟩:=hUni ε hε
        exact ⟨r,hr,fun j hj hjk x hx y hy=> H z j hj hjk x y hy⟩)
      (fun j hj hjk x hx y hy=> hRtop z j hj hjk x y hy)
      (fun x hx θ hθ=> hJ z x hx θ hθ)
  let D:EVec d → Fin d → EVec (d+1):=fun x i=> DF x (EuclideanSpace.basisFun (Fin d) ℝ i)
  have hDm(i:Fin d):Measurable (fun x=> D x i):=
    (ContinuousLinearMap.apply ℝ (EVec (d+1)) (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.measurable.comp hDF.measurable
  have hDs(θ:EVec (d+1))(hθ:‖θ‖=1)(v:ℝ)(hv:0 <  v)(hv1:v < 1):
      μ {x|∀i:Fin d,|⟪θ,D x i⟫|< v}≤ ENNReal.ofReal (Qdir*v^α):=hDir θ hθ v hv hv1
  have hBad (u:ℝ)(hu:0 <  u)(hu1:u < 1):((Measure.pi (fun _:Fin (d+1)=>μ)) (badSampleGroup DF u)).toReal ≤  bad₁*u^a:=by
    let s:=u^(1/(d+1:ℝ))
    have hs:0 <  s:=by dsimp[s];positivity
    have hs1:s < 1:=Real.rpow_lt_one hu.le hu1 (by positivity)
    have huS:s^(d+1)=u:=by
      rw[←Real.rpow_natCast,←Real.rpow_mul hu.le]
      rw[show (1/(d+1:ℝ))*((d+1:ℕ):ℝ)=1 by push_cast;field_simp,Real.rpow_one]
    have hh:=actual_rectangular_bad_mass hd μ D hDm hs (ENNReal.ofReal (Qdir*s^α))
      (fun θ hθ=> hDs θ hθ s hs hs1)
    have hSub:badSampleGroup (b:=d+1) DF u⊆
      {x|∀j:Fin (d+1) → Fin d,|(actualMinor (derivativeBlockMatrix D x) (fun k=>(k,j k))).det|< s^(d+1)}:=by
      intro x hx j;rw[huS];exact hx (fun k=>(k,j k))
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      ((measure_mono hSub).trans hh)).trans_eq ?_
    rw[ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]
    dsimp[bad₁,s,a]
    rw[←Real.rpow_mul hu.le,show (1/(d+1:ℝ))*α=α/(d+1:ℝ) by ring]
    ring
  let P:CompactMapGroupModel d (d+1) (d+1) ell ρ C a:=
    ⟨μ,inferInstance,F,hF.continuous.measurable,DF,hDF.measurable,K,unitCube_compact d,hFull,0,R₁,hR₁,
      (fun x hx=> by rw[mem_ball,dist_zero_right];exact (unitCube_norm_bound x hx).trans_lt (by dsimp[R₁];linarith)),
      r₀,hr₀,hpert,M₁,hM₁,1,zero_lt_one,B,hB,hM',hDer',hVar',bad₁,hBad⟩
  exact hMoment P rfl rfl rfl rfl rfl rfl

end
end R545.Actual
