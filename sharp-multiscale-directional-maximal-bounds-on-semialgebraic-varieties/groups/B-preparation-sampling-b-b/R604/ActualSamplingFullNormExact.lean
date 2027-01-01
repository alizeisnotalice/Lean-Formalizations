module
public import R604.ActualSamplingGeometryAE
public import R604.ActualGroupImage
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 3000000

/-- Sampling estimate with the true finite comparison operators, not
an a priori numerical proxy. Every nonempty observed group is exactly
the maximal operator on an image of its own base labels. -/
theorem actual_sampling_full_norm_exact {m n s:ℕ}(b:Fin s→ℕ)(Q:ℕ[X]):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E r:ℕ}{α:Type*}[Finite α]
      (P:SamplingPreparedCell m (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (f:AmbientL2 (n+1))(hf:f≠0),
      letI:=Fintype.ofFinite α
      ∃F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s (s*(n+1)) 1 α P.original,
      ∃g:(Fin r→Ambient (n+1))→α→SamplingGroupLabel m (n+1) s,
        (∀R,(F R).B=samplingAnalyticBudget m (n+1) s b Q E)∧
        (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        (∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),
          (Finset.univ.image (g R)).card≤(samplingGroupCountPoly m (n+1) s b).eval E*(r+1)∧
          ∀B∈Finset.univ.image (g R),∃S:Set (Ambient m),∃W:Ambient m→Fin (s*(n+1))→Ambient (n+1),
            GroupCarrier ((samplingGroupComplexityPoly m (n+1) s b).eval E) m S W∧
            (↑((comparisonGroup (g R) Finset.univ B).image P.y):Set (Ambient m))⊆S∧
            groupMaximal (comparisonGroup (g R) Finset.univ B) (F R).w=
              groupMaximal ((comparisonGroup (g R) Finset.univ B).image P.y) W)∧
        (∫⁻x,(smoothGroupMaxRat Finset.univ P.original f x)^2∂volume)/ENNReal.ofReal ‖f‖^2≤
          C*((E+1:ℕ):ℝ≥0∞)^M*(
          (∫⁻ R:Fin r→Ambient (n+1),∑a∈Finset.univ.image (g R),
            (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) Finset.univ a) (F R).w))^2
            ∂Measure.pi (fun _=>actualSpectralProbability f))+
          (Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹):=by
  obtain ⟨N,C,hC,H⟩:=actual_sampling_norm_expectation n s (s*(n+1)) 1
  let p:=samplingAnalyticPoly m (n+1) s b Q
  let c:=samplingAnalyticConstant m (n+1) s b
  let C' := C*(ENNReal.ofReal c*((p.eval 1:ℕ):ℝ≥0∞))^N
  refine ⟨p.natDegree*N,C',by unfold C';finiteness,?_⟩
  intro E r α _ P hb hQ f hf
  letI:=Fintype.ofFinite α
  obtain ⟨F,g,J,hFB,hBad,hGeo⟩:=actual_sampling_geometry_ae (r:=r) P Q hQ f hf
  have H':=H Finset.univ P.a P.c P.t P.D (fun z _=>P.hac z) (fun z _=>P.ht z)
    f hf (samplingAnalyticBudget m (n+1) s P.b Q E) (samplingAnalyticBudget_ge_one m (n+1) s E P.b Q)
    F g (Filter.Eventually.of_forall (fun R=>(hFB R).le)) (Filter.Eventually.of_forall (fun R z _=>hBad R z))
  refine ⟨F,g,fun R=>by rw [←hb];exact hFB R,hBad,?_,?_⟩
  · filter_upwards [hGeo] with R hR
    have hSub:Finset.univ.image (g R)⊆J R:=by intro a ha;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp ha;exact hR.2.1 z
    refine ⟨(Finset.card_le_card hSub).trans (by rw [←hb];exact hR.1),?_⟩
    intro B hB
    obtain ⟨S,W,hC,hSame⟩:=hR.2.2 B (hSub hB)
    have hEq:∀z∈comparisonGroup (g R) Finset.univ B,W (P.y z)=(F R).w z:=
      fun z hz=>(hSame z (Finset.mem_filter.mp hz).2).2
    refine ⟨S,W,by rw [←hb];exact hC,?_,actual_group_image_eq _ _ _ _ hEq⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact (hSame z (Finset.mem_filter.mp hz).2).1
  · have hp:=actual_nat_polynomial_power_bound p E
    have hc:0≤c:=(le_trans zero_le_one (samplingAnalyticConstant_ge_one _ _ _ _))
    have hB:ENNReal.ofReal (samplingAnalyticBudget m (n+1) s P.b Q E)≤
      (ENNReal.ofReal c*((p.eval 1:ℕ):ℝ≥0∞))*((E+1:ℕ):ℝ≥0∞)^p.natDegree:=by
      rw [hb]
      change ENNReal.ofReal (c*(p.eval E:ℕ))≤_
      rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_natCast]
      have hp' : ((p.eval E:ℕ):ℝ≥0∞)≤((p.eval 1:ℕ):ℝ≥0∞)*((E+1:ℕ):ℝ≥0∞)^p.natDegree := by exact_mod_cast hp
      exact (mul_le_mul' (le_refl (ENNReal.ofReal c)) hp').trans_eq (by ring)
    have hBC:C*(ENNReal.ofReal (samplingAnalyticBudget m (n+1) s P.b Q E))^N≤
      C'*((E+1:ℕ):ℝ≥0∞)^(p.natDegree*N):=by
      apply (mul_le_mul' le_rfl (pow_le_pow_left' hB N)).trans_eq
      rw [mul_pow, pow_mul]
      unfold C'
      ring
    have hf₀:ENNReal.ofReal ‖f‖^2≠0:=pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hf)).ne'
    have hf₁:ENNReal.ofReal ‖f‖^2≠⊤:=by finiteness
    apply (ENNReal.div_le_iff_le_mul (Or.inl hf₀) (Or.inl hf₁)).2
    exact H'.trans (by rw [Finset.card_univ];exact mul_le_mul' (mul_le_mul' hBC le_rfl) le_rfl)

end
end R604
