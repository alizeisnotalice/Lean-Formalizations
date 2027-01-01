module
public import R604.ActualHigherDimensionalDescent
public import R604.ActualSamplingGeometryAE
public import R604.ActualGroupDimensionOne

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual higher-dimensional sampling descent on a genuinely prepared
cell. The only norm input is the lower-dimensional induction estimate
on the real comparison carriers; no fresh sample or group geometry
is assumed. -/
theorem actual_prepared_higherDimensional_smooth (n s m:ℕ)(hm:2≤m):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell m (n+1) s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1))(hf:f≠0)
      (L:ℝ≥0∞)
      (hInd:∀(T:Finset (Ambient m)){S:Set (Ambient m)}{W:Ambient m→Fin (s*(n+1))→Ambient (n+1)},
        GroupCarrier ((samplingGroupComplexityPoly m (n+1) s P.b).eval E) m S W→
        (∀z∈T,z∈S)→
        (∫⁻x,(groupMaximal T W f x)^2∂volume)≤
          L*(T.card:ℝ≥0∞)^(((m:ℝ)-1)/(m:ℝ))*ENNReal.ofReal ‖f‖^2),
      (∫⁻x,(smoothGroupMaxRat Finset.univ P.original f x)^2∂volume)≤
        C*(ENNReal.ofReal (samplingAnalyticBudget m (n+1) s P.b Q E))^M*
          (3*L*(((samplingGroupCountPoly m (n+1) s P.b).eval E:ℕ):ℝ≥0∞)^(1-((m:ℝ)-1)/(m:ℝ))+2)*
          (Fintype.card α:ℝ≥0∞)^((m:ℝ)/(m+1:ℕ))*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_higherDimensional_descent n s (s*(n+1)) 1
  refine ⟨M,C,hC,?_⟩
  intro E α _ P Q hQ hN f hf L hInd
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let A:ℝ≥0∞:=((samplingGroupCountPoly m (n+1) s P.b).eval E:ℕ)
  let B:=samplingAnalyticBudget m (n+1) s P.b Q E
  let U:ℝ≥0∞:=ENNReal.ofReal ‖f‖^2
  have hU:U≠⊤:=by dsimp [U];finiteness
  let k:=m+1
  have hk:3≤k:=by omega
  have hPower:((k:ℝ)-2)/((k:ℝ)-1)=((m:ℝ)-1)/(m:ℝ):=by
    dsimp [k]
    push_cast
    rw [show (m:ℝ)+1-2=(m:ℝ)-1 by ring,show (m:ℝ)+1-1=(m:ℝ) by ring]
  have hPower':((k:ℝ)-1)/(k:ℝ)=(m:ℝ)/(m+1:ℕ):=by dsimp [k];push_cast;ring_nf
  have hGeom:∀r:ℕ,0<r→∃(F:ActualComparisonFamily (n+1) s (s*(n+1)) 1 α P.original)(g:α→SamplingGroupLabel m (n+1) s),
       F.B≤B∧(((Finset.univ:Finset α).image g).card:ℝ≥0∞)≤A*((r+1:ℕ):ℝ≥0∞)∧
       (∀a∈(Finset.univ:Finset α).image g,(∫⁻x,(groupMaximal (comparisonGroup g Finset.univ a) F.w f x)^2∂volume)≤
          L*((comparisonGroup g Finset.univ a).card:ℝ≥0∞)^(((k:ℝ)-2)/((k:ℝ)-1))*U)∧
       (∑z:α,ENNReal.ofReal ‖F.proj z f‖^2)≤2*(Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹*U:=by
    intro r hr
    obtain ⟨F,g,J,hFB,hBad,hGeo⟩:=actual_sampling_geometry_ae (r:=r) P Q hQ f hf
    let ν:=Measure.pi (fun _:Fin r=>μ)
    let mass:=fun R:Fin r→Ambient (n+1)=>∑z:α,μ (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    let a₀:ℝ≥0∞:=(Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹
    have hI:(∫⁻R,mass R∂ν)≤a₀:=by
      have H:=actualSampling_total_bad_mass (r:=r) (Finset.univ:Finset α) P.a P.c P.t P.D
        (fun z _=>P.hac z) (fun z _=>P.ht z) μ
      simpa [mass,a₀] using H
    have hEx:∃R,((J R).card≤(samplingGroupCountPoly m (n+1) s P.b).eval E*(r+1)∧
        (∀z,g R z∈J R)∧∀a∈J R,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*(n+1))→Ambient (n+1),
          GroupCarrier ((samplingGroupComplexityPoly m (n+1) s P.b).eval E) m S W∧
          ∀z,g R z=a→P.y z∈S∧W (P.y z)=(F R).w z)∧mass R≤2*a₀:=by
      by_contra hNo
      have hLow:∀ᵐR∂ν,2*a₀≤mass R:=by
        filter_upwards [hGeo] with R hR
        exact le_of_not_ge (fun h=>hNo ⟨R,hR,h⟩)
      have hC:(∫⁻R,2*a₀∂ν)=2*a₀:=by simp [ν]
      have hA:0<a₀:=by
        unfold a₀
        exact ENNReal.mul_pos (by exact_mod_cast (show Fintype.card α≠0 by omega)) (by simp)
      have hAfin:a₀≠⊤:=by dsimp [a₀];finiteness
      have hlt:a₀<2*a₀:=by
        calc
          a₀=1*a₀:=(one_mul _).symm
          _<2*a₀:=by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hA.ne' hAfin (show (1:ℝ≥0∞)<2 by norm_num)
      exact hlt.not_ge (hC.symm.trans_le ((lintegral_mono_ae hLow).trans hI))
    obtain ⟨R,⟨hCount,hMaps,hG⟩,hMass⟩:=hEx
    have hSub:(Finset.univ:Finset α).image (g R)⊆J R:=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
      exact hMaps z
    refine ⟨F R,g R,(hFB R).le,?_,?_,?_⟩
    · unfold A
      exact_mod_cast ((Finset.card_le_card hSub).trans hCount)
    · intro a ha
      obtain ⟨S,W,hC,hW⟩:=hG a (hSub ha)
      let T:=comparisonGroup (g R) Finset.univ a
      let T':=T.image P.y
      have hEq:groupMaximal T (F R).w=groupMaximal T' W:=
        actual_group_image_eq T P.y (F R).w W (fun z hz=>(hW z (Finset.mem_filter.mp hz).2).2)
      change (∫⁻x,(groupMaximal T (F R).w f x)^2∂volume)≤L*(T.card:ℝ≥0∞)^(((k:ℝ)-2)/((k:ℝ)-1))*U
      rw [hEq,hPower]
      have hT':∀z∈T',z∈S:=by
        intro z hz
        obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
        exact (hW u (Finset.mem_filter.mp hu).2).1
      apply (hInd T' hC hT').trans
      have hExp:0≤((m:ℝ)-1)/(m:ℝ):=div_nonneg (by linarith [show (2:ℝ)≤m by exact_mod_cast hm]) (by positivity)
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (by exact_mod_cast (Finset.card_image_le (s:=T) (f:=P.y))) hExp)) le_rfl
    · have hEq:(∑z:α,ENNReal.ofReal ‖(F R).proj z f‖^2)=mass R*U:=by
        unfold mass U
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        unfold ActualComparisonFamily.proj
        rw [actualSpectralProbability_projection_energy f hf,hBad R z]
      rw [hEq]
      exact (mul_le_mul' hMass le_rfl).trans_eq (by unfold a₀;ac_rfl)
  have H':=H Finset.univ f k hk (by simpa using hN) B (samplingAnalyticBudget_ge_one m (n+1) s E P.b Q) A L
    (fun r hr=>by simpa only [Finset.card_univ] using hGeom r hr)
  simpa only [hPower,hPower',Finset.card_univ,A,B,U] using H'

end
end R604
