module
public import R532.ActualAnnularSeparatedPhysical

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff ComplexConjugate InnerProductSpace
noncomputable section

theorem physicalForward_linear {E:Set ℝ}(C:ℕ→ℝ)(c:ℝ)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    (∀f g:LineL2,∀u,physicalForward φ G χ (f+g) u=physicalForward φ G χ f u+physicalForward φ G χ g u)∧
      (∀a:ℂ,∀f:LineL2,∀u,physicalForward φ G χ (a•f) u=a*physicalForward φ G χ f u):=by
  obtain ⟨D,B,H,_,_,_,_,hB⟩:=cubic_cutoff_bounds χ hχ hBand
  obtain ⟨χ₀,hχ₀⟩:=hB D le_rfl B le_rfl H le_rfl
  have hK:HasCompactSupport χ:=by rw[←hχ₀];exact cubic_cutoff_compact χ₀
  have hEq:∀f:LineL2,∀u,physicalForward φ G χ f u=
      inner ℂ ((𝓕⁻ (generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK (G.planeMap u))).toLp 2) f/(2*(Real.pi:ℂ)):=by
    intro f u
    unfold physicalForward
    rw[←generalPhaseEvolution_extension C c φ hφ χ hBand, generalPhaseEvolution_pair _ (phaseExtension_smooth hφ.smooth) χ hχ hK]
    rw[MeasureTheory.L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [(𝓕⁻ (generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK (G.planeMap u))).coeFn_toLp (p:=2) (by norm_num) volume] with y hy
    rw[hy,RCLike.inner_apply']
  constructor
  · intro f g u
    rw[hEq,hEq,hEq,inner_add_right,add_div]
  · intro a f u
    rw[hEq,hEq,inner_smul_right,mul_div_assoc]

theorem physicalBilinear_integrable {E:Set ℝ}(hVol:volume E≠⊤)
    (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)
    (hφ:Measurable P.phi)(w:ℝ→ℂ)(hw:Measurable w)(hwB:∀u,‖w u‖≤1)(f g:LineL2):
    IntegrableOn (fun u=>physicalForward P.phi G χ.χ f u*physicalForward P.phi G ψ.χ g u*w u) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hMeas:Measurable (fun u=>physicalForward P.phi G χ.χ f u*physicalForward P.phi G ψ.χ g u*w u):=
    ((physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφ).mul
      (physicalForward_measurable P G ψ.χ g ψ.band ψ.smooth.continuous.measurable hφ)).mul hw
  apply (integrable_const (D*‖f‖*(D*‖g‖))).mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun u=>by
    rw[norm_mul,norm_mul]
    have h1:=physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφ D hD χ.normBound u
    have h2:=physicalForward_sup P G ψ.χ g ψ.band ψ.smooth.continuous.measurable hφ D hD ψ.normBound u
    exact (mul_le_of_le_one_right (by positivity) (hwB u)).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))

def physicalBilinearForm {E:Set ℝ}(hVol:volume E≠⊤)
    (C:ℕ→ℝ)(c:ℝ)(hc:0<c)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)(w:ℝ→ℂ)(hw:Measurable w)(hwB:∀u,‖w u‖≤1):
    LineL2→ₗ[ℂ]LineL2→ₗ[ℂ]ℂ where
  toFun f:=
    { toFun:=fun g=>∫u in E,physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u
      map_add':=by
        intro g k
        have HE:=physicalForward_linear C c G φ hφ ψ.χ ψ.smooth ψ.band
        have hEq:(fun u=>physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ (g+k) u*w u)=
          fun u=>physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u+
            physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ k u*w u:=by
          funext u
          rw[HE.1];ring
        rw[hEq]
        exact integral_add (physicalBilinear_integrable hVol (annularPhaseOfClass C c φ hc hφ) G D B H hD χ ψ hφM w hw hwB f g)
          (physicalBilinear_integrable hVol (annularPhaseOfClass C c φ hc hφ) G D B H hD χ ψ hφM w hw hwB f k)
      map_smul':=by
        intro a g
        have HE:=physicalForward_linear C c G φ hφ ψ.χ ψ.smooth ψ.band
        have hEq:(fun u=>physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ (a•g) u*w u)=
          fun u=>a*(physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u):=by
          funext u; rw[HE.2];ring
        rw[hEq,integral_const_mul,smul_eq_mul]
        rfl }
  map_add':=by
    intro f k
    ext g
    simp only[LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply]
    have HE:=physicalForward_linear C c G φ hφ χ.χ χ.smooth χ.band
    have hEq:(fun u=>physicalForward φ G χ.χ (f+k) u*physicalForward φ G ψ.χ g u*w u)=
      fun u=>physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u+
        physicalForward φ G χ.χ k u*physicalForward φ G ψ.χ g u*w u:=by
      funext u;rw[HE.1];ring
    rw[hEq]
    exact integral_add (physicalBilinear_integrable hVol (annularPhaseOfClass C c φ hc hφ) G D B H hD χ ψ hφM w hw hwB f g)
      (physicalBilinear_integrable hVol (annularPhaseOfClass C c φ hc hφ) G D B H hD χ ψ hφM w hw hwB k g)
  map_smul':=by
    intro a f
    apply LinearMap.ext
    intro g
    simp only[LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    have HE:=physicalForward_linear C c G φ hφ χ.χ χ.smooth χ.band
    have hEq:(fun u=>physicalForward φ G χ.χ (a•f) u*physicalForward φ G ψ.χ g u*w u)=
      fun u=>a*(physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u):=by
      funext u;rw[HE.2];ring
    rw[hEq,integral_const_mul]

theorem physicalBilinearForm_norm_bound {E:Set ℝ}(hVol:volume E≠⊤)
    (C:ℕ→ℝ)(c:ℝ)(hc:0<c)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)(w:ℝ→ℂ)(hw:Measurable w)(hwB:∀u,‖w u‖≤1)(f g:LineL2):
    ‖physicalBilinearForm hVol C c hc G φ hφ hφM D B H hD χ ψ w hw hwB f g‖≤
      ∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖:=by
  let P:=annularPhaseOfClass C c φ hc hφ
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hI:=physicalBilinear_integrable hVol P G D B H hD χ ψ hφM w hw hwB f g
  have hII:=physicalBilinear_integrable hVol P G D B H hD χ ψ hφM (fun _=>1) measurable_const (fun _=>by simp) f g
  have hNorm:IntegrableOn (fun u=>‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖) E:=by
    change IntegrableOn (fun u=>‖physicalForward P.phi G χ.χ f u‖*‖physicalForward P.phi G ψ.χ g u‖) E
    unfold IntegrableOn
    simpa [norm_mul] using hII.norm
  change ‖∫u in E,physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u*w u‖≤_
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hI.norm hNorm
  intro u
  change ‖physicalForward P.phi G χ.χ f u*physicalForward P.phi G ψ.χ g u*w u‖≤‖physicalForward P.phi G χ.χ f u‖*‖physicalForward P.phi G ψ.χ g u‖
  rw[norm_mul,norm_mul]
  exact mul_le_of_le_one_right (by positivity) (hwB u)

end
end R532
