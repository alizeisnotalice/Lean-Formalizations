module
public import R532.ActualAnnularFractionalScale
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def AnnularExponent (p q:ℝ):Prop:=(2≤p∧p<3∧q=2*p/(p-1))∨(p=3∧3<q)

theorem annularExponent_bounds {p q:ℝ}(h:AnnularExponent p q):2≤p∧p≤3∧1<q:=by
  rcases h with ⟨hp,hp3,rfl⟩|⟨rfl,hq⟩
  · refine ⟨hp,hp3.le,?_⟩
    apply (lt_div_iff₀ (by linarith:0<p-1)).mpr
    linarith
  · norm_num;linarith

def ChartMassBound (C:ℕ→ℝ)(c W p q:ℝ)(χ:ℝ→ℂ)(J:ℝ):Prop:=
  ∀E:Set ℝ,MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→∀φ:ℝ→ℝ,
    ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫u in E,‖physicalForward φ G χ f u‖)≤J*G.R^(1/2-1/p)*(volume.real E)^(1-1/q)*physicalPNorm p f

theorem chart_mass_of_broad (C:ℕ→ℝ)(c W p q:ℝ)(hc:0<c)(hW:1≤W)(hExp:AnnularExponent p q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hBroad:AnnularBroadLaw C c)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,ChartMassBound C c W p q χ J:=by
  rcases hExp with ⟨hp,hp3,rfl⟩|⟨rfl,hq⟩
  · obtain ⟨J,hJ,H⟩:=mixed_global_mass_of_broad C c W p hc hW hp hp3 hC hC₀ hC₁ hBroad χ hχ hBand
    have he:1-1/(2*p/(p-1))=(1+1/p)/2:=by
      have hp0:0<p:=by linarith
      field_simp
      ring
    refine ⟨J,hJ,?_⟩
    unfold ChartMassBound
    simp_rw[he]
    exact H
  · obtain ⟨J,hJ,H⟩:=cubic_weak_mass_of_broad C c W q hc hW hq hC hC₀ hC₁ hBroad χ hχ hBand
    refine ⟨J,hJ,?_⟩
    intro E hE hVol G hGW φ hφ hφM hComp f hf
    have HH:=H E hE hVol G hGW φ hφ hφM hComp f (by simpa using hf)
    unfold physicalPNorm physicalPMass cubicInputMass at *
    norm_num [Real.rpow_natCast] at HH ⊢
    exact HH

theorem mixed_projection_mass_closed (f:LineL2)(p:ℝ)(hp:2≤p)(hp3:p≤3)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j:ℕ):
    (∀k<2^j,Integrable (fun x=>‖cubicProjection f χ j k x‖^p))∧
    (∑k∈Finset.range (2^j),∫x,‖cubicProjection f χ j k x‖^p)≤mixedProjectionConstant p D χ*physicalPMass p f:=by
  by_cases h:p=3
  · subst p
    obtain ⟨hI,hB⟩:=cubic_projection_real_mass f (by simpa using hf) χ hχ hc D hD hχD hBand j

    rw[mixedProjectionConstant,if_neg (by norm_num: (3:ℝ)≠2)]
    unfold cubicProjectionConstant cubicInputMass physicalPMass at *
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using And.intro hI hB
  · exact mixed_projection_mass f p hp (lt_of_le_of_ne hp3 h) hf χ hχ hc D hD hχD hBand j
end
end R532
