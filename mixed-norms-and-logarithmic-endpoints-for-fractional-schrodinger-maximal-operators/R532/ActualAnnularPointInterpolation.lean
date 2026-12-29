module
public import R532.ActualAnnularSeparatedInterpolation

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def physicalPMass (p:ℝ)(f:LineL2):ℝ:=∫y,‖f y‖^p
theorem physicalPMass_nonneg (p:ℝ)(f:LineL2):0≤physicalPMass p f:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
theorem physicalPointFunctional {E:Set ℝ}(C:ℕ→ℝ)(c:ℝ)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(u:ℝ):
    ∃L:LineL2→ₗ[ℂ]ℂ,∀f,L f=physicalForward φ G χ f u:=by
  let H:=physicalForward_linear C c G φ hφ χ hχ hBand
  exact ⟨{toFun:=fun f=>physicalForward φ G χ f u
          map_add':=fun f g=>H.1 f g u
          map_smul':=fun a f=>H.2 a f u},fun _=>rfl⟩

theorem physical_point_sup_interpolate {E:Set ℝ}(C:ℕ→ℝ)(c:ℝ)(hc:0<c)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (D B H:ℝ)(hD:0<D)(χ:CubicCutoff D B H)(u:ℝ)
    (J:ℝ)(hJ:0<J)
    (hSup:∀f:LineL2,MemLp (f:ℝ→ℂ) 3→‖physicalForward φ G χ.χ f u‖≤J*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))
    (p:ℝ)(hp:2≤p)(hp3:p≤3)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)):
    ‖physicalForward φ G χ.χ f u‖≤D^(6/p-2)*J^(3-6/p)*G.R^(1/2-1/p)*(physicalPMass p f)^(1/p):=by
  obtain ⟨L,hL⟩:=physicalPointFunctional C c G φ hφ χ.χ χ.smooth χ.band u
  let form:LineL2→ₗ[ℂ]LineL2→ₗ[ℂ]ℂ:=
    {toFun:=fun f=>L f•L
     map_add':=by intro f g;rw[map_add,add_smul]
     map_smul':=by intro a f;rw[map_smul,smul_eq_mul,mul_smul];rfl}
  have hApply:∀f g,form f g=L f*L g:=by intro f g;rfl
  let P:=annularPhaseOfClass C c φ hc hφ
  have h₂:∀f g:LineL2,‖form f g‖≤D^2*‖f‖*‖g‖:=by
    intro f g
    rw[hApply,norm_mul,hL,hL]
    exact (mul_le_mul (physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφM D hD.le χ.normBound u)
      (physicalForward_sup P G χ.χ g χ.band χ.smooth.continuous.measurable hφM D hD.le χ.normBound u) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hR:0<G.R:=by linarith[G.hR]
  let K:=J*G.R^(1/6:ℝ)
  have hK:0<K:=by unfold K;positivity
  have h₃:∀f g:LineL2,MemLp (f:ℝ→ℂ) 3→MemLp (g:ℝ→ℂ) 3→‖form f g‖≤K^2*(cubicInputMass f)^(1/3:ℝ)*(cubicInputMass g)^(1/3:ℝ):=by
    intro f g hf hg
    rw[hApply,norm_mul,hL,hL]
    exact (mul_le_mul (hSup f hf) (hSup g hg) (norm_nonneg _) (by positivity[cubicInputMass_nonneg f])).trans_eq (by unfold K;ring)
  have HH:=R532.Bilinear.bilinear_interpolate_p (volume:Measure ℝ) form (sq_nonneg D) (sq_nonneg K) h₂ h₃ hp hp3 f f hf hf
  rw[hApply,hL,norm_mul] at HH
  let V:=(physicalPMass p f)^(1/p)
  have hV:0≤V:=Real.rpow_nonneg (physicalPMass_nonneg p f) _
  let σ:ℝ:=1/2-1/p
  have hEq:(D^2)^(6/p-2)*(K^2)^(3-6/p)*V*V=(D^(6/p-2)*J^(3-6/p)*G.R^σ*V)^2:=by
    unfold K
    rw[mul_pow,Real.mul_rpow (sq_nonneg J) (sq_nonneg _),←Real.rpow_natCast_mul hD.le,←Real.rpow_natCast_mul hJ.le,
      ←Real.rpow_mul_natCast hR.le,←Real.rpow_mul hR.le]
    push_cast
    have hE:(1/6:ℝ)*2*(3-6/p)=σ*2:=by unfold σ;ring
    rw[hE]
    simp only[mul_pow,←Real.rpow_mul_natCast hD.le,←Real.rpow_mul_natCast hJ.le,←Real.rpow_mul_natCast hR.le]
    push_cast
    rw[show (6/p-2)*2=2*(6/p-2) by ring,show (3-6/p)*2=2*(3-6/p) by ring]
    ring
  change ‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G χ.χ f u‖≤(D^2)^(6/p-2)*(K^2)^(3-6/p)*V*V at HH
  rw[hEq,←pow_two] at HH
  exact le_of_sq_le_sq HH (by positivity)

end
end R532
