module
public import R532.ActualAnnularBilinearForm
public import R532.ActualBilinearInterpolation

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def physicalPhaseSign (z:ℂ):ℂ:=conj z/(‖z‖:ℂ)
theorem physicalPhaseSign_measurable:Measurable physicalPhaseSign:=by
  unfold physicalPhaseSign
  exact Complex.continuous_conj.measurable.div (Complex.continuous_ofReal.measurable.comp measurable_id.norm)
theorem physicalPhaseSign_bound (z:ℂ):‖physicalPhaseSign z‖≤1:=by
  unfold physicalPhaseSign
  rw[norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h:z=0
  · simp[h]
  · rw[div_self (norm_pos_iff.mpr h).ne']
theorem physicalPhaseSign_pair (z:ℂ):z*physicalPhaseSign z=(‖z‖:ℂ):=by
  by_cases hz:z=0
  · simp[hz]
  have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  unfold physicalPhaseSign
  rw[←mul_div_assoc]
  apply (div_eq_iff hn).mpr
  rw[Complex.mul_conj]
  rw[←Complex.ofReal_mul,←pow_two,Complex.sq_norm]

theorem physicalBilinear_absolute_interpolation {E:Set ℝ}(hVol:volume E≠⊤)
    (C:ℕ→ℝ)(c:ℝ)(hc:0<c)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)
    (A L:ℝ)(hA:0≤A)(hL:0≤L)
    (h₂:∀f g:LineL2,(∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤A*‖f‖*‖g‖)
    (h₃:∀f g:LineL2,MemLp (f:ℝ→ℂ) 3→MemLp (g:ℝ→ℂ) 3→
      (∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
        L*(cubicInputMass f)^(1/3:ℝ)*(cubicInputMass g)^(1/3:ℝ))
    (p:ℝ)(hp:2≤p)(hp3:p≤3)(f g:LineL2)
    (hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))(hg:MemLp (g:ℝ→ℂ) (ENNReal.ofReal p)):
    (∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
      A^(6/p-2)*L^(3-6/p)*(∫y,‖f y‖^p)^(1/p)*(∫y,‖g y‖^p)^(1/p):=by
  let P:=annularPhaseOfClass C c φ hc hφ
  let z:=fun u=>physicalForward φ G χ.χ f u*physicalForward φ G ψ.χ g u
  let w:=fun u=>physicalPhaseSign (z u)
  have hw:Measurable w:=physicalPhaseSign_measurable.comp
    ((physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφM).mul
      (physicalForward_measurable P G ψ.χ g ψ.band ψ.smooth.continuous.measurable hφM))
  have hwB:∀u,‖w u‖≤1:=fun u=>physicalPhaseSign_bound _
  let form:=physicalBilinearForm hVol C c hc G φ hφ hφM D B H hD χ ψ w hw hwB
  have hNorm:∀f g:LineL2,‖form f g‖≤∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖:=
    fun f g=>physicalBilinearForm_norm_bound hVol C c hc G φ hφ hφM D B H hD χ ψ w hw hwB f g
  have HH:=R532.Bilinear.bilinear_interpolate_p (volume:Measure ℝ) form hA hL
    (fun f g=>(hNorm f g).trans (h₂ f g))
    (fun f g hf hg=>(hNorm f g).trans (h₃ f g hf hg)) hp hp3 f g hf hg
  have hEq:form f g=(((∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖):ℝ):ℂ):=by
    change (∫u in E,z u*w u)=_
    rw[←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with u
    change z u*physicalPhaseSign (z u)=_
    rw[physicalPhaseSign_pair]
    unfold z
    rw[norm_mul]
  rw[hEq,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _=>by positivity)] at HH
  exact HH

end
end R532
