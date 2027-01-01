module
public import R587.ActualPaperInfiniteCorner
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder
open MeasureTheory Set
variable {n k:ℕ}

def paperCornerTrace (n:ℕ)(D:SmallRadialProjection k):ComplexTracialState (CornerType (paperProjection n D)):=
  actualCornerTrace groupVNComplexTrace (paperProjection n D) (by rw [paperProjection_realTrace];exact inv_pos.mpr D.k_pos)

theorem paperProjection_positive (D:SmallRadialProjection k):
    0<groupVNComplexTrace.realTrace (paperProjection n D).val:=by
  rw [paperProjection_realTrace];exact inv_pos.mpr D.k_pos

theorem paperBigProjection_positive (D:SmallRadialProjection k):
    0<groupVNComplexTrace.realTrace (cornerProjectionMap (paperBigEmbed n k) (paperProjection n D)).val:=by
  rw [←groupVNComplexTrace.re_eq]
  change 0<(groupVNComplexTrace.complexTrace (paperBigEmbed n k (paperProjection n D).val)).re
  rw [paperBigEmbed_trace,groupVNComplexTrace.re_eq]
  exact paperProjection_positive D

theorem paperBigProjection_trace (D:SmallRadialProjection k):
    groupVNComplexTrace.complexTrace (cornerProjectionMap (paperBigEmbed n k) (paperProjection n D)).val=((k:ℝ)⁻¹:ℝ):=by
  change groupVNComplexTrace.complexTrace (paperBigEmbed n k (paperProjection n D).val)=_
  rw [paperBigEmbed_trace,paperProjection_trace,one_div]

theorem paperCorner_t_lt_one (D:SmallRadialProjection k):(k:ℝ)⁻¹<1:=by
  have H:(2:ℝ)≤k:=by exact_mod_cast D.k_ge
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem actual_paper_corner_freePrefix (D:SmallRadialProjection k):
    FreeFamilyPrefix (paperCornerTrace n D) (actualCornerRadialAlgebra (paperProjection n D)
      (paperFiniteU n k) ((k:ℝ)⁻¹)) n:=by
  have H:=actual_corner_free_family groupVNComplexTrace (bigFineAlgebra k) bigFineAlgebra_free
    (cornerProjectionMap (paperBigEmbed n k) (paperProjection n D)) (inv_pos.mpr D.k_pos)
    (paperCorner_t_lt_one D) (paperBigProjection_mem D) (paperBigProjection_trace D)
    (paperBigProjection_positive D) (paperBigU k) paperBigU_mem paperBigU_haar
  exact cornerEmbed_freePrefix groupVNComplexTrace groupVNComplexTrace (paperBigEmbed n k) paperBigEmbed_trace
    (paperProjection n D) (paperProjection_positive D) (paperBigProjection_positive D)
    (paperFiniteU n k) (paperBigU k) ((k:ℝ)⁻¹) n (fun i hi=>paperBigEmbed_U hi) H

theorem actual_paper_corner_continuous_law (D:SmallRadialProjection k){i:ℕ}(hi:i<n)
    (f:ℝ→ℝ)(hf:Continuous f):
    (paperCornerTrace n D).realTrace (cfc f (actualCornerRadial (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i))=
      ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma ((k:ℝ)⁻¹)):=by
  have H:=cornerEmbed_continuous_law_transfer groupVNComplexTrace groupVNComplexTrace (paperBigEmbed n k) paperBigEmbed_trace
    (paperProjection n D) (paperProjection_positive D) (paperBigProjection_positive D)
    (paperFiniteU n k) (paperBigU k) ((k:ℝ)⁻¹) i (paperBigEmbed_U hi) f hf
  unfold paperCornerTrace
  rw [H]
  exact actual_corner_continuous_law groupVNComplexTrace (bigFineAlgebra k) bigFineAlgebra_free
    (cornerProjectionMap (paperBigEmbed n k) (paperProjection n D)) (inv_pos.mpr D.k_pos)
    (paperCorner_t_lt_one D) (paperBigProjection_mem D) (paperBigProjection_trace D)
    (paperBigProjection_positive D) (paperBigU k) paperBigU_mem paperBigU_haar i f hf

theorem actual_paper_corner_spectrum (D:SmallRadialProjection k){i:ℕ}(hi:i<n):
    spectrum ℝ (actualCornerRadial (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)⊆Icc (-1) 1:=by
  let s:=actualCornerRadial (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i
  let f:=fun x:ℝ=>max 0 (|x|-1)
  have hf:Continuous f:=continuous_const.max (continuous_abs.sub continuous_const)
  have hs:IsSelfAdjoint s:=actualCornerRadial_selfadjoint _ _ _ _
  have H:=actual_paper_corner_continuous_law D hi f hf
  have hzero:∀θ:ℝ,f (Real.cos θ)=0:=by
    intro θ;unfold f;rw [max_eq_left];linarith [Real.abs_cos_le_one θ]
  simp_rw [hzero,integral_zero] at H
  have hNonneg:0≤cfc f s:=(cfc_nonneg_iff _ _ hf.continuousOn hs).mpr (fun x _=>le_max_left ..)
  have hC:cfc f s=0:=(paperCornerTrace n D).realTrace.faithful _ hNonneg H
  intro x hx
  have he:cfc f s=cfc (fun _:ℝ=>(0:ℝ)) s:=by rw [hC,cfc_const_zero]
  have hVal:=eqOn_of_cfc_eq_cfc he hf.continuousOn continuous_const.continuousOn hs hx
  change max 0 (|x|-1)=0 at hVal
  have hn:|x|-1≤0:=(le_max_right 0 (|x|-1)).trans_eq hVal
  exact abs_le.mp (by linarith)

end PaperGenerator
end R587
