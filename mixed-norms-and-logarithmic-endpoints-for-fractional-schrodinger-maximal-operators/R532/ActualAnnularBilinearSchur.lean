module
public import R532.ActualAnnularBilinearGraph

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped ENNReal NNReal Interval Topology
noncomputable section

/-- Restriction to a genuine output set. The bilinear row is integrable over the whole parameter line. The diagonal is discarded only
by its actual Lebesgue-null property, not by a kernel assumption. -/
theorem annular_bilinear_row_schur {E U:Set ℝ}(hU:MeasurableSet U)(hSub:U⊆E)
    (G:AnnularGraph E)(K:ℝ→ℝ→ℂ)
    (hK:Measurable (fun p:ℝ×ℝ=>K p.1 p.2))
    (C r:ℝ)(hC:0≤C)(hr:0<r)
    (hKer:∀u∈U,∀v∈U,u≠v→‖K u v‖≤C*annularBilinearRow r u v)
    (hRev:∀u∈U,∀v∈U,u≠v→‖K u v‖≤C*annularBilinearRow r v u)
    (v:ℝ→ℝ≥0∞)(hv:Measurable v):
    let μ:=volume.restrict U
    ∫⁻p,ENNReal.ofReal ‖K p.1 p.2‖*v p.1*v p.2∂(μ.prod μ)≤
      ENNReal.ofReal (8*C*Real.sqrt r)*∫⁻u,v u^2∂μ:=by
  classical
  let μ:=volume.restrict U
  let Z:Set (ℝ×ℝ):=U×ˢ U
  let K0:ℝ×ℝ→ℝ≥0∞:=Z.indicator (fun p=>ENNReal.ofReal ‖K p.1 p.2‖)
  have hZ:MeasurableSet Z:=hU.prod hU
  have hK0:Measurable K0:=(hK.norm.ennreal_ofReal).indicator hZ
  have hRow:∀x,∫⁻y,K0 (x,y)∂μ≤ENNReal.ofReal (8*C*Real.sqrt r):=by
    intro x
    by_cases hx:x∈U
    · have hne:∀ᵐ y∂μ,x≠y:=by
        apply ae_mono Measure.restrict_le_self
        change ∀ᵐ y∂(volume:Measure ℝ),x≠y
        rw[ae_iff]
        simp only [not_not]
        have he:{y:ℝ|x=y}={x}:=by ext y;simp[eq_comm]
        rw[he,measure_singleton]
      calc
        _≤∫⁻y,ENNReal.ofReal C*ENNReal.ofReal (annularBilinearRow r x y)∂μ:=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hU,hne] with y hy hxy
          rw[show K0 (x,y)=ENNReal.ofReal ‖K x y‖ by exact indicator_of_mem (show (x,y)∈Z from ⟨hx,hy⟩) _,
            ←ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hKer x hx y hy hxy)
        _≤ENNReal.ofReal C*ENNReal.ofReal (8*Real.sqrt r):=by
          rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (annularBilinearRow_integral r x hr)) _
        _=_:=by rw[←ENNReal.ofReal_mul hC];congr 1;ring
    · have h0:∀y,K0 (x,y)=0:=fun y=>indicator_of_notMem (show (x,y)∉Z from fun H=>hx H.1) _
      simp only [h0,lintegral_zero,zero_le]
  have hCol:∀y,∫⁻x,K0 (x,y)∂μ≤ENNReal.ofReal (8*C*Real.sqrt r):=by
    intro y
    by_cases hy:y∈U
    · have hne:∀ᵐ x∂μ,x≠y:=by
        apply ae_mono Measure.restrict_le_self
        change ∀ᵐ x∂(volume:Measure ℝ),x≠y
        rw[ae_iff]
        simp only [not_not]
        have he:{x:ℝ|x=y}={y}:=rfl
        rw[he,measure_singleton]
      calc
        _≤∫⁻x,ENNReal.ofReal C*ENNReal.ofReal (annularBilinearRow r y x)∂μ:=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hU,hne] with x hx hxy
          rw[show K0 (x,y)=ENNReal.ofReal ‖K x y‖ by exact indicator_of_mem (show (x,y)∈Z from ⟨hx,hy⟩) _,
            ←ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hRev x hx y hy hxy)
        _≤ENNReal.ofReal C*ENNReal.ofReal (8*Real.sqrt r):=by
          rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (annularBilinearRow_integral r y hr)) _
        _=_:=by rw[←ENNReal.ofReal_mul hC];congr 1;ring
    · have h0:∀x,K0 (x,y)=0:=fun x=>indicator_of_notMem (show (x,y)∉Z from fun H=>hy H.2) _
      simp only [h0,lintegral_zero,zero_le]
  have H:=annular_schur_lintegral μ K0 hK0 v hv (ENNReal.ofReal (8*C*Real.sqrt r)) hRow hCol
  have hAe:∀ᵐ p∂(μ.prod μ),p∈Z:=by
    have hμ:∀ᵐ x∂μ,x∈U:=ae_restrict_mem hU
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hZ).mpr
    filter_upwards [hμ] with x hx
    filter_upwards [hμ] with y hy
    exact ⟨hx,hy⟩
  change _≤_
  refine (lintegral_congr_ae ?_).trans_le H
  filter_upwards [hAe] with p hp
  rw[show K0 p=ENNReal.ofReal ‖K p.1 p.2‖ by exact indicator_of_mem hp _]

end
end R532
