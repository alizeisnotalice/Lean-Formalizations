module
public import R532.ShortInteriorHighCorrection

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorHighSymbol (s s₀ γ A u:ℝ):ℝ:=
    shortInteriorHighCorrection s s₀ A u*shortInteriorHighFactor (s-s₀) γ A u

theorem shortInteriorHighSymbol_smooth (s s₀ γ A:ℝ):ContDiffOn ℝ ∞ (shortInteriorHighSymbol s s₀ γ A) (Ioi 0):=
  (shortInteriorHighCorrection_smooth s s₀ A).mul (shortInteriorHighFactor_smooth (s-s₀) γ A)

theorem shortInteriorHighSymbol_zero (s s₀ γ A:ℝ){u:ℝ}(hu:0≤u)(hu':u≤1):
    shortInteriorHighSymbol s s₀ γ A u=0:=by
  unfold shortInteriorHighSymbol shortInteriorHighCorrection
  rw [shortInteriorHighCut_zero hu hu',zero_mul,zero_mul]

theorem shortInteriorHighCorrection_limit (s s₀ A:ℝ):
    Tendsto (shortInteriorHighCorrection s s₀ A) atTop (𝓝 1):=by
  have hc:Tendsto shortInteriorHighCut atTop (𝓝 1):=tendsto_const_nhds.congr' ((eventually_ge_atTop (2:ℝ)).mono
    (fun u hu=>(shortInteriorHighCut_one hu).symm))
  have hb:Tendsto (shortInteriorBesselCorrection s s₀ A) atTop (𝓝 1):=by
    have H:=((shortInteriorBesselFamily_smooth s s₀).continuous.tendsto (A⁻¹,0)).comp
      ((tendsto_const_nhds (x:=A⁻¹)).prodMk_nhds tendsto_inv_atTop_zero)
    unfold shortInteriorBesselFamily at H
    simp only [pow_zero, mul_zero,zero_pow (by norm_num:2≠0),add_zero,Real.one_rpow,one_mul] at H
    unfold shortInteriorBesselCorrection
    simpa only [Function.comp_def] using H
  unfold shortInteriorHighCorrection
  simpa only [one_mul] using hc.mul hb

theorem shortInterior_product_deriv {f g:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ f (Ioi 0))(hg:ContDiffOn ℝ ∞ g (Ioi 0))
    {u:ℝ}(hu:0<u):
    deriv (fun y=>f y*g y) u=deriv f u*g u+f u*deriv g u:=
  ((((hf.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt).mul
    (((hg.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt)).deriv

theorem shortInterior_product_deriv2 {f g:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ f (Ioi 0))(hg:ContDiffOn ℝ ∞ g (Ioi 0))
    {u:ℝ}(hu:0<u):
    deriv (deriv (fun y=>f y*g y)) u=deriv (deriv f) u*g u+2*deriv f u*deriv g u+f u*deriv (deriv g) u:=by
  have hf':ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=hf.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg':ContDiffOn ℝ ∞ (deriv g) (Ioi 0):=hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hE:deriv (fun y=>f y*g y)=ᶠ[𝓝 u] fun y=>deriv f y*g y+f y*deriv g y:=
    (eventually_gt_nhds hu).mono (fun y hy=>shortInterior_product_deriv hf hg hy)
  rw [hE.deriv_eq]
  have h1:HasDerivAt f (deriv f u) u:=((hf.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h2:HasDerivAt g (deriv g u) u:=((hg.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h3:HasDerivAt (deriv f) (deriv (deriv f) u) u:=((hf'.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h4:HasDerivAt (deriv g) (deriv (deriv g) u) u:=((hg'.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have H:=((h3.mul h2).add (h1.mul h4)).deriv
  change deriv (fun y=>deriv f y*g y+f y*deriv g y) u=_ at H
  rw [H]
  ring

theorem shortInteriorHighSymbol_budget {s s₀ γ:ℝ}(h:0<s-s₀∨s=s₀∧0≤γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,1≤A ∧
      IntegrableOn (shortInteriorTriangleDensity (shortInteriorHighSymbol s s₀ γ A)) (Ioi 0) ∧
      (∫u in Ioi 0,|shortInteriorTriangleDensity (shortInteriorHighSymbol s s₀ γ A) u|)≤C ∧
      Tendsto (shortInteriorHighSymbol s s₀ γ A) atTop (𝓝 (shortInteriorHighLimit (s-s₀) γ)) ∧
      Tendsto (fun u=>u*deriv (shortInteriorHighSymbol s s₀ γ A) u) atTop (𝓝 0):=by
  have hδ:0<s-s₀∨s-s₀=0∧0≤γ:=by rcases h with h|⟨rfl,h⟩;exact Or.inl h;exact Or.inr ⟨sub_self _,h⟩
  obtain ⟨F,hF,hf⟩:=shortInteriorHighFactor_tail_budget hδ
  obtain ⟨B,hB,hb⟩:=shortInteriorHighCorrection_bounds s s₀
  let C:=3*B+F*B+1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with A hA
  obtain ⟨hA,hfLim,hfD,hfBound,hfInt,hfAbs⟩:=hA
  let f:=shortInteriorHighFactor (s-s₀) γ A
  let g:=shortInteriorHighCorrection s s₀ A
  let m:=shortInteriorHighSymbol s s₀ γ A
  have hA0:0<A:=by linarith
  have hgBound:=hb A hA
  have hfs:=shortInteriorHighFactor_smooth (s-s₀) γ A
  have hgs:=shortInteriorHighCorrection_smooth s s₀ A
  have hm':∀u>0,deriv m u=deriv g u*f u+g u*deriv f u:=fun u hu=>shortInterior_product_deriv hgs hfs hu
  have hm'':∀u>0,deriv (deriv m) u=deriv (deriv g) u*f u+2*deriv g u*deriv f u+g u*deriv (deriv f) u:=
    fun u hu=>shortInterior_product_deriv2 hgs hfs hu
  have hMzero:∀u∈Ioo (0:ℝ) 1,deriv (deriv m) u=0:=by
    intro u hu
    have hU:Ioo (0:ℝ) 1∈𝓝 u:=isOpen_Ioo.mem_nhds hu
    have hE:m=ᶠ[𝓝 u] fun _=>0:=Filter.Eventually.mono hU (fun y hy=>shortInteriorHighSymbol_zero s s₀ γ A hy.1.le hy.2.le)
    have he:deriv m=ᶠ[𝓝 u] fun _=>0:=Filter.Eventually.mono hU (fun y hy=>by
      have hY:Ioo (0:ℝ) 1∈𝓝 y:=isOpen_Ioo.mem_nhds hy
      have HH:m=ᶠ[𝓝 y] fun _=>0:=Filter.Eventually.mono hY (fun z hz=>shortInteriorHighSymbol_zero s s₀ γ A hz.1.le hz.2.le)
      rw [HH.deriv_eq,deriv_const])
    rw [he.deriv_eq,deriv_const]
  have hTail:∀u>1,|shortInteriorTriangleDensity m u|≤B*u^(-2:ℝ)+(2*B+F*B)*|deriv f u|:=by
    intro u hu
    have hu0:0<u:=zero_lt_one.trans hu
    have hg:=hgBound u hu.le
    have hf:=hfBound u hu.le
    unfold shortInteriorTriangleDensity
    rw [hm'' u hu0,abs_mul,abs_of_pos hu0]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hu0.le).trans ?_
    have hfPos:0<f u:=hf.1
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos hfPos]
    have hR:u*(u⁻¹)^3=u^(-2:ℝ):=by rw [Real.rpow_neg hu0.le];norm_num;field_simp
    have hI:u*u⁻¹^2≤1:=by
      rw [show u*u⁻¹^2=u⁻¹ by field_simp]
      exact (inv_le_one₀ hu0).2 hu.le
    -- use the 3B (rather than B) budget if the correction second derivative bound is loose
    calc
      _≤u*(B*u⁻¹^3*1+2*(B*u⁻¹^2)*|deriv f u|+B*|deriv (deriv f) u|):=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul hg.2.2 hf.2.1 hfPos.le (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2.1 (by norm_num)) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hg.1 (abs_nonneg _))) hu0.le
      _=B*u^(-2:ℝ)+2*B*(u*u⁻¹^2)*|deriv f u|+B*(u*|deriv (deriv f) u|):=by rw [←hR];ring
      _≤B*u^(-2:ℝ)+2*B*1*|deriv f u|+B*(F*|deriv f u|):=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by positivity)) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hf.2.2.2 hB.le)
      _=_:=by ring
  have hTailInt:IntegrableOn (fun u=>B*u^(-2:ℝ)+(2*B+F*B)*|deriv f u|) (Ioi 1):=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by norm_num:0<(1:ℝ))).const_mul B).add
      (hfInt.abs.const_mul _)
  have hMInt:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 1):=by
    apply (show Integrable _ (volume.restrict (Ioi (1:ℝ))) from hTailInt).mono'
      ((shortInteriorTriangleDensity_measurable m).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact hTail u hu
  have hMInt0:IntegrableOn (shortInteriorTriangleDensity m) (Ioo 0 1):=by
    apply integrableOn_zero.congr_fun
    · intro u hu
      unfold shortInteriorTriangleDensity
      rw [hMzero u hu,mul_zero]
    · exact measurableSet_Ioo
  have hMIntAll:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0):=by
    have hUnion: Ioi (0:ℝ) = (Ioo 0 1∪Ioi 1)∪{1}:=by
      ext u
      simp only [mem_Ioi,mem_union,mem_Ioo,mem_singleton_iff]
      constructor
      · intro hu
        rcases lt_trichotomy u 1 with hh|hh|hh
        · exact Or.inl (Or.inl ⟨hu,hh⟩)
        · exact Or.inr hh
        · exact Or.inl (Or.inr hh)
      · rintro ((h|h)|h)
        · exact h.1
        · linarith
        · linarith
    rw [hUnion]
    exact (hMInt0.union hMInt).union (integrableOn_singleton (μ:=volume) (x:=(1:ℝ)) (hfx:=by finiteness) (hx:=by simp))
  have hQ:(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)≤C:=by
    have hEq:(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)=∫u in Ioi 1,|shortInteriorTriangleDensity m u|:=by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet (Ioi_subset_Ioi (by norm_num))
      filter_upwards [Measure.ae_ne volume (1:ℝ)] with u hu hU
      have hh:u∈Ioo (0:ℝ) 1:=⟨hU.1,lt_of_le_of_ne (not_lt.mp hU.2) hu⟩
      unfold shortInteriorTriangleDensity
      rw [hMzero u hh,mul_zero,abs_zero]
    rw [hEq]
    have H: (∫u in Ioi 1,|shortInteriorTriangleDensity m u|)≤∫u in Ioi 1,B*u^(-2:ℝ)+(2*B+F*B)*|deriv f u|:=by
      apply integral_mono_ae hMInt.abs hTailInt
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      exact hTail u hu
    refine H.trans ?_
    rw [integral_add ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by norm_num:0<(1:ℝ))).const_mul B)
      (hfInt.abs.const_mul _),integral_const_mul,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by norm_num:0<(1:ℝ))]
    norm_num
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hfAbs (by positivity:0≤2*B+F*B)]
  have hgLim:Tendsto g atTop (𝓝 1):=shortInteriorHighCorrection_limit s s₀ A
  have hmLim:Tendsto m atTop (𝓝 (shortInteriorHighLimit (s-s₀) γ)):=by change Tendsto (fun u=>g u*f u) atTop (𝓝 _);simpa only [one_mul] using hgLim.mul hfLim
  have hgD:Tendsto (fun u=>u*deriv g u) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hB':Tendsto (fun u:ℝ=>B*u⁻¹) atTop (𝓝 0):=by simpa using tendsto_inv_atTop_zero.const_mul B
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hB'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hu0:0<u:=by linarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu0]
    refine (mul_le_mul_of_nonneg_left (hgBound u hu).2.1 hu0.le).trans_eq ?_
    field_simp
  have hmD:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0):=by
    have H:∀ᶠ u:ℝ in atTop,u*deriv m u=(u*deriv g u)*f u+g u*(u*deriv f u):=(eventually_gt_atTop (0:ℝ)).mono (fun u hu=>by rw [hm' u hu];ring)
    simpa only [zero_mul,mul_zero,add_zero] using ((hgD.mul hfLim).add (hgLim.mul hfD)).congr' (Filter.EventuallyEq.symm H)
  exact ⟨hA,hMIntAll,hQ,hmLim,hmD⟩

end
end R532
