module

public import Directional.RatioShapes
public import Directional.ScalarDyadicHeat
public import R324.ActualHeatPairSquareLp
public import Directional.ActualSelectionSeparation
public import R324.FiniteDisjointPath

/-! ## Directional.ScalarSmoothLP -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2100000

def dyadicRadius (j:ℤ):PosRadius:=⟨(2:ℝ)^j,by positivity⟩
def dyadicHeatSymbol (s:ℝ):ℂ:=
  ((Real.exp (-2*π^2*s^2)-Real.exp (-8*π^2*s^2)):ℝ)
lemma dyadicHeatSymbol_smooth:ContDiff ℝ ∞ dyadicHeatSymbol:=by
  unfold dyadicHeatSymbol
  apply Complex.ofRealCLM.contDiff.comp
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).sub (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))
lemma dyadicHeatSymbol_ne_zero {s:ℝ}(hs:s≠0):dyadicHeatSymbol s≠0:=by
  unfold dyadicHeatSymbol
  have h:-8*π^2*s^2  <  -2*π^2*s^2:=by nlinarith [mul_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (sq_pos_of_ne_zero hs)]
  exact_mod_cast (sub_pos.mpr (Real.exp_lt_exp.mpr h)).ne'

/-- Smooth compact annular profile; this is an actual symbol,
not a postulated multiplier. -/
structure AnnularSmoothSymbol where
  φ:SchwartzMap ℝ ℂ
  compact:HasCompactSupport (φ:ℝ → ℂ)
  zero_near:∃δ:ℝ,0 < δ∧∀x,|x| ≤ δ → φ x=0

def annularDivider (P:AnnularSmoothSymbol)(x:ℝ):ℂ:=P.φ x/dyadicHeatSymbol x
lemma annularDivider_smooth (P:AnnularSmoothSymbol):ContDiff ℝ ∞ (annularDivider P):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    obtain ⟨δ,hδ,hzero⟩:=P.zero_near
    have he:(fun _ :ℝ=> (0:ℂ))=ᶠ[𝓝 0] annularDivider P:=by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with y hy
      have hy':|y| ≤ δ:=by
        change dist y 0 < δ at hy
        simpa [Real.dist_eq] using hy.le
      simp [annularDivider,hzero y hy']
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  unfold annularDivider
  simp only [div_eq_mul_inv]
  exact P.φ.smooth'.contDiffAt.mul (dyadicHeatSymbol_smooth.contDiffAt.inv (dyadicHeatSymbol_ne_zero hx))
lemma annularDivider_compact (P:AnnularSmoothSymbol):HasCompactSupport (annularDivider P):=by
  apply HasCompactSupport.of_support_subset_isCompact P.compact
  intro x hx
  by_contra h
  have he:P.φ x=0:=Function.notMem_support.mp (fun h' => h (subset_closure h'))
  exact hx (by simp [annularDivider,he])
def annularDividerSchwartz (P:AnnularSmoothSymbol):SchwartzMap ℝ ℂ:=
  smoothCompactSchwartz (annularDivider P) (annularDivider_smooth P) (annularDivider_compact P)
lemma annularDivider_mul (P:AnnularSmoothSymbol)(s:ℝ):
    annularDividerSchwartz P s*dyadicHeatSymbol s=P.φ s:=by
  change annularDivider P s*dyadicHeatSymbol s=P.φ s
  by_cases h:s=0
  · subst s
    obtain ⟨δ,hδ,hzero⟩:=P.zero_near
    simp [annularDivider,hzero 0 (by simpa using hδ.le)]
  unfold annularDivider
  exact div_mul_cancel₀ _ (dyadicHeatSymbol_ne_zero h)

def basicAnnularSymbol:AnnularSmoothSymbol where
  φ:=smoothCompactSchwartz dyadicCutoff dyadicCutoff_smooth dyadicCutoff_compact
  compact:=dyadicCutoff_compact
  zero_near:=⟨1/2,by norm_num,fun x hx=> dyadicCutoff_zero_small hx⟩

def scaledLP (P:AnnularSmoothSymbol)(j:ℤ)(f:ℝ → ℂ):ℝ → ℂ:=
  axisSchwartzConv (dyadicRadius j) (1:ℝ) (schwartzInv P.φ) f

lemma scalarAxis_continuous_of_integrable (r:PosRadius)(K:SchwartzMap ℝ ℂ){f:ℝ → ℂ}
    (hf:Measurable f)(hi:Integrable f):Continuous (axisSchwartzConv r (1:ℝ) K f):=by
  let G:ℝ → ℂ:=fun x=> (r.val⁻¹:ℂ)*K (x/r.val)
  have hmG:Continuous G:=continuous_const.mul (K.continuous.comp (continuous_id.div_const _))
  obtain ⟨M,hM⟩:=K.decay' 0 0
  have hcoe : K.toFun = (K : ℝ → ℂ) := rfl
  rw [hcoe] at hM
  have hMg:∀x,‖G x‖ ≤ r.val⁻¹*M:=by
    intro x
    unfold G
    rw [norm_mul,←Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr r.property.le)]
    exact mul_le_mul_of_nonneg_left (by simpa using hM (x/r.val)) (inv_nonneg.mpr r.property.le)
  have hG:axisSchwartzConv r (1:ℝ) K f=shiftConvolution volume f id G:=by
    funext x
    unfold shiftConvolution
    rw [axisSchwartzConv_apply]
    simp only [smul_eq_mul,mul_one,id_eq]
    have he:=Measure.integral_comp_mul_left (fun y:ℝ=> K (y/r.val)*f (x-y)) r.val
    have hp:r.val≠0:=r.property.ne'
    simp_rw [mul_div_cancel_left₀ _ hp] at he
    rw [abs_of_pos (inv_pos.mpr r.property),Complex.real_smul] at he
    rw [he]
    rw [←integral_sub_left_eq_self (fun y:ℝ=> f y*G (x-y)) volume x]
    simp only [sub_sub_cancel]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold G
    rw [Complex.ofReal_inv]
    ring
  rw [hG]
  exact shiftConvolution_continuous _ hi measurable_id hmG hMg

lemma scalarHeat_fourier (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scalarHeat v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*ξ^2):ℂ)*𝓕 f ξ:=by
  rw [scalarHeat_eq_shift,actual_shiftConvolution_fourier _ measurable_const (integrable_const _) measurable_id hf hi]
  congr 1
  unfold shiftMultiplier
  simp only [id_eq,one_mul,RCLike.inner_apply',RCLike.conj_to_real]
  simpa only [mul_assoc] using gaussianReal_fourier_phase v ξ
lemma scalarHeatDifference_fourier (j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scalarHeatDifference j f) ξ=dyadicHeatSymbol ((dyadicRadius j).val*ξ)*𝓕 f ξ:=by
  have hSub:∀{g k:ℝ → ℂ},Integrable g → Integrable k → 
      𝓕 (fun x=> g x-k x) ξ=𝓕 g ξ-𝓕 k ξ:=by
    intro g k hg hk
    simp only [Real.fourier_eq,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hg) ((Real.fourierIntegral_convergent_iff ξ).2 hk)
  unfold scalarHeatDifference
  rw [hSub (scalarHeat_integrable _ hf hi) (scalarHeat_integrable _ hf hi),
    scalarHeat_fourier _ hf hi,scalarHeat_fourier _ hf hi,←sub_mul,dyadicHeatSymbol]
  rw [heatScale_succ_four]
  unfold heatScale dyadicRadius
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow,NNReal.coe_zpow]
  push_cast
  congr 2  <;>  ring

lemma scaledLP_fourier (P:AnnularSmoothSymbol)(j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:ℝ):
    𝓕 (scaledLP P j f) ξ=P.φ ((dyadicRadius j).val*ξ)*𝓕 f ξ:=by
  unfold scaledLP
  rw [axisSchwartzConv_fourier _ _ _ hf hi,schwartzInv_fourier]
  congr 2
  simp [RCLike.inner_apply',RCLike.conj_to_real]

/-- Actual scalar LP projection is the physical annular kernel applied
to the bona fide Gaussian difference, by exact Fourier identity and
inversion of two continuous integrable outputs. -/
theorem scaledLP_eq_heat (P:AnnularSmoothSymbol)(j:ℤ){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f):
    scaledLP P j f=axisSchwartzConv (dyadicRadius j) (1:ℝ) (schwartzInv (annularDividerSchwartz P)) (scalarHeatDifference j f):=by
  let K:=schwartzInv (annularDividerSchwartz P)
  let G:=scaledLP P j f
  let H:=axisSchwartzConv (dyadicRadius j) (1:ℝ) K (scalarHeatDifference j f)
  have hiD:Integrable (scalarHeatDifference j f):=
    (scalarHeat_integrable _ hf hi).sub (scalarHeat_integrable _ hf hi)
  have hmD:=scalarHeatDifference_measurable j hf
  have hGi:Integrable G:=axisSchwartzConv_integrable _ _ _ hf hi
  have hHi:Integrable H:=axisSchwartzConv_integrable _ _ _ hmD hiD
  have hGc:Continuous G:=scalarAxis_continuous_of_integrable _ _ hf hi
  have hHc:Continuous H:=scalarAxis_continuous_of_integrable _ _ hmD hiD
  have hF:∀ξ:ℝ,𝓕 G ξ=𝓕 H ξ:=by
    intro ξ
    change 𝓕 (scaledLP P j f) ξ=_
    rw [scaledLP_fourier P j hf hi]
    unfold H K
    rw [axisSchwartzConv_fourier _ _ _ hmD hiD,schwartzInv_fourier,scalarHeatDifference_fourier j hf hi]
    simp only [RCLike.inner_apply',RCLike.conj_to_real,one_mul,←mul_assoc]
    rw [annularDivider_mul]
  have hFG:Integrable (𝓕 G):=by
    have he:∀ξ:ℝ,𝓕 G ξ=P.φ ((dyadicRadius j).val*ξ)*𝓕 f ξ:=scaledLP_fourier P j hf hi
    change Integrable (fun ξ:ℝ=>𝓕 G ξ)
    simp_rw [he]
    have hI:Integrable (fun ξ:ℝ=> P.φ ((dyadicRadius j).val*ξ)):=by
      have h:Integrable (P.φ:ℝ→ℂ) volume:=P.φ.integrable
      exact (integrable_comp_mul_left_iff (P.φ:ℝ→ℂ) (dyadicRadius j).property.ne').2 h
    change Integrable (fun ξ:ℝ=>P.φ ((dyadicRadius j).val*ξ)*VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f ξ)
    simpa only [mul_comm] using hI.bdd_mul_uniform (VectorFourier.fourierIntegral_continuous (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi).aestronglyMeasurable
      ⟨∫x:ℝ,‖f x‖,fun ξ=> VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  have hFH:Integrable (𝓕 H):=by
    rw [←funext hF];exact hFG
  have hEq:=funext hF
  funext x
  change G x=H x
  rw [←hGc.fourierInv_fourier_eq hGi hFG,←hHc.fourierInv_fourier_eq hHi hFH,hEq]

end
end Directional

end

/-! ## Directional.CoordinateHeat -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {n:ℕ}

def coordinateSplit (i:Fin (n+1)):EVec (n+1)≃ᵐ ℝ×(Fin n → ℝ):=
  ((MeasurableEquiv.toLp 2 ((Fin (n+1)) → ℝ)).symm).trans (MeasurableEquiv.piFinSuccAbove (fun _=> ℝ) i)
lemma coordinateSplit_preserving (i:Fin (n+1)):MeasurePreserving (coordinateSplit i):=
  (volume_preserving_piFinSuccAbove (fun _=> ℝ) i).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)
lemma coordinateSplit_fst (i:Fin (n+1))(x:EVec (n+1)):(coordinateSplit i x).1=x i:=rfl
lemma coordinateSplit_snd (i:Fin (n+1))(x:EVec (n+1))(k:Fin n):(coordinateSplit i x).2 k=x (i.succAbove k):=rfl
lemma coordinateSplit_sub_single (i:Fin (n+1))(x:EVec (n+1))(s:ℝ):
    coordinateSplit i (x-s•EuclideanSpace.single i (1:ℝ))=
      ((coordinateSplit i x).1-s,(coordinateSplit i x).2):=by
  apply Prod.ext
  · rw [coordinateSplit_fst,coordinateSplit_fst]
    simp [PiLp.ofLp_single,Pi.single_apply]
  · funext k
    rw [coordinateSplit_snd,coordinateSplit_snd]
    simp [PiLp.ofLp_single,Pi.single_apply,Fin.succAbove_ne i k]
lemma coordinateSplit_symm_sub (i:Fin (n+1))(x:ℝ)(z:Fin n → ℝ)(s:ℝ):
    (coordinateSplit i).symm (x,z)-s•EuclideanSpace.single i (1:ℝ)=(coordinateSplit i).symm (x-s,z):=by
  apply (coordinateSplit i).injective
  rw [coordinateSplit_sub_single,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply]

def coordinateHeat (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ)(x:EVec (n+1)):ℂ:=
  ∫s,f (x-s•EuclideanSpace.single i (1:ℝ)) ∂gaussianReal 0 v
lemma coordinateHeat_eq_shift (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ):
    coordinateHeat i v f=shiftConvolution (gaussianReal 0 v) (fun _=> 1)
      (fun s:ℝ=> s•EuclideanSpace.single i (1:ℝ)) f:=by
  funext x
  simp [coordinateHeat,shiftConvolution]
lemma coordinateHeat_measurable (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}(hf:Measurable f):
    Measurable (coordinateHeat i v f):=by
  unfold coordinateHeat
  have hm:Measurable (fun z:EVec (n+1)×ℝ=> f (z.1-z.2•EuclideanSpace.single i (1:ℝ))):=
    hf.comp (measurable_fst.sub (measurable_snd.smul_const _))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=gaussianReal 0 v)).measurable
lemma coordinateHeat_bound (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateHeat i v f x‖ ≤ M:=by
  unfold coordinateHeat
  simpa using norm_integral_le_of_norm_le_const (μ:=gaussianReal 0 v) (f:=fun s:ℝ=> f (x-s•EuclideanSpace.single i (1:ℝ)))
    (Eventually.of_forall fun _=> hM _)
lemma coordinateHeat_integrable (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (coordinateHeat i v f):=by
  rw [coordinateHeat_eq_shift]
  exact shiftConvolution_integrable _ measurable_const (integrable_const _) (measurable_id.smul_const _) hf hi
lemma coordinateHeat_continuous (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (coordinateHeat i v f):=by
  rw [coordinateHeat_eq_shift]
  exact shiftConvolution_continuous _ (integrable_const _) (measurable_id.smul_const _) hf hM
lemma coordinateHeat_chart (i:Fin (n+1))(v:ℝ≥0)(f:EVec (n+1) → ℂ)(x:ℝ)(z:Fin n → ℝ):
    coordinateHeat i v f ((coordinateSplit i).symm (x,z))=
      scalarHeat v (fun y=> f ((coordinateSplit i).symm (y,z))) x:=by
  unfold coordinateHeat scalarHeat
  simp_rw [coordinateSplit_symm_sub]
lemma coordinateHeat_fourier (i:Fin (n+1))(v:ℝ≥0){f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (coordinateHeat i v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*(ξ i)^2):ℂ)*𝓕 f ξ:=by
  rw [coordinateHeat_eq_shift]
  have h:=actual_shiftConvolution_fourier (gaussianReal 0 v) (h:=fun _:ℝ=>(1:ℂ)) (z:=fun s:ℝ=>s•EuclideanSpace.single i (1:ℝ)) measurable_const (integrable_const _) (measurable_id.smul_const _) hf hi ξ
  rw [h]
  congr 1
  unfold shiftMultiplier
  simp only [one_mul,real_inner_smul_left,EuclideanSpace.inner_single_left,map_one]
  change (∫s:ℝ,cexp (↑(-2*π*(s*ξ i))*I) ∂gaussianReal 0 v)=_
  have he:∀s:ℝ,-2*π*(s*ξ i)= -2*π*s*ξ i:=fun s=> by ring
  simp_rw [he]
  exact gaussianReal_fourier_phase v (ξ i)

def coordinateHeatDifference (i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ)(x:EVec (n+1)):ℂ:=
  coordinateHeat i (heatScale j) f x-coordinateHeat i (heatScale (j+1)) f x
lemma coordinateHeatDifference_measurable (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}(hf:Measurable f):
    Measurable (coordinateHeatDifference i j f):=
  (coordinateHeat_measurable i _ hf).sub (coordinateHeat_measurable i _ hf)
lemma coordinateHeatDifference_integrable (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f):
    Integrable (coordinateHeatDifference i j f):=
  (coordinateHeat_integrable i _ hf hi).sub (coordinateHeat_integrable i _ hf hi)
lemma coordinateHeatDifference_bound (i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateHeatDifference i j f x‖ ≤ 2*M:=
  (norm_sub_le _ _).trans ((add_le_add (coordinateHeat_bound i _ hM x) (coordinateHeat_bound i _ hM x)).trans_eq (by ring))

/-- True arbitrary coordinate Hilbert square estimate, on Euclidean
space of every finite dimension, by actual disintegration. -/
theorem coordinate_heatDifference_vector_Lp {I:Type*}[Fintype I](i:Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a))
    (hB:∀a,∃M:ℝ,∀x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖coordinateHeatDifference i j (f a) x‖^2))^(p/2)) ≤ 
      scalarHeatVectorC p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let X:=EVec (n+1)
  let Z:=Fin n → ℝ
  let e:=coordinateSplit i
  let F:I → ℝ×Z → ℂ:=fun a z=> f a (e.symm z)
  let V:X → ℝ≥0∞:=fun x=> (∑j∈S,∑a,ENNReal.ofReal (‖coordinateHeatDifference i j (f a) x‖^2))^(p/2)
  let U:X → ℝ≥0∞:=fun x=> (∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)
  have hmV:Measurable V:=(Finset.measurable_sum _ (fun j _=> Finset.univ.measurable_sum
    (fun a _=> ((coordinateHeatDifference_measurable i j (hf a)).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmU:Measurable U:=(Finset.univ.measurable_sum (fun a _=> ((hf a).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hFm:∀a,Measurable (F a):=fun a=> (hf a).comp e.symm.measurable
  have hFi:∀a,Integrable (F a) ((volume:Measure ℝ).prod (volume:Measure Z)):=fun a=> 
    ((coordinateSplit_preserving i).symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 (hi a)
  have hSlice:∀ᵐz:Z ∂volume,∀a,Integrable (fun x:ℝ=> F a (x,z)) volume:=
    ae_all_iff.mpr fun a=> (hFi a).prod_left_ae
  have hV:∀z:Z,∀x:ℝ,V (e.symm (x,z))=
      (∑j∈S,∑a,ENNReal.ofReal (‖scalarHeatDifference j (fun y=> F a (y,z)) x‖^2))^(p/2):=by
    intro z x
    unfold V coordinateHeatDifference scalarHeatDifference
    dsimp [e]
    simp_rw [coordinateHeat_chart]
    rfl
  have hSlicePay:∀ᵐz:Z ∂volume,(∫⁻x:ℝ,V (e.symm (x,z)))  ≤  scalarHeatVectorC p*(∫⁻x:ℝ,U (e.symm (x,z))):=by
    filter_upwards [hSlice] with z hz
    simp_rw [hV z]
    exact scalar_heatDifference_vector_Lp S (fun a x=> F a (x,z))
      (fun a=> (hFm a).comp (measurable_id.prodMk measurable_const)) hz (fun a=> 
        ⟨Classical.choose (hB a),fun x=> Classical.choose_spec (hB a) _⟩) hp
  change (∫⁻x,V x) ≤ scalarHeatVectorC p*(∫⁻x,U x)
  rw [←((coordinateSplit_preserving i).symm e).lintegral_comp hmV,
    ←((coordinateSplit_preserving i).symm e).lintegral_comp hmU]
  change (∫⁻z:ℝ×Z,V (e.symm z) ∂(volume:Measure ℝ).prod volume) ≤ 
    scalarHeatVectorC p*(∫⁻z:ℝ×Z,U (e.symm z) ∂(volume:Measure ℝ).prod volume)
  have hMV:Measurable (fun z:ℝ×Z=>V (e.symm z)):=hmV.comp e.symm.measurable
  have hMU:Measurable (fun z:ℝ×Z=>U (e.symm z)):=hmU.comp e.symm.measurable
  rw [lintegral_prod_symm (fun z:ℝ×Z=>V (e.symm z)) hMV.aemeasurable,lintegral_prod_symm (fun z:ℝ×Z=>U (e.symm z)) hMU.aemeasurable]
  rw [←lintegral_const_mul _ hMU.lintegral_prod_left']
  exact lintegral_mono_ae hSlicePay

end
end Directional

end

/-! ## Directional.SmoothLPVector -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000

def axisVectorC (p:ℝ):ℝ≥0∞:=(dyadicAxisFamily (1:ℝ) (fun _:Unit=> unitRadius)).vectorC p
lemma axisVectorC_finite {p:ℝ}(hp:1 < p):axisVectorC p≠⊤:=
  (dyadicAxisFamily (1:ℝ) (fun _:Unit=> unitRadius)).vectorC_finite hp
def annularEnvelope (P:AnnularSmoothSymbol):ℝ:=Classical.choose (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)
lemma annularEnvelope_pos (P:AnnularSmoothSymbol):0 < annularEnvelope P:=
  (Classical.choose_spec (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)).1
lemma annularEnvelope_bound (P:AnnularSmoothSymbol)(s:ℝ):
    ‖schwartzInv (annularDividerSchwartz P) s‖*(1+|s|)^2 ≤ annularEnvelope P:=by
  unfold annularEnvelope
  simpa only [Real.norm_eq_abs] using
    (Classical.choose_spec (schwartz_one_add_decay (schwartzInv (annularDividerSchwartz P)) 2)).2 s
def smoothLPC (P:AnnularSmoothSymbol)(p:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (annularEnvelope P)*16)^p*axisVectorC p*scalarHeatVectorC p
lemma smoothLPC_finite (P:AnnularSmoothSymbol){p:ℝ}(hp:1 < p):smoothLPC P p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) (axisVectorC_finite hp)) (scalarHeatVectorC_finite hp)

theorem scalar_scaledLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(S:Finset ℤ)
    (f:I → ℝ → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}
    (hM:∀a x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2))^(p/2)) ≤ 
      smoothLPC P p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let g:S×I → ℝ → ℂ:=fun j=> scalarHeatDifference j.1.val (f j.2)
  have hg:∀i,Measurable (g i):=fun i=> scalarHeatDifference_measurable _ (hf i.2)
  have hG:∀i x,‖g i x‖ ≤ 2*M:=by
    intro i x
    unfold g scalarHeatDifference
    exact (norm_sub_le _ _).trans ((add_le_add (scalarHeat_bound _ (hM i.2) x) (scalarHeat_bound _ (hM i.2) x)).trans_eq (by ring))
  let K:=schwartzInv (annularDividerSchwartz P)
  let r:S×I → PosRadius:=fun i=> dyadicRadius i.1.val
  have hA:=axisSchwartzConv_vector r (1:ℝ) (fun _=> K) (annularEnvelope_pos P).le
    (fun _ s=> annularEnvelope_bound P s) g hg hG hp
  have hH:=scalar_heatDifference_vector_Lp S f hf hi (fun a=> ⟨M,hM a⟩) hp
  have he:∀x:ℝ,(∑i:S×I,ENNReal.ofReal (‖axisSchwartzConv (r i) (1:ℝ) K (g i) x‖^2))=
      ∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2):=by
    intro x
    rw [Fintype.sum_prod_type]
    have h:∀j:S,∀a:I,axisSchwartzConv (r (j,a)) (1:ℝ) K (g (j,a)) x=scaledLP P j.val (f a) x:=by
      intro j a
      exact congrFun (scaledLP_eq_heat P j.val (hf a) (hi a)).symm x
    simp_rw [h]
    exact Finset.sum_attach S (fun j:ℤ=> ∑a:I,ENNReal.ofReal (‖scaledLP P j (f a) x‖^2))
  have he':∀x:ℝ,(∑i:S×I,ENNReal.ofReal (‖g i x‖^2))=
      ∑j∈S,∑a,ENNReal.ofReal (‖scalarHeatDifference j (f a) x‖^2):=by
    intro x
    rw [Fintype.sum_prod_type]
    unfold g
    exact Finset.sum_attach S (fun j:ℤ=> ∑a:I,ENNReal.ofReal (‖scalarHeatDifference j (f a) x‖^2))
  simp_rw [he,he'] at hA
  have hC:(dyadicAxisFamily (1:ℝ) r).vectorC p=axisVectorC p:=rfl
  rw [hC] at hA
  refine hA.trans ((mul_le_mul_right hH _).trans_eq ?_)
  unfold smoothLPC
  ring

variable {n:ℕ}
def coordinateLP (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ):EVec (n+1) → ℂ:=
  axisSchwartzConv (dyadicRadius j) (EuclideanSpace.single i 1) (schwartzInv P.φ) f
lemma coordinateLP_measurable (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f):Measurable (coordinateLP P i j f):=axisSchwartzConv_measurable _ _ _ hf
lemma coordinateLP_integrable (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (coordinateLP P i j f):=axisSchwartzConv_integrable _ _ _ hf hi
lemma coordinateLP_bound (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖coordinateLP P i j f x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖):=axisSchwartzConv_bound _ _ _ hf hM x
lemma coordinateLP_continuous (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (coordinateLP P i j f):=axisSchwartzConv_continuous _ _ _ hf hM
lemma coordinateLP_fourier (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ){f:EVec (n+1) → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (coordinateLP P i j f) ξ=P.φ ((dyadicRadius j).val*ξ i)*𝓕 f ξ:=by
  unfold coordinateLP
  rw [axisSchwartzConv_fourier _ _ _ hf hi,schwartzInv_fourier]
  simp [EuclideanSpace.inner_single_left]
lemma coordinateLP_chart (P:AnnularSmoothSymbol)(i:Fin (n+1))(j:ℤ)(f:EVec (n+1) → ℂ)(x:ℝ)(z:Fin n → ℝ):
    coordinateLP P i j f ((coordinateSplit i).symm (x,z))=
      scaledLP P j (fun y=> f ((coordinateSplit i).symm (y,z))) x:=by
  unfold coordinateLP scaledLP
  rw [axisSchwartzConv_apply,axisSchwartzConv_apply]
  simp_rw [coordinateSplit_symm_sub,smul_eq_mul,mul_one]

/-- The actual smooth dyadic LP vector estimate for any coordinate and
all 1 < p < ∞. The proof is the genuine scalar Gaussian LP transfer and
the physical coordinate Fubini disintegration. -/
theorem coordinateLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(i:Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}
    (hM:∀a x,‖f a x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑a,ENNReal.ofReal (‖coordinateLP P i j (f a) x‖^2))^(p/2)) ≤ 
      smoothLPC P p*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  let X:=EVec (n+1)
  let Z:=Fin n → ℝ
  let e:=coordinateSplit i
  let F:I → ℝ×Z → ℂ:=fun a z=> f a (e.symm z)
  let V:X → ℝ≥0∞:=fun x=> (∑j∈S,∑a,ENNReal.ofReal (‖coordinateLP P i j (f a) x‖^2))^(p/2)
  let U:X → ℝ≥0∞:=fun x=> (∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)
  have hmV:Measurable V:=(Finset.measurable_sum _ (fun j _=> Finset.univ.measurable_sum
    (fun a _=> ((coordinateLP_measurable P i j (hf a)).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmU:Measurable U:=(Finset.univ.measurable_sum (fun a _=> ((hf a).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hFm:∀a,Measurable (F a):=fun a=> (hf a).comp e.symm.measurable
  have hFi:∀a,Integrable (F a) ((volume:Measure ℝ).prod (volume:Measure Z)):=fun a=> 
    ((coordinateSplit_preserving i).symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 (hi a)
  have hSlice:∀ᵐz:Z ∂volume,∀a,Integrable (fun x:ℝ=> F a (x,z)) volume:=
    ae_all_iff.mpr fun a=> (hFi a).prod_left_ae
  have hV:∀z:Z,∀x:ℝ,V (e.symm (x,z))=
      (∑j∈S,∑a,ENNReal.ofReal (‖scaledLP P j (fun y=> F a (y,z)) x‖^2))^(p/2):=by
    intro z x
    unfold V
    dsimp [e]
    simp_rw [coordinateLP_chart]
    rfl
  have hSlicePay:∀ᵐz:Z ∂volume,(∫⁻x:ℝ,V (e.symm (x,z))) ≤ smoothLPC P p*(∫⁻x:ℝ,U (e.symm (x,z))):=by
    filter_upwards [hSlice] with z hz
    simp_rw [hV z]
    exact scalar_scaledLP_vector P S (fun a x=> F a (x,z)) (fun a=> (hFm a).comp (measurable_id.prodMk measurable_const))
      hz (fun a x=> hM _ _) hp
  change (∫⁻x,V x) ≤ smoothLPC P p*(∫⁻x,U x)
  rw [←((coordinateSplit_preserving i).symm e).lintegral_comp hmV,
    ←((coordinateSplit_preserving i).symm e).lintegral_comp hmU]
  change (∫⁻z:ℝ×Z,V (e.symm z) ∂(volume:Measure ℝ).prod volume) ≤ 
    smoothLPC P p*(∫⁻z:ℝ×Z,U (e.symm z) ∂(volume:Measure ℝ).prod volume)
  have hMV:Measurable (fun z:ℝ×Z=> V (e.symm z)):=hmV.comp e.symm.measurable
  have hMU:Measurable (fun z:ℝ×Z=> U (e.symm z)):=hmU.comp e.symm.measurable
  rw [lintegral_prod_symm (fun z:ℝ×Z=> V (e.symm z)) hMV.aemeasurable,
    lintegral_prod_symm (fun z:ℝ×Z=> U (e.symm z)) hMU.aemeasurable,←lintegral_const_mul _ hMU.lintegral_prod_left']
  exact lintegral_mono_ae hSlicePay

end
end Directional

end

/-! ## Directional.ProductVectorKernel -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

lemma productAxisAverage_bound {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius){f:V → ℝ≥0∞}
    {M:ℝ≥0∞}(hM:∀x,f x ≤ M)(x:V):productAxisAverage u r f x ≤ M:=
  (lintegral_mono (fun _=> hM _)).trans_eq (by simp)
lemma productAxisAverage_zero (u:Fin 0 → V)(r:Fin 0 → PosRadius)(f:V → ℝ≥0∞)(x:V):
    productAxisAverage u r f x=f x:=by
  unfold productAxisAverage
  simp

/-- Actual tensor probability vector bound, by repeated genuine
one-direction positive kernel estimates. Every input may have different
physical widths in every coordinate. -/
theorem productAxisAverage_vector {I:Type*}[Fintype I](n:ℕ)(u:Fin n → V)(r:I → Fin n → PosRadius)
    (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x ≤ M)(hMt:M≠⊤)
    {p:ℝ}(hp:1 < p):
    (∫⁻x,(genericVectorSq (fun i=> productAxisAverage u (r i) (f i)) x)^(p/2)) ≤ 
      (axisVectorC p)^n*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  induction n with
  |zero =>
    have he:(fun i=>productAxisAverage u (r i) (f i))=f:=funext fun i=>funext (productAxisAverage_zero u (r i) (f i))
    rw [he,pow_zero,one_mul]
  |succ n ih => 
    let U:=fun k:Fin n=> u k.succ
    let R:=fun (i:I) (k:Fin n)=> (r i k.succ)
    let g:=fun i=> productAxisAverage U (R i) (f i)
    have hg:∀i,Measurable (g i):=fun i=> productAxisAverage_measurable U (R i) (hf i)
    have hG:∀i x,g i x ≤ M:=fun i x=> productAxisAverage_bound U (R i) (hM i) x
    have h:=ih U R
    let P:=dyadicAxisFamily (u 0) (fun i=> (r i 0))
    have hOuter:=P.vector_all_p g hg hG hMt hp
    have he:∀i x,productAxisAverage u (r i) (f i) x=P.T i (g i) x:=fun i x=> 
      productAxisAverage_succ u (r i) (f i) (hf i) x
    have hEq:(fun i=> productAxisAverage u (r i) (f i))=(fun i=> P.T i (g i)):=funext fun i=> funext (he i)
    rw [hEq]
    have hC:P.vectorC p=axisVectorC p:=rfl
    rw [hC] at hOuter
    refine hOuter.trans ((mul_le_mul_right h _).trans_eq ?_)
    rw [pow_succ]
    ring

variable {d:ℕ}
/-- Diagonal normalization is an actual sum in the given orthonormal
coordinate space, not a formal determinant factor. -/
def diagonalShift (r:Fin d → PosRadius)(z:EVec d):EVec d:=
  ∑i,((r i).val*z i)•EuclideanSpace.single i (1:ℝ)
lemma diagonalShift_coord (r:Fin d → PosRadius)(z:EVec d)(i:Fin d):
    diagonalShift r z i=(r i).val*z i:=by
  unfold diagonalShift
  have h:=map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin d=>ℝ) i)
    (fun j:Fin d=>((r j).val*z j)•EuclideanSpace.single j (1:ℝ)) Finset.univ
  change (∑j:Fin d,((r j).val*z j)•EuclideanSpace.single j (1:ℝ)) i=
    (∑j:Fin d,((r j).val*z j)*(EuclideanSpace.single j (1:ℝ)) i) at h
  rw [h,Finset.sum_eq_single i]
  · simp [PiLp.ofLp_single,Pi.single_apply]
  · intro j hj hji
    simp [PiLp.ofLp_single,Pi.single_apply,hji,hji.symm]
  · simp
lemma diagonalShift_measurable (r:Fin d → PosRadius):Measurable (diagonalShift r):=
  Finset.univ.measurable_sum (fun i _=> (((measurable_pi_apply i).comp
    ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).measurable).const_mul _).smul_const _)
lemma diagonalShift_inner (r:Fin d → PosRadius)(z ξ:EVec d):
    ⟪diagonalShift r z,ξ⟫=⟪z,diagonalShift r ξ⟫:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [diagonalShift_coord,RCLike.inner_apply',RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def rectSchwartzConv (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ)(f:EVec d → ℂ):EVec d → ℂ:=
  shiftConvolution volume (K:EVec d → ℂ) (diagonalShift r) f
lemma rectSchwartzConv_measurable (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}(hf:Measurable f):
    Measurable (rectSchwartzConv r K f):=by
  unfold rectSchwartzConv shiftConvolution
  have hm:Measurable (fun z:EVec d×EVec d=> K z.2*f (z.1-diagonalShift r z.2)):=
    (K.continuous.measurable.comp measurable_snd).mul (hf.comp (measurable_fst.sub
      ((diagonalShift_measurable r).comp measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
lemma rectSchwartzConv_continuous (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (rectSchwartzConv r K f):=
  shiftConvolution_continuous _ K.integrable (diagonalShift_measurable r) hf hM
lemma rectSchwartzConv_integrable (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (rectSchwartzConv r K f):=
  shiftConvolution_integrable _ K.continuous.measurable K.integrable (diagonalShift_measurable r) hf hi
lemma rectSchwartzConv_bound (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec d):
    ‖rectSchwartzConv r K f x‖ ≤ M*(∫z:EVec d,‖K z‖):=
  shiftConvolution_bound _ K _ f K.integrable (diagonalShift_measurable r) hf hM x
lemma rectSchwartzConv_fourier (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:EVec d):
    𝓕 (rectSchwartzConv r K f) ξ=𝓕 (K:EVec d → ℂ) (diagonalShift r ξ)*𝓕 f ξ:=by
  unfold rectSchwartzConv
  rw [actual_shiftConvolution_fourier _ K.continuous.measurable K.integrable (diagonalShift_measurable r) hf hi]
  congr 1
  unfold shiftMultiplier
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [diagonalShift_inner,mul_comm,smul_eq_mul]

lemma productProfile_radial (z:EVec d):
    ENNReal.ofReal (((1+‖z‖)^(2*d:ℕ))⁻¹) ≤ 
      productProfile (((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) z):=by
  have hP:0 < 1+‖z‖:=by positivity
  have hCoord:∀i:Fin d,|z i| ≤ ‖z‖:=fun i=> by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) z i
  unfold productProfile
  calc
    _=∏i:Fin d,ENNReal.ofReal (((1+‖z‖)^2)⁻¹):=by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [inv_pow,←pow_mul]
    _ ≤ _:=by
      apply Finset.prod_le_prod'
      intro i hi
      change ENNReal.ofReal (((1+‖z‖)^2)⁻¹)≤ ENNReal.ofReal (((1+|z i|)^2)⁻¹)
      have hQ:(1+|z i|)^2≤(1+‖z‖)^2:=pow_le_pow_left₀ (by positivity) (by linarith [hCoord i]) _
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (by positivity) (by positivity)).mpr hQ)

/-- True product-Schwartz kernel estimate with independently scaled axes,
obtained by normalized probability domination on the parameter space. -/
theorem rectSchwartzConv_majorant (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){C:ℝ}
    (hC:0 ≤ C)(hK:∀z,‖K z‖*(1+‖z‖)^(2*d:ℕ) ≤ C){f:EVec d → ℂ}(hf:Measurable f)(x:EVec d):
    ENNReal.ofReal ‖rectSchwartzConv r K f x‖ ≤ 
      (ENNReal.ofReal C*(16:ℝ≥0∞)^d)*productAxisAverage
        (fun i=> -EuclideanSpace.single i (1:ℝ)) r (fun y=> ENNReal.ofReal ‖f y‖) x:=by
  let e:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  let F:=fun y:EVec d=> ENNReal.ofReal ‖f y‖
  let h:=fun z:Fin d → ℝ=> F (x+∑i,((r i).val*z i)•(-EuclideanSpace.single i (1:ℝ)))
  have hmF:Measurable F:=hf.norm.ennreal_ofReal
  have hmH:Measurable h:=hmF.comp (measurable_const.add (Finset.univ.measurable_sum
    (fun i _=> ((measurable_pi_apply i).const_mul _).smul_const _)))
  unfold rectSchwartzConv shiftConvolution
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hShift:∀z:EVec d,x-diagonalShift r z=x+∑i,((r i).val*(e z i))•(-EuclideanSpace.single i (1:ℝ)):=by
    intro z
    unfold diagonalShift
    simp_rw [smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl
  have hPt:∀z:EVec d,‖K z*f (x-diagonalShift r z)‖ₑ ≤ 
      ENNReal.ofReal C*(productProfile (e z)*h (e z)):=by
    intro z
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),hShift]
    change ENNReal.ofReal ‖K z‖*h (e z) ≤ _
    rw [←mul_assoc]
    apply mul_le_mul_left
    refine le_trans ?_ (mul_le_mul_right (productProfile_radial z) _)
    rw [←ENNReal.ofReal_mul hC,←div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (hK z))
  refine (lintegral_mono hPt).trans ?_
  have hm:Measurable (fun z:Fin d → ℝ=> ENNReal.ofReal C*(productProfile z*h z)):=
    measurable_const.mul ((productProfile_measurable d).mul hmH)
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).lintegral_comp hm,
    lintegral_const_mul _ (f:=fun z=>productProfile z*h z) ((productProfile_measurable d).mul hmH)]
  refine (mul_le_mul_right (productProfile_lintegral d h hmH) _).trans_eq ?_
  rw [←mul_assoc]
  rfl

theorem rectSchwartzConv_vector {I:Type*}[Fintype I](r:I → Fin d → PosRadius)(K:I → SchwartzMap (EVec d) ℂ)
    {C:ℝ}(hC:0 ≤ C)(hK:∀i z,‖K i z‖*(1+‖z‖)^(2*d:ℕ) ≤ C)
    (f:I → EVec d → ℂ)(hf:∀i,Measurable (f i)){M:ℝ}(hM:∀i x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2))^(p/2)) ≤ 
      (ENNReal.ofReal C*(16:ℝ≥0∞)^d)^p*(axisVectorC p)^d*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let g:=fun i (x:EVec d)=> ENNReal.ofReal ‖f i x‖
  let A:=ENNReal.ofReal C*(16:ℝ≥0∞)^d
  let u:=fun i:Fin d=> -EuclideanSpace.single i (1:ℝ)
  let T:=fun i=> productAxisAverage u (r i) (g i)
  have hg:∀i,Measurable (g i):=fun i=> (hf i).norm.ennreal_ofReal
  have hmT:∀i,Measurable (T i):=fun i=> productAxisAverage_measurable u (r i) (hg i)
  have hG:∀i x,g i x ≤ ENNReal.ofReal M:=fun i x=> ENNReal.ofReal_le_ofReal (hM i x)
  have h:=productAxisAverage_vector d u r g hg hG ENNReal.ofReal_ne_top hp
  have hPt:∀x,(∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2))^(p/2) ≤ 
      A^p*(genericVectorSq T x)^(p/2):=by
    intro x
    have hPay:∀i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2) ≤ A^2*(T i x)^2:=by
      intro i
      rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
      exact pow_le_pow_left' (rectSchwartzConv_majorant (r i) (K i) hC (hK i) (hf i) x) _
    have hS:∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2) ≤ A^2*genericVectorSq T x:=by
      unfold genericVectorSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=> hPay i)
    refine (ENNReal.rpow_le_rpow hS (by positivity:0 ≤ p/2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      show (2:ℕ)*(p/2)=p by push_cast;ring]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((genericVectorSq_measurable hmT).pow_const _)]
  refine (mul_le_mul_right h _).trans_eq ?_
  unfold A g genericVectorSq
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  ring

end
end Directional

end

/-! ## Directional.TensorSmoothLP -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1900000

-- The broader annular cutoff is one everywhere on the support of the
-- original dyadic profile, and still vanishes in a neighborhood of zero.
def wideOuterBump:ContDiffBump (0:ℝ):=⟨2,4,by norm_num,by norm_num⟩
def wideInnerBump:ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩
def bufferCutoff (x:ℝ):ℂ:=(wideOuterBump x:ℂ)*(1-(wideInnerBump x:ℂ))
lemma bufferCutoff_smooth:ContDiff ℝ ∞ bufferCutoff:=by
  unfold bufferCutoff
  have hA:ContDiff ℝ ∞ (fun x:ℝ=> (wideOuterBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp wideOuterBump.contDiff
  have hB:ContDiff ℝ ∞ (fun x:ℝ=> (wideInnerBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp wideInnerBump.contDiff
  exact hA.mul (contDiff_const.sub hB)
lemma bufferCutoff_one {x:ℝ}(h1:1/2 ≤ |x|)(h2:|x| ≤ 2):bufferCutoff x=1:=by
  have hA:wideOuterBump x=1:=wideOuterBump.one_of_mem_closedBall
    (by simpa [wideOuterBump,Metric.mem_closedBall,Real.dist_eq] using h2)
  have hB:wideInnerBump x=0:=wideInnerBump.zero_of_le_dist (by simpa [wideInnerBump,Real.dist_eq] using h1)
  simp [bufferCutoff,hA,hB]
lemma bufferCutoff_zero_small {x:ℝ}(hx:|x| ≤ 1/4):bufferCutoff x=0:=by
  have h:wideInnerBump x=1:=wideInnerBump.one_of_mem_closedBall
    (by simpa [wideInnerBump,Metric.mem_closedBall,Real.dist_eq] using hx)
  simp [bufferCutoff,h]
lemma bufferCutoff_zero_large {x:ℝ}(hx:4 ≤ |x|):bufferCutoff x=0:=by
  have h:wideOuterBump x=0:=wideOuterBump.zero_of_le_dist (by simpa [wideOuterBump,Real.dist_eq] using hx)
  simp [bufferCutoff,h]
lemma bufferCutoff_compact:HasCompactSupport bufferCutoff:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-4:ℝ)) (b:=4))
  intro x hx
  by_contra h
  exact hx (bufferCutoff_zero_large (lt_of_not_ge (fun H=> h (abs_le.mp H))).le)
def bufferAnnularSymbol:AnnularSmoothSymbol where
  φ:=smoothCompactSchwartz bufferCutoff bufferCutoff_smooth bufferCutoff_compact
  compact:=bufferCutoff_compact
  zero_near:=⟨1/4,by norm_num,fun _ hx=> bufferCutoff_zero_small hx⟩
lemma basic_buffer_product (x:ℝ):basicAnnularSymbol.φ x*bufferAnnularSymbol.φ x=basicAnnularSymbol.φ x:=by
  change dyadicCutoff x*bufferCutoff x=dyadicCutoff x
  by_cases h1:|x| ≤ 1/2
  · simp [dyadicCutoff_zero_small h1]
  by_cases h2:2 ≤ |x|
  · simp [dyadicCutoff_zero_large h2]
  rw [bufferCutoff_one (by linarith [lt_of_not_ge h1]) (le_of_not_ge h2),mul_one]

variable {n:ℕ}
def tensorLP (P:AnnularSmoothSymbol):{m:ℕ} → (Fin m → Fin (n+1)) → (Fin m → ℤ) → (EVec (n+1) → ℂ) → EVec (n+1) → ℂ
  | 0,_,_,f=> f
  | m+1,u,j,f=> coordinateLP P (u 0) (j 0) (tensorLP P (fun i:Fin m=> u i.succ) (fun i:Fin m=> j i.succ) f)

lemma tensorLP_measurable (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f):Measurable (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hf
  |succ m ih =>  exact coordinateLP_measurable P _ _ (ih _ _)
lemma tensorLP_integrable (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f):Integrable (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hi
  |succ m ih =>  exact coordinateLP_integrable P _ _ (tensorLP_measurable P _ _ hf) (ih _ _)
lemma tensorLP_bound (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec (n+1)):
    ‖tensorLP P u j f x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖)^m:=by
  induction m generalizing x with
  |zero =>  simpa [tensorLP] using hM x
  |succ m ih => 
    refine (coordinateLP_bound P _ _ (tensorLP_measurable P _ _ hf) (fun y=> ih _ _ y) x).trans_eq ?_
    rw [pow_succ,mul_assoc]
lemma tensorLP_continuous (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (tensorLP P u j f):=by
  induction m with
  |zero =>  exact hf
  |succ m ih => 
    exact coordinateLP_continuous P _ _ (ih _ _) (tensorLP_bound P _ _ hf.measurable hM)
lemma tensorLP_fourier (P:AnnularSmoothSymbol){m:ℕ}(u:Fin m → Fin (n+1))(j:Fin m → ℤ)
    {f:EVec (n+1) → ℂ}(hf:Measurable f)(hi:Integrable f)(ξ:EVec (n+1)):
    𝓕 (tensorLP P u j f) ξ=(∏k,P.φ ((dyadicRadius (j k)).val*ξ (u k)))*𝓕 f ξ:=by
  induction m with
  |zero =>  simp [tensorLP]
  |succ m ih => 
    change 𝓕 (coordinateLP P (u 0) (j 0) (tensorLP P (fun k:Fin m=> u k.succ) (fun k:Fin m=> j k.succ) f)) ξ=_
    rw [coordinateLP_fourier P _ _ (tensorLP_measurable P _ _ hf) (tensorLP_integrable P _ _ hf hi),ih,
      Fin.prod_univ_succ,mul_assoc]

/-- Actual tensor rectangular LP, with an arbitrary number of genuine
coordinates and finite label sets. Independent Hilbert components are
propagated through the full tensor decomposition. -/
theorem tensorLP_vector {I:Type*}[Fintype I](P:AnnularSmoothSymbol)(m:ℕ)(u:Fin m → Fin (n+1))(S:Finset ℤ)
    (f:I → EVec (n+1) → ℂ)(hf:∀a,Measurable (f a))(hi:∀a,Integrable (f a)){M:ℝ}(hM:∀a x,‖f a x‖ ≤ M)
    {p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j:Fin m → S,∑a,ENNReal.ofReal (‖tensorLP P u (fun k=> (j k).val) (f a) x‖^2))^(p/2)) ≤ 
      (smoothLPC P p)^m*(∫⁻x,(∑a,ENNReal.ofReal (‖f a x‖^2))^(p/2)):=by
  induction m with
  |zero =>  simp [tensorLP]
  |succ m ih => 
    let U:=fun k:Fin m=> u k.succ
    let g:((Fin m → S)×I) → EVec (n+1) → ℂ:=fun t=> tensorLP P U (fun k=> (t.1 k).val) (f t.2)
    have hm:∀t,Measurable (g t):=fun t=> tensorLP_measurable P _ _ (hf t.2)
    have hig:∀t,Integrable (g t):=fun t=> tensorLP_integrable P _ _ (hf t.2) (hi t.2)
    have hBg:∀t x,‖g t x‖ ≤ M*(∫s:ℝ,‖schwartzInv P.φ s‖)^m:=fun t x=> tensorLP_bound P _ _ (hf t.2) (hM t.2) x
    have hInner:=ih U
    have hOuter:=coordinateLP_vector P (u 0) S g hm hig hBg hp
    have he:∀x:EVec (n+1),(∑j:Fin (m+1) → S,∑a,ENNReal.ofReal (‖tensorLP P u (fun k=> (j k).val) (f a) x‖^2))=
        ∑j∈S,∑t:((Fin m → S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j (g t) x‖^2):=by
      intro x
      let e:=Fin.consEquiv (fun _:Fin (m+1)=> S)
      rw [←Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      have hEq:∀j:S,∀l:Fin m → S,∀a:I,tensorLP P u (fun k=> (e (j,l) k).val) (f a) x=coordinateLP P (u 0) j.val (g (l,a)) x:=by
        intro j l a
        simp [tensorLP,e,Fin.consEquiv,g,U]
      simp_rw [hEq]
      have h0:∀j:S,(∑l:Fin m → S,∑a:I,ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g (l,a)) x‖^2))=
        ∑t:((Fin m → S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g t) x‖^2):=fun j=> (Fintype.sum_prod_type (fun t:((Fin m→S)×I)=>ENNReal.ofReal (‖coordinateLP P (u 0) j.val (g t) x‖^2))).symm
      simp_rw [h0]
      exact Finset.sum_attach S (fun j:ℤ=>∑t:((Fin m→S)×I),ENNReal.ofReal (‖coordinateLP P (u 0) j (g t) x‖^2))
    have he':∀x:EVec (n+1),(∑t:((Fin m → S)×I),ENNReal.ofReal (‖g t x‖^2))=
        ∑j:Fin m → S,∑a:I,ENNReal.ofReal (‖tensorLP P U (fun k=> (j k).val) (f a) x‖^2):=by
      intro x
      rw [Fintype.sum_prod_type]
    simp_rw [←he,he'] at hOuter
    refine hOuter.trans ((mul_le_mul_right hInner _).trans_eq ?_)
    rw [pow_succ]
    ring

end
end Directional

end

/-! ## Directional.RatioShapeOffsets -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def ratioOffset (Γ:Finset (CoordinatePair d))(j:Fin d→ℤ)(l:Γ→ℤ)(s:Γ):ℤ:=
  j s.val.val.2-j s.val.val.1-l s

lemma rectRatio_scaled (hd:0<d)(Γ:Finset (CoordinatePair d))(j:Fin d→ℤ)(l:Γ→ℤ)(ξ:EVec d):
    rectRatioSymbol hd Γ (ratioOffset Γ j l) (diagonalShift (fun i=>dyadicRadius (j i)) ξ)=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct hd Γ l ξ:=by
  unfold rectRatioSymbol rectCutoff
  simp_rw [diagonalShift_coord]
  change (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*_ = _
  congr 1
  unfold ratioProduct
  apply Finset.prod_congr rfl
  intro s hs
  unfold ratioFactor ratioOffset
  simp only [neg_neg,diagonalShift_coord,dyadicRadius]
  congr 2
  rw [←mul_neg, mul_div_mul_comm, ←mul_assoc]
  congr 1
  rw [←zpow_sub₀ (by norm_num: (2:ℝ)≠0), ←zpow_add₀ (by norm_num: (2:ℝ)≠0)]
  congr 1
  ring

lemma rectRatio_offset_window (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (h:rectRatioSymbol hd Γ o x≠0)(s:Γ):
    1/(16*(d:ℝ)) < (2:ℝ)^(o s) ∧ (2:ℝ)^(o s)<32*(d:ℝ):=by
  have hR:rectCutoff x≠0:=fun hR=>h (by simp [rectRatioSymbol,hR])
  have hP:ratioProduct hd Γ (fun s=> -o s) x≠0:=fun hP=>h (by simp [rectRatioSymbol,hP])
  have hF:ratioFactor hd s.val (-(o s)) x≠0:=by
    intro hF
    exact hP (Finset.prod_eq_zero (Finset.mem_univ s) hF)
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hx:=rectCutoff_support hR
  have hB:ratioBump hd ((2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2))≠0:=by
    intro hZ
    exact hF (by simpa [ratioFactor] using congrArg Complex.ofReal hZ)
  have hW:=ratioBump_nonzero_window hd hB
  rw [ratioLower,ratioUpper] at hW
  have hz:0<(2:ℝ)^(o s):=by positivity
  have hp:0< -x s.val.val.1/x s.val.val.2:=by
    have H:0<(2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2):=(by positivity:0<1/(4*(d:ℝ))).trans hW.1
    exact pos_of_mul_pos_right H hz.le
  have hr: -x s.val.val.1/x s.val.val.2=|x s.val.val.1|/|x s.val.val.2|:=by
    rw [←abs_of_pos hp,abs_div,abs_neg]
  rw [hr] at hW
  have h1:1/4 ≤ |x s.val.val.1|/|x s.val.val.2|:=by
    apply (le_div_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).1,(hx s.val.val.2).2]
  have h2:|x s.val.val.1|/|x s.val.val.2| ≤ 4:=by
    apply (div_le_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).2,(hx s.val.val.2).1]
  constructor
  · apply (div_lt_iff₀ (by positivity:0<16*(d:ℝ))).2
    have H:1/(4*(d:ℝ)) < (2:ℝ)^(o s)*4:=hW.1.trans_le (mul_le_mul_of_nonneg_left h2 hz.le)
    have hh:1 < ((2:ℝ)^(o s)*4)*(4*(d:ℝ)):=(div_lt_iff₀ (by positivity)).1 H
    convert hh using 1 <;> ring
  · have H: (2:ℝ)^(o s)*(1/4) < 8*(d:ℝ):=(mul_le_mul_of_nonneg_left h1 hz.le).trans_lt hW.2
    linarith

end
end Directional

end

/-! ## Directional.RatioShapesFinite -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def shapeRadius (d:ℕ):ℕ:=Nat.find (show ∃n:ℕ,32*(d:ℝ)<(2:ℝ)^n from pow_unbounded_of_one_lt _ (by norm_num))
lemma shapeRadius_spec (d:ℕ):32*(d:ℝ)<(2:ℝ)^(shapeRadius d):=
  Nat.find_spec (show ∃n:ℕ,32*(d:ℝ)<(2:ℝ)^n from pow_unbounded_of_one_lt _ (by norm_num))
abbrev ShapeIndex (Γ:Finset (CoordinatePair d)):Type:=
  Γ→↥(Finset.Icc (-(shapeRadius d:ℤ)) (shapeRadius d:ℤ))
def permittedOffsets (Γ:Finset (CoordinatePair d))(o:Γ→ℤ):Prop:=
  ∀s:Γ,o s∈Finset.Icc (-(shapeRadius d:ℤ)) (shapeRadius d:ℤ)
lemma rectRatio_permitted (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (hx:rectRatioSymbol hd Γ o x≠0):permittedOffsets Γ o:=by
  intro s
  have h:=rectRatio_offset_window hd Γ o x hx s
  have hU: (2:ℝ)^(o s) < (2:ℝ)^(shapeRadius d:ℤ):=h.2.trans (by simpa only [zpow_natCast] using shapeRadius_spec d)
  have hL: (2:ℝ)^(-(shapeRadius d:ℤ)) < (2:ℝ)^(o s):=by
    rw [zpow_neg,zpow_natCast]
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hh:0<16*(d:ℝ):=by positivity
    have H:16*(d:ℝ)<(2:ℝ)^shapeRadius d:=by
      have hdR:0<(d:ℝ):=by exact_mod_cast hd
      linarith [shapeRadius_spec d]
    exact ((inv_lt_inv₀ (by positivity) hh).2 H).trans_le (by simpa [one_div] using h.1.le)
  exact Finset.mem_Icc.mpr ⟨(zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hL |>.le,
    (zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hU |>.le⟩
def ratioShapeKernel (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ):SchwartzMap (EVec d) ℂ:=
  schwartzInv (rectRatioSchwartz hd Γ o)
lemma ratioShapeKernel_zero (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(ho:¬permittedOffsets Γ o):
    ratioShapeKernel hd Γ o=0:=by
  have hz:rectRatioSchwartz hd Γ o=0:=by
    ext x
    exact not_not.mp (fun h=>ho (rectRatio_permitted hd Γ o x h))
  ext x
  simp [ratioShapeKernel,hz,schwartzInv_apply,Real.fourierInv_eq']
def shapeEnvelope (hd:0<d)(Γ:Finset (CoordinatePair d)):ℝ:=
  1+∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
lemma shapeEnvelope_pos (hd:0<d)(Γ:Finset (CoordinatePair d)):0<shapeEnvelope hd Γ:=by
  unfold shapeEnvelope
  have h:0≤∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d)):=
    Finset.sum_nonneg (fun v _=>(Classical.choose_spec (schwartz_one_add_decay
      (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
  linarith
lemma shapeKernel_envelope (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d):
    ‖ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤ shapeEnvelope hd Γ:=by
  by_cases h:permittedOffsets Γ o
  · let v:ShapeIndex Γ:=fun s=>⟨o s,h s⟩
    let c:=fun v:ShapeIndex Γ=>Classical.choose (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
    have H:‖ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤ c v:=
      (Classical.choose_spec (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).2 x
    refine H.trans ((Finset.single_le_sum (f:=c) (fun v _=>(Classical.choose_spec
      (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
      (Finset.mem_univ v)).trans ?_)
    unfold shapeEnvelope
    dsimp [c]
    linarith
  · rw [ratioShapeKernel_zero hd Γ o h]
    simp only [SchwartzMap.zero_apply,norm_zero,zero_mul]
    exact (shapeEnvelope_pos hd Γ).le
def activeLabels (Γ:Finset (CoordinatePair d))(J:Finset (Γ→ℤ))(j:Fin d→ℤ):Finset (Γ→ℤ):=
  J.filter fun l=>permittedOffsets Γ (ratioOffset Γ j l)
lemma activeLabels_card (Γ:Finset (CoordinatePair d))(J:Finset (Γ→ℤ))(j:Fin d→ℤ):
    (activeLabels Γ J j).card≤ Fintype.card (ShapeIndex Γ):=by
  let e:(activeLabels Γ J j)→ShapeIndex Γ:=fun l s=>⟨ratioOffset Γ j l s,(Finset.mem_filter.mp l.property).2 s⟩
  have he:Function.Injective e:=by
    intro l l' h
    apply Subtype.ext
    funext s
    have H:=congrArg (fun v:ShapeIndex Γ=>(v s).val) h
    change ratioOffset Γ j l s=ratioOffset Γ j l' s at H
    unfold ratioOffset at H
    omega
  simpa using Fintype.card_le_of_injective e he
end
end Directional

end

/-! ## Directional.RatioRectOperator -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}
lemma dyadicCutoff_bound (x:ℝ):‖dyadicCutoff x‖≤1:=by
  rw [dyadicCutoff,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [dyadicBump.nonneg (x:=x),dyadicBump.le_one (x:=2*x)],by linarith [dyadicBump.nonneg (x:=2*x),dyadicBump.le_one (x:=x)]⟩
abbrev DSpace (n:ℕ):=EVec (n+1)

def rectBuffer (j:Fin (n+1)→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  tensorLP bufferAnnularSymbol id j f

def ratioRect (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  rectSchwartzConv (fun i=>dyadicRadius (j i)) (ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ j l)) f

lemma ratioRect_fourier (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (ratioRect Γ j l f) ξ=
      ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ)*𝓕 f ξ:=by
  unfold ratioRect
  rw [rectSchwartzConv_fourier _ _ hf hfi,ratioShapeKernel,schwartzInv_fourier]
  exact congrArg (·*𝓕 f ξ) (rectRatio_scaled (Nat.succ_pos n) Γ j l ξ)
lemma rectBuffer_fourier (j:Fin (n+1)→ℤ){f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (rectBuffer j f) ξ=(∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))*𝓕 f ξ:=
  tensorLP_fourier bufferAnnularSymbol id j hf hfi ξ
lemma ratioRect_buffer_symbol (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(ξ:DSpace n):
    ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ)*
      (∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ:=by
  rw [mul_right_comm,←Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _=>basic_buffer_product _)
lemma rectBuffer_symbol_real (j:Fin (n+1)→ℤ)(ξ:DSpace n):
    conj (∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))=(∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i)):=by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp [bufferCutoff]
lemma ratioRect_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f):Integrable (ratioRect Γ j l f):=
  rectSchwartzConv_integrable _ _ hf hfi
lemma ratioRect_measurable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f):Measurable (ratioRect Γ j l f):=
  rectSchwartzConv_measurable _ _ hf
lemma ratioRect_continuous (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤ M):Continuous (ratioRect Γ j l f):=
  rectSchwartzConv_continuous _ _ hf hM

lemma ratioRect_fourier_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (𝓕 (ratioRect Γ j l f)):=by
  have hM:∀ξ:DSpace n,‖(∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*ratioProduct (Nat.succ_pos n) Γ l ξ‖≤1:=by
    intro ξ
    rw [norm_mul,norm_prod]
    apply (mul_le_mul (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>dyadicCutoff_bound _))
      (ratioProduct_bound _ _ _ _) (norm_nonneg _) (Finset.prod_nonneg fun _ _=>zero_le_one)).trans
    simp
  apply hF.norm.mono' (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (ratioRect_integrable Γ j l hf hfi)).aestronglyMeasurable
  filter_upwards with ξ
  change ‖𝓕 (ratioRect Γ j l f) ξ‖≤‖𝓕 f ξ‖
  rw [ratioRect_fourier Γ j l hf hfi ξ,norm_mul]
  exact (mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)).trans_eq (one_mul _)

lemma ratioRect_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M):
    ratioRect Γ j l (rectBuffer j f)=ratioRect Γ j l f:=by
  have hB:Continuous (rectBuffer j f):=tensorLP_continuous bufferAnnularSymbol id j hf hM
  have hBi:Integrable (rectBuffer j f):=tensorLP_integrable bufferAnnularSymbol id j hf.measurable hfi
  have hBM:∀x,‖rectBuffer j f x‖≤ M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=tensorLP_bound bufferAnnularSymbol id j hf.measurable hM
  have hEq:𝓕 (ratioRect Γ j l (rectBuffer j f))=𝓕 (ratioRect Γ j l f):=by
    funext ξ
    rw [ratioRect_fourier Γ j l hB.measurable hBi,rectBuffer_fourier j hf.measurable hfi,
      ←mul_assoc,ratioRect_buffer_symbol,ratioRect_fourier Γ j l hf.measurable hfi]
  have hF' := ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hF'' :Integrable (𝓕 (ratioRect Γ j l (rectBuffer j f))) :=hEq.symm ▸ hF'
  rw [←(ratioRect_continuous Γ j l hB hBM).fourierInv_fourier_eq (ratioRect_integrable Γ j l hB.measurable hBi) hF'',
    ←(ratioRect_continuous Γ j l hf hM).fourierInv_fourier_eq (ratioRect_integrable Γ j l hf.measurable hfi) hF',hEq]

lemma ratioRect_pair_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f g:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (hg:Measurable g)(hgi:Integrable g):
    (∫x,g x*conj (ratioRect Γ j l f x))=∫x,rectBuffer j g x*conj (ratioRect Γ j l f x):=by
  have hR:=ratioRect_integrable Γ j l hf.measurable hfi
  have hRF:=ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hRc:=ratioRect_continuous Γ j l hf hM
  have hgiB:Integrable (rectBuffer j g):=tensorLP_integrable bufferAnnularSymbol id j hg hgi
  rw [←actual_fourier_parseval_pair hgi hR hRF hRc,←actual_fourier_parseval_pair hgiB hR hRF hRc]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [rectBuffer_fourier j hg hgi,ratioRect_fourier Γ j l hf.measurable hfi,map_mul,map_mul]
  have he:=congrArg conj (ratioRect_buffer_symbol Γ j l ξ)
  simp only [map_mul,rectBuffer_symbol_real] at he
  let A:=conj (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*conj (ratioProduct (Nat.succ_pos n) Γ l ξ)
  let B:=∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i)
  change A*B=A at he
  change 𝓕 g ξ*(A*conj (𝓕 f ξ))=B*𝓕 g ξ*(A*conj (𝓕 f ξ))
  calc
    _=𝓕 g ξ*(A*B)*conj (𝓕 f ξ):=by rw [he];ring
    _=_:=by ring
end
end Directional

end

/-! ## Directional.LineMajorantFourier -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}
def majorantBetaConv:ℝ→ℂ:=shiftConvolution volume (majorantBeta:ℝ→ℂ) id majorantBeta
lemma majorantBetaConv_integrable:Integrable majorantBetaConv:=
  shiftConvolution_integrable _ majorantBeta.continuous.measurable majorantBeta.integrable measurable_id majorantBeta.continuous.measurable majorantBeta.integrable
lemma majorantBetaConv_continuous:Continuous majorantBetaConv:=by
  apply shiftConvolution_continuous _ majorantBeta.integrable measurable_id majorantBeta.continuous (M:=1)
  intro x
  change ‖(majorantBump x:ℂ)‖≤1
  simpa [Real.norm_eq_abs,abs_of_nonneg majorantBump.nonneg] using majorantBump.le_one (x:=x)
lemma majorantBetaConv_fourier (x:ℝ):𝓕 majorantBetaConv x=(majorantK x)^2:=by
  unfold majorantBetaConv
  rw [actual_shiftConvolution_fourier _ majorantBeta.continuous.measurable majorantBeta.integrable measurable_id majorantBeta.continuous.measurable majorantBeta.integrable]
  rw [majorantK_fourier,pow_two]
  congr 1
  rw [shiftMultiplier,Real.fourier_eq']
  simp only [id_eq,smul_eq_mul,mul_comm]
lemma majorantBetaConv_zero {x:ℝ}(hx:1/8≤|x|):majorantBetaConv x=0:=by
  unfold majorantBetaConv shiftConvolution
  have h:∀y:ℝ,majorantBeta y*majorantBeta (x-y)=0:=by
    intro y
    by_cases hy:1/16≤|y|
    · change (majorantBump y:ℂ)*majorantBeta (x-y)=0
      rw [majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hy),Complex.ofReal_zero,zero_mul]
    have hxy:1/16≤|x-y|:=by
      have h:=abs_add_le (x-y) y
      rw [sub_add_cancel] at h
      linarith [lt_of_not_ge hy]
    change majorantBeta y*(majorantBump (x-y):ℂ)=0
    rw [majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hxy),Complex.ofReal_zero,mul_zero]
  simp_rw [id_eq,h]
  simp
lemma lineMajorant_fourier_compact {x:ℝ}(hx:1/8≤|x|):𝓕 (lineMajorant:ℝ→ℂ) x=0:=by
  have hK:Integrable (𝓕 majorantBetaConv):=by
    rw [funext majorantBetaConv_fourier]
    obtain ⟨M,hM,hB⟩:=majorantK.decay 0 0
    have H:Integrable (fun x=>majorantK x*majorantK x):=
      majorantK.integrable.bdd_mul_uniform majorantK.continuous.aestronglyMeasurable ⟨M,fun x=>by simpa using hB x⟩
    simpa [pow_two] using H
  have hI:=majorantBetaConv_continuous.fourierInv_fourier_eq majorantBetaConv_integrable hK
  have hEq: (lineMajorant:ℝ→ℂ)=fun x=>((2/majorantMass:ℝ)^2:ℂ)*𝓕 majorantBetaConv x:=by
    funext x
    rw [lineMajorant_apply,majorantBetaConv_fourier]
  rw [hEq,Real.fourier_eq']
  simp_rw [smul_eq_mul,mul_left_comm _ ((2/majorantMass:ℝ)^2:ℂ),integral_const_mul]
  have hQ: (∫v:ℝ,cexp (↑(-2*π*⟪v,x⟫)*I)*𝓕 majorantBetaConv v)=𝓕 (𝓕 majorantBetaConv) x:=by
    rw [Real.fourier_eq']
    rfl
  rw [hQ,←neg_neg x,←Real.fourierInv_eq_fourier_neg,hI,majorantBetaConv_zero (by simpa only [abs_neg] using hx),mul_zero]
lemma lineMajorant_symbol (r:PosRadius)(u:DSpace n)(ξ:DSpace n):
    shiftMultiplier volume (lineMajorant:ℝ→ℂ) (fun s=> (r.val*s)•u) ξ=
      𝓕 (lineMajorant:ℝ→ℂ) (r.val*⟪u,ξ⟫):=by
  rw [shiftMultiplier,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_eq_mul,real_inner_smul_left]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [mul_comm (lineMajorant s)]
  congr 2
  ring
end
end Directional

end

/-! ## Directional.LowLineKernel -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}
def lowLineSymbol (ξ:DSpace n):ℂ:=
  (∏i,(wideOuterBump (ξ i):ℂ))*𝓕 (lineMajorant:ℝ→ℂ) (∑i,ξ i)
lemma lowLineSymbol_smooth:ContDiff ℝ ∞ (@lowLineSymbol n):=by
  have hc (i:Fin (n+1)):ContDiff ℝ ∞ (fun ξ:DSpace n=>ξ i):=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin (n+1)=>ℝ) i).contDiff
  unfold lowLineSymbol
  apply ContDiff.mul
  · exact contDiff_prod (fun i _=>(Complex.ofRealCLM.contDiff.comp wideOuterBump.contDiff).comp (hc i))
  · exact (actualSchwartzFourier lineMajorant).smooth'.comp (ContDiff.sum (fun i _=>hc i))
lemma lowLineSymbol_compact:HasCompactSupport (@lowLineSymbol n):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:DSpace n) (4*Real.sqrt (n+1)))
  intro ξ hξ
  have hp:∀i:Fin (n+1),|ξ i|≤4:=by
    intro i
    by_contra H
    have hZ:wideOuterBump (ξ i)=0:=wideOuterBump.zero_of_le_dist (by simpa [wideOuterBump,Real.dist_eq] using (lt_of_not_ge H).le)
    exact hξ (by unfold lowLineSymbol;rw [Finset.prod_eq_zero (Finset.mem_univ i) (show (wideOuterBump (ξ i):ℂ)=0 by simp [hZ]),zero_mul])
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  change _ ≤ 4*√((n:ℝ)+1)
  have hS:∑i:Fin (n+1),‖ξ i‖^2≤16*(n+1:ℕ):=by
    calc
      _ ≤ ∑i:Fin (n+1),(16:ℝ):=Finset.sum_le_sum (fun i _=>by rw [Real.norm_eq_abs];nlinarith [hp i,abs_nonneg (ξ i)])
      _=_:=by simp [mul_comm]
  calc
    _≤√(16*(n+1:ℕ)):=Real.sqrt_le_sqrt hS
    _≤4*√((n:ℝ)+1):=by rw [Real.sqrt_mul (by norm_num:0≤(16:ℝ))];norm_num
def lowLineKernel (n:ℕ):SchwartzMap (DSpace n) ℂ:=
  schwartzInv (smoothCompactSchwartz lowLineSymbol lowLineSymbol_smooth lowLineSymbol_compact)

def coordRadius (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(i:Fin (n+1)):PosRadius:=
  ⟨r.val*u i,mul_pos r.property (hu i)⟩
def lowLine (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(f:DSpace n→ℂ):DSpace n→ℂ:=
  rectSchwartzConv (coordRadius r u hu) (lowLineKernel n) f
def smoothLine (r:PosRadius)(u:DSpace n)(f:DSpace n→ℂ):DSpace n→ℂ:=
  axisSchwartzConv r u lineMajorant f
def highLine (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(f:DSpace n→ℂ)(x:DSpace n):ℂ:=
  smoothLine r u f x-lowLine r u hu f x
def smoothLineSymbol (r:PosRadius)(u ξ:DSpace n):ℂ:=
  𝓕 (lineMajorant:ℝ→ℂ) (r.val*⟪u,ξ⟫)
def highLineSymbol (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):ℂ:=
  smoothLineSymbol r u ξ-lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)

lemma lowLineSymbol_scaled (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):
    lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)=
      (∏i,(wideOuterBump (r.val*u i*ξ i):ℂ))*smoothLineSymbol r u ξ:=by
  unfold lowLineSymbol smoothLineSymbol
  simp_rw [diagonalShift_coord,coordRadius]
  congr 2
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,Finset.mul_sum]
  have hEq : (∑ i, r.val*u.ofLp i*ξ.ofLp i) = ∑ i, r.val*(ξ.ofLp i*u.ofLp i) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hEq]

lemma highLineSymbol_detect (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1))
    (hH:highLineSymbol r u hu ξ≠0):∃s,ratioFactor (Nat.succ_pos n) s (l s) ξ=1:=by
  let z:=fun i:Fin (n+1)=>r.val*u i*ξ i
  have hs:|∑i,z i|≤1:=by
    have hNZ:smoothLineSymbol r u ξ≠0:=by
      intro hZ
      exact hH (by unfold highLineSymbol;rw [lowLineSymbol_scaled,hZ,mul_zero,sub_zero])
    have hG:|r.val*⟪u,ξ⟫|<1/8:=lt_of_not_ge (fun h=>hNZ (lineMajorant_fourier_compact h))
    have he:∑i,z i=r.val*⟪u,ξ⟫:=by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply,conj_trivial,Finset.mul_sum,z]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    rw [he]
    linarith
  have hMax:∃i:Fin (n+1),2 < |z i|:=by
    by_contra H
    push_neg at H
    have hOne:∀i:Fin (n+1),wideOuterBump (z i)=1:=fun i=>wideOuterBump.one_of_mem_closedBall
      (by simpa [wideOuterBump,Metric.mem_closedBall,Real.dist_eq] using H i)
    exact hH (by unfold highLineSymbol;rw [lowLineSymbol_scaled];change smoothLineSymbol r u ξ-(∏i,(wideOuterBump (z i):ℂ))*smoothLineSymbol r u ξ=0; simp [hOne])
  obtain ⟨i,hi⟩:=hMax
  obtain ⟨k,hk,hTop⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin (n+1))) (fun i=>|z i|) (Finset.univ_nonempty)
  have hT:2 < |z k|:=hi.trans_le (hTop i (Finset.mem_univ i))
  obtain ⟨a,b,hab,hb,hr1,hr2⟩:=dyadic_cancel_pair (Nat.succ_pos n) z (|z k|) hT (fun j=>hTop j (Finset.mem_univ j)) ⟨k,rfl⟩ hs
  let s:CoordinatePair (n+1):=⟨(a,b),hab⟩
  have hξ:ξ b≠0:=fun H=>hb (by simp [z,H])
  have hR:=dyadic_coordinate_ratio (Nat.succ_pos n) (hu a) (hu b) r.property hξ (hl s) ⟨hr1,hr2⟩
  refine ⟨s,?_⟩
  unfold ratioFactor
  rw [ratioBump_one _ hR,Complex.ofReal_one]
end
end Directional

end

/-! ## Directional.ComplexVectorDual -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Complex Finset Metric R324
open scoped ENNReal NNReal Topology Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

theorem generic_positive_vector_dual_compact {f:I→V→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤ B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→V→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∃R:ℝ,∀i x,x∉Metric.ball (0:V) R → g i x=0)→
      (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(genericVectorSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(genericVectorSq f x)^(p/2))≤ D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=genericVectorSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤ E:=genericVectorSq_le_bound hB
  have hmS:Measurable S:=genericVectorSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:V) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤ D^p:=by
    intro n
    let g:I→V→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤ E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_left (genericVectorSq_coord_bound f x i) _).trans ?_
        rw [generic_ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(genericVectorSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [genericVectorSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold genericVectorSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,genericVectorSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩ ⟨(n:ℝ)+1,fun i x hx=>by change x∉U n at hx; simp only [g, hx, false_and, if_false]⟩
    change (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(genericVectorSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤ D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let W:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (W n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone W:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [W,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [W,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,W n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:V))
      have hx:x∈U n:=by change dist x (0:V)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=W n x by unfold W;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>W k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [W,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold W
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n


/-- Genuine complex finite-vector norming by bounded measurable compact tests. -/
theorem generic_complex_vector_dual {f:I→V→ℂ}(hmf:∀i,Measurable (f i))
    {M:ℝ}(hM:0≤ M)(hB:∀i x,‖f i x‖≤ M){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:I→V→ℂ,(∀i,BoundedData volume (g i))→
      ENNReal.ofReal ‖∫x,∑i,f i x*conj (g i x)‖≤
      D*(∫⁻x,(∑i,ENNReal.ofReal (‖g i x‖^2))^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2))≤ D^p:=by
  have h:=generic_positive_vector_dual_compact (f:=fun i x=>ENNReal.ofReal ‖f i x‖)
    (fun i=>(hmf i).norm.ennreal_ofReal) (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top
    (fun i x=>ENNReal.ofReal_le_ofReal (hB i x)) hp D
  simp_rw [genericVectorSq,←ENNReal.ofReal_pow (norm_nonneg _)] at h
  apply h
  intro u hmu hBu hSupp
  obtain ⟨B,hBt,hUB⟩:=hBu
  obtain ⟨R,hR⟩:=hSupp
  let g:I→V→ℂ:=fun i x=>complexNormPhase (f i x)*((u i x).toReal:ℂ)
  have hU:∀i x,u i x≠⊤:=fun i x=>ne_top_of_le_ne_top hBt (hUB i x)
  have hmU:∀i,Measurable (fun x=>(u i x).toReal):=fun i=>(hmu i).ennreal_toReal
  have hmG:∀i,Measurable (g i):=fun i=>(complexNormPhase_measurable.comp (hmf i)).mul
    (Complex.continuous_ofReal.measurable.comp (hmU i))
  have hGN:∀i x,‖g i x‖≤(u i x).toReal:=by
    intro i x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) ENNReal.toReal_nonneg).trans_eq (one_mul _)
  have hUi:∀i,Integrable (fun x=>(u i x).toReal):=by
    intro i
    have hBound:Integrable ((Metric.ball (0:V) R).indicator (fun _=>B.toReal)):=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    apply hBound.mono' (hmU i).aestronglyMeasurable
    filter_upwards with x
    by_cases hx:x∈Metric.ball (0:V) R
    · rw [indicator_of_mem hx,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hBt (hUB i x)
    · rw [indicator_of_notMem hx,hR i x hx,ENNReal.toReal_zero,norm_zero]
  have hgI:∀i,Integrable (g i):=fun i=>(hUi i).mono' (hmG i).aestronglyMeasurable (Eventually.of_forall (hGN i))
  have hgD:∀i,BoundedData volume (g i):=fun i=>⟨hmG i,hgI i,B.toReal,ENNReal.toReal_nonneg,
    fun x=>(hGN i x).trans (ENNReal.toReal_mono hBt (hUB i x))⟩
  have he:∀i x,f i x*conj (g i x)=((‖f i x‖*(u i x).toReal:ℝ):ℂ):=
    fun i x=>complexNorming_pair _ ENNReal.toReal_nonneg
  have hI:∀i,Integrable (fun x=>‖f i x‖*(u i x).toReal):=by
    intro i
    apply ((hUi i).const_mul M).mono' ((hmf i).norm.mul (hmU i)).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by change ‖‖f i x‖*(u i x).toReal‖ ≤ M*(u i x).toReal; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)];exact mul_le_mul_of_nonneg_right (hB i x) ENNReal.toReal_nonneg)
  have hIS:Integrable (fun x=>∑i,‖f i x‖*(u i x).toReal):=integrable_finsetSum _ (fun i _=>hI i)
  have hG:=hTest g hgD
  simp_rw [he,←Complex.ofReal_sum] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hIS (Eventually.of_forall fun x=>Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)] at hG
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_toReal (hU _ _)] at hG
  refine hG.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>?_)) (div_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))) _)
  apply ENNReal.rpow_le_rpow _ (div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num))
  apply Finset.sum_le_sum
  intro i hi
  rw [ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_toReal (hU i x)]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hGN i x)) _

end
end Directional

end

/-! ## Directional.RatioBilinear -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
variable {V I:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
  [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)][Fintype I]

def complexVecSq (f:I→V→ℂ)(x:V):ℝ≥0∞:=∑i,ENNReal.ofReal (‖f i x‖^2)
lemma complexVecSq_measurable {f:I→V→ℂ}(hf:∀i,Measurable (f i)):Measurable (complexVecSq f):=
  Finset.univ.measurable_sum (fun i _=>((hf i).norm.pow_const 2).ennreal_ofReal)
lemma complexVecSq_eq (f:I→V→ℂ)(x:V):complexVecSq f x=
  genericVectorSq (fun i x=>ENNReal.ofReal ‖f i x‖) x:=by
  simp [complexVecSq,genericVectorSq,ENNReal.ofReal_pow (norm_nonneg _)]
theorem complex_vector_pair_holder (f g:I→V→ℂ)(hf:∀i,Measurable (f i))(hg:∀i,Measurable (g i))
    {p:ℝ}(hp:1<p):
    ENNReal.ofReal ‖∫x,∑i,g i x*conj (f i x)‖ ≤
      (∫⁻x,(complexVecSq f x)^(p/2))^(1/p)*
      (∫⁻x,(complexVecSq g x)^(p/(p-1)/2))^(1/(p/(p-1))):=by
  let q:=p/(p-1)
  have hq:1<q:= (lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hPoint:∀x:V,ENNReal.ofReal ‖(∑i,g i x*conj (f i x))‖≤
      (complexVecSq f x)^(1/2:ℝ)*(complexVecSq g x)^(1/2:ℝ):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    simp_rw [norm_mul,norm_conj,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _),complexVecSq_eq]
    rw [mul_comm]
    exact genericVectorSq_cauchy (fun i x=>ENNReal.ofReal ‖g i x‖) (fun i x=>ENNReal.ofReal ‖f i x‖) x
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hPt:∀x:V,‖(∑i,g i x*conj (f i x))‖ₑ≤
      ((complexVecSq f x)^(p/2))^(1/p)*((complexVecSq g x)^(q/2))^(1/q):=by
    intro x
    rw [←ofReal_norm,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show p/2*(1/p)=1/2 by field_simp [hp0.ne'] <;> ring,show q/2*(1/q)=1/2 by field_simp [hq0.ne'] <;> ring]
    exact hPoint x
  refine (lintegral_mono hPt).trans ?_
  exact measurableHolder_product volume ((complexVecSq_measurable hf).pow_const _) ((complexVecSq_measurable hg).pow_const _)
    (by positivity:0<1/p) (by positivity:0<1/q)
    (by unfold q;field_simp [hp0.ne',show p-1≠0 by linarith] <;> ring)
end
end Directional

end

/-! ## Directional.RatioRectEnergy -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000
variable {n:ℕ}
def rectFamilyC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (shapeEnvelope (Nat.succ_pos n) Γ)*(16:ℝ≥0∞)^(n+1))^p*
  (axisVectorC p)^(n+1)*(Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*
  (smoothLPC bufferAnnularSymbol p)^(n+1)

lemma rectBuffer_duplicate_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    (f:DSpace n→ℂ)(x:DSpace n):
    (∑b:J×(Fin (n+1)→S),ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ
      (fun i=>(b.2 i).val) b.1) then rectBuffer (fun i=>(b.2 i).val) f x else 0)‖^2)) ≤
      (Fintype.card (ShapeIndex Γ):ℝ≥0∞)*∑j:Fin (n+1)→S,ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2):=by
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let jj:=fun i=>(j i).val
  let a:=ENNReal.ofReal (‖rectBuffer jj f x‖^2)
  have he:∀l:J,ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ jj l) then rectBuffer jj f x else 0)‖^2)=
      if permittedOffsets Γ (ratioOffset Γ jj l) then a else 0:=by
    intro l
    split_ifs <;> simp [a]
  change (∑l:J,ENNReal.ofReal (‖(if permittedOffsets Γ (ratioOffset Γ jj l) then rectBuffer jj f x else 0)‖^2))≤_
  simp_rw [he]
  rw [Finset.univ_eq_attach J,Finset.sum_attach J (fun l=>if permittedOffsets Γ (ratioOffset Γ jj l) then a else 0)]
  rw [←Finset.sum_filter]
  change ((activeLabels Γ J jj).sum (fun _=>a))≤_
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast activeLabels_card Γ J jj) _

/-- Uniform joint rectangle energy, including exact finite active-shape
multiplicity, not dependent on the number of retained label cells. -/
theorem ratioRect_joint_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑b:J×(Fin (n+1)→S),ENNReal.ofReal (‖ratioRect Γ (fun i=>(b.2 i).val) b.1 f x‖^2))^(p/2)) ≤
     rectFamilyC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun b:I=>fun i=>(b.2 i).val
  let k:=fun b:I=>ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1)
  let g:I→DSpace n→ℂ:=fun b x=>if permittedOffsets Γ (ratioOffset Γ (j b) b.1) then rectBuffer (j b) f x else 0
  have hg:∀b,Measurable (g b):=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · simpa [g,h,rectBuffer] using tensorLP_measurable bufferAnnularSymbol id (j b) hf.measurable
    · simp [g,h]
  have hM0:0≤ M:=(norm_nonneg (f 0)).trans (hM 0)
  have hG:∀b x,‖g b x‖≤ M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=by
    intro b x
    unfold g
    split_ifs with h
    · exact tensorLP_bound bufferAnnularSymbol id (j b) hf.measurable hM x
    · simp only [norm_zero]
      positivity
  have he:∀b:I,rectSchwartzConv (fun i=>dyadicRadius (j b i)) (k b) (g b)=ratioRect Γ (j b) b.1 f:=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · have he:g b=rectBuffer (j b) f:=by funext x;simp [g,h]
      rw [he]
      exact ratioRect_buffer Γ (j b) b.1 hf hfi hF hM
    · have hz:k b=0:=ratioShapeKernel_zero _ _ _ h
      funext x
      unfold ratioRect
      change rectSchwartzConv _ (k b) (g b) x=rectSchwartzConv _ (k b) f x
      simp [hz,rectSchwartzConv,shiftConvolution]
  have H:=rectSchwartzConv_vector (fun (b:I) i=>dyadicRadius (j b i)) k (shapeEnvelope_pos _ _).le
    (fun b x=>shapeKernel_envelope _ _ _ x) g hg hG hp
  simp_rw [he] at H
  refine H.trans ?_
  have hDup:∀x:DSpace n,(∑b:I,ENNReal.ofReal (‖g b x‖^2))^(p/2)≤
      (Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2):=by
    intro x
    exact (ENNReal.rpow_le_rpow (rectBuffer_duplicate_energy Γ J S f x) (by linarith)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
  have hMeas:Measurable (fun x:DSpace n=>(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)):=
    (Finset.univ.measurable_sum (fun j _=> ((tensorLP_measurable bufferAnnularSymbol id (fun i=>(j i).val) hf.measurable).norm.pow_const 2).ennreal_ofReal)).pow_const _
  refine (mul_le_mul_right (lintegral_mono hDup) _).trans ?_
  rw [lintegral_const_mul _ hMeas]
  have hLP:=tensorLP_vector (I:=Unit) bufferAnnularSymbol (n+1) id S (fun _=>f)
    (fun _=>hf.measurable) (fun _=>hfi) (fun _=>hM) hp
  simp only [Fintype.sum_unique] at hLP
  have hpow:∀x:DSpace n,(ENNReal.ofReal (‖f x‖^2))^(p/2)=ENNReal.ofReal (‖f x‖^p):=by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith:0≤ p/2),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 2
    push_cast
    ring
  simp_rw [hpow] at hLP
  -- Only the RHS of hLP needs the last rewrite; recover the LP statement
  -- in its original square convention using the explicit scalar identity.
  have hL: (∫⁻x:DSpace n,(∑j:Fin (n+1)→S,ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)) ≤
      (smoothLPC bufferAnnularSymbol p)^(n+1)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=hLP
  refine (mul_le_mul_right (mul_le_mul_right hL _) _).trans_eq ?_
  unfold rectFamilyC
  ring
end
end Directional

end

/-! ## Directional.RatioRectSynthesis -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000
variable {n:ℕ}

def ratioRectSum (Γ:Finset (CoordinatePair (n+1)))(S:Finset ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ)(x:DSpace n):ℂ:=
  ∑j:Fin (n+1)→S,ratioRect Γ (fun i=>(j i).val) l f x

def ratioSquareC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  (rectFamilyC Γ p)^(1/p)*(smoothLPC bufferAnnularSymbol (p/(p-1)))^((n+1:ℕ))

lemma ratioRectSum_pair (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (g:J→DSpace n→ℂ)(hg:∀l,BoundedData volume (g l)):
    (∫x,∑l:J,g l x*conj (ratioRectSum Γ S l f x))=
      ∫x,∑b:J×(Fin (n+1)→S),rectBuffer (fun i=>(b.2 i).val) (g b.1) x*
        conj (ratioRect Γ (fun i=>(b.2 i).val) b.1 f x):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>ratioRect Γ (j b) b.1 f
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hi:∀b:I,Integrable (fun x=>g b.1 x*conj (H b x)):=by
    intro b
    have hI:=ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc : Integrable (fun x : DSpace n=>conj (H b x)) := by
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    simpa only [H,j,Complex.conjCLE_apply,mul_comm] using hIc.bdd_mul_uniform hm.aestronglyMeasurable ⟨N,hBd⟩
  have hi':∀b:I,Integrable (fun x=>G b x*conj (H b x)):=by
    intro b
    have hI:=ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc : Integrable (fun x : DSpace n=>conj (H b x)) := by
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    have hmG:=tensorLP_measurable bufferAnnularSymbol id (j b) hm
    have hBG:=tensorLP_bound bufferAnnularSymbol id (j b) hm hBd
    simpa only [H,G,j,rectBuffer,Complex.conjCLE_apply,mul_comm] using hIc.bdd_mul_uniform hmG.aestronglyMeasurable ⟨_,hBG⟩
  have hEq:∀x:DSpace n,(∑l:J,g l x*conj (ratioRectSum Γ S l f x))=
      ∑b:I,g b.1 x*conj (H b x):=by
    intro x
    simp only [ratioRectSum,map_sum,Finset.mul_sum,H,j]
    exact (Fintype.sum_prod_type (fun b:I=>g b.1 x*conj (ratioRect Γ (j b) b.1 f x))).symm
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun b _=>hi b),integral_finsetSum _ (fun b _=>hi' b)]
  exact Finset.sum_congr rfl (fun b _=>ratioRect_pair_buffer Γ (j b) b.1 hf hfi hF hM (hg b.1).1 (hg b.1).2.1)

/-- The actual finite dyadic-box square estimate, via exact Fourier
buffering, joint rectangle energy and measurable complex norming. -/
theorem ratioRectSum_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖ratioRectSum Γ S l f x‖^2))^(p/2)) ≤
      ((rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1)))*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p))^p:=by
  let F:=fun l:J=>ratioRectSum Γ S l f
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>ratioRect Γ (j b) b.1 f
  have hmH:∀b,Measurable (H b):=fun b=>ratioRect_measurable Γ (j b) b.1 hf.measurable
  have hMH:∀b:I,∃N:ℝ,0≤ N∧∀x,‖H b x‖≤ N:=by
    intro b
    refine ⟨M*(∫z:DSpace n,‖ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1) z‖),?_,?_⟩
    · have hM0:0≤ M:=(norm_nonneg (f 0)).trans (hM 0)
      positivity
    · exact fun x=>rectSchwartzConv_bound _ _ hf.measurable hM x
  let W:=fun b:I=>Classical.choose (hMH b)
  have hW:∀b,0≤ W b∧∀x,‖H b x‖≤ W b:=fun b=>Classical.choose_spec (hMH b)
  have hBF:∀l:J,∀x,‖F l x‖≤∑b:I,W b:=by
    intro l x
    unfold F ratioRectSum
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _=> (hW (l,j)).2 x)).trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f:=fun l:J=>∑j:Fin (n+1)→S,W (l,j))
      (fun l _=>Finset.sum_nonneg fun j _=>(hW (l,j)).1) (Finset.mem_univ l)
  have hmF:∀l,Measurable (F l):=fun l=>Finset.univ.measurable_sum (fun j _=>ratioRect_measurable Γ _ l hf.measurable)
  apply generic_complex_vector_dual hmF (Finset.sum_nonneg (fun b _=>(hW b).1)) hBF hp
  intro g hg
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hmG:∀b,Measurable (G b):=fun b=>tensorLP_measurable bufferAnnularSymbol id (j b) (hg b.1).1
  have hEq:‖∫x,∑l:J,F l x*conj (g l x)‖=‖∫x,∑l:J,g l x*conj (F l x)‖:=by
    have hEq':(fun x=>∑l:J,F l x*conj (g l x))=(fun x=>conj (∑l:J,g l x*conj (F l x))):=by
      funext x
      simp only [map_sum,map_mul,Complex.conj_conj]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [hEq',integral_conj,norm_conj]
  rw [hEq,ratioRectSum_pair Γ J S hf hfi hF hM g hg]
  refine (complex_vector_pair_holder H G hmH hmG hp).trans ?_
  have hH:=ratioRect_joint_energy Γ J S hf hfi hF hM hp
  have hMG:∀l:J,∃N:ℝ,0≤ N∧∀x,‖g l x‖≤ N:=fun l=>(hg l).2.2
  let N:=fun l:J=>Classical.choose (hMG l)
  have hN:∀l,0≤ N l∧∀x,‖g l x‖≤ N l:=fun l=>Classical.choose_spec (hMG l)
  have hB:∀l:J,∀x,‖g l x‖≤∑l:J,N l:=fun l x=>(hN l).2 x |>.trans
    (Finset.single_le_sum (fun l _=>(hN l).1) (Finset.mem_univ l))
  have hG:=tensorLP_vector bufferAnnularSymbol (n+1) id S g (fun l=>(hg l).1) (fun l=>(hg l).2.1) hB hq
  have hGe:∀x,complexVecSq G x=∑j:Fin (n+1)→S,∑l:J,ENNReal.ofReal (‖tensorLP bufferAnnularSymbol id (fun i=>(j i).val) (g l) x‖^2):=by
    intro x
    rw [complexVecSq,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  let A:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let B:=∫⁻x,(∑l:J,ENNReal.ofReal (‖g l x‖^2))^(q/2)
  have hH':(∫⁻x,complexVecSq H x^(p/2))≤ rectFamilyC Γ p*A:=hH
  have hG':(∫⁻x,complexVecSq G x^(q/2))≤(smoothLPC bufferAnnularSymbol q)^(n+1)*B:=by
    simp_rw [hGe]
    exact hG
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hH' (by positivity)) (ENNReal.rpow_le_rpow hG' (by positivity))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  change _= _ * B^(1/q)
  ring
end
end Directional

end

/-! ## Directional.RatioDyadicExhaustion -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}
def dyadicBox (N:ℕ):Finset ℤ:=(Finset.range (2*N+1)).image (fun j:ℕ=>-(N:ℤ)+(j:ℤ))
lemma dyadicBox_sum (N:ℕ)(x:ℝ):
    (∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x))=
      (dyadicBump ((2:ℝ)^(-(N:ℤ))*x):ℂ)-(dyadicBump ((2:ℝ)^((N:ℤ)+1)*x):ℂ):=by
  rw [Finset.univ_eq_attach,Finset.sum_attach (dyadicBox N) (fun j:ℤ=>dyadicCutoff ((2:ℝ)^j*x))]
  unfold dyadicBox
  rw [Finset.sum_image (fun j _ k _ h=>by omega)]
  rw [dyadicCutoff_telescope]
  have he:-(N:ℤ)+((2*N+1:ℕ):ℤ)=(N:ℤ)+1:=by omega
  rw [he]
lemma dyadicBox_sum_bound (N:ℕ)(x:ℝ):
    ‖∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x)‖≤1:=by
  rw [dyadicBox_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [dyadicBump.nonneg (x:=(2:ℝ)^(-(N:ℤ))*x),dyadicBump.le_one (x:=(2:ℝ)^((N:ℤ)+1)*x)],
    by linarith [dyadicBump.le_one (x:=(2:ℝ)^(-(N:ℤ))*x),dyadicBump.nonneg (x:=(2:ℝ)^((N:ℤ)+1)*x)]⟩
lemma dyadicBox_sum_eventually_one {x:ℝ}(hx:x≠0):
    ∀ᶠN:ℕ in atTop,(∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x))=1:=by
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (max |x| (2/|x|)) (by norm_num:1<(2:ℝ))
  refine Filter.eventually_atTop.2 ⟨N,fun m hm=>?_⟩
  have hp: (2:ℝ)^N≤(2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) hm
  have hA:|x|≤(2:ℝ)^m:=(le_max_left _ _).trans (hN.le.trans hp)
  have hB:2/|x|≤(2:ℝ)^m:=(le_max_right _ _).trans (hN.le.trans hp)
  have h1:|((2:ℝ)^(-(m:ℤ))*x)|≤1:=by
    rw [abs_mul,abs_of_nonneg (by positivity),zpow_neg,zpow_natCast,inv_mul_eq_div,div_le_one (by positivity)]
    exact hA
  have h2:2≤|((2:ℝ)^((m:ℤ)+1)*x)|:=by
    rw [abs_mul,abs_of_nonneg (by positivity),zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast,zpow_one]
    have H:2≤(2:ℝ)^m*|x|:=(div_le_iff₀ (abs_pos.mpr hx)).1 hB
    nlinarith
  rw [dyadicBox_sum,dyadicBump_one h1,dyadicBump_zero h2]
  norm_num

def rectBoxMultiplier (N:ℕ)(ξ:DSpace n):ℂ:=
  ∏i,∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*ξ i)
lemma rectBoxMultiplier_bound (N:ℕ)(ξ:DSpace n):‖rectBoxMultiplier N ξ‖≤1:=by
  unfold rectBoxMultiplier
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>dyadicBox_sum_bound N (ξ i))).trans_eq (by simp)
lemma rectBoxMultiplier_measurable (N:ℕ):Measurable (@rectBoxMultiplier n N):=
  Finset.univ.measurable_prod (fun i _=> Finset.univ.measurable_sum (fun j _=>
    dyadicCutoff_smooth.continuous.measurable.comp (((measurable_pi_apply i).comp
      ((MeasurableEquiv.toLp 2 ((Fin (n+1)) → ℝ)).symm).measurable).const_mul _)))
lemma rectBoxMultiplier_eventually_one {ξ:DSpace n}(h:∀i,ξ i≠0):
    ∀ᶠN:ℕ in atTop,rectBoxMultiplier N ξ=1:=by
  have h' :∀ᶠN:ℕ in atTop,∀i:Fin (n+1), (∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*ξ i))=1:=
    (Filter.eventually_all).2 (fun i=>dyadicBox_sum_eventually_one (h i))
  filter_upwards [h'] with N hN
  unfold rectBoxMultiplier
  simp_rw [hN]
  simp
lemma ae_coordinate_nonzero:∀ᵐξ:DSpace n ∂volume,∀i:Fin (n+1),ξ i≠0:=by
  apply (Filter.eventually_all).2
  intro i
  have h:=Measure.pi_eval_preimage_null (fun _:Fin (n+1)=>(volume:Measure ℝ)) (i:=i) (s:={0}) (measure_singleton (0:ℝ))
  have hE:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))
  have hM:MeasurableSet ((fun x:Fin (n+1)→ℝ=>x i) ⁻¹' ({0}:Set ℝ)):=
    (measurable_pi_apply i) (measurableSet_singleton _)
  have H:=hE.measure_preimage hM.nullMeasurableSet
  rw [show (volume:Measure (Fin (n+1)→ℝ))=Measure.pi (fun _:Fin (n+1)=>(volume:Measure ℝ)) from rfl,h] at H
  exact ae_iff.2 (by rw [show {a : DSpace n | ¬a i ≠ 0} = {a : DSpace n | a i = 0} from by ext a; simp]; exact H)

def ratioAct (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)
lemma ratioAct_freq_integrable (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  apply hF.bdd_mul_uniform (ratioProduct_measurable _ _ _).aestronglyMeasurable
    ⟨1,fun ξ=>ratioProduct_bound _ _ _ ξ⟩
lemma ratioAct_continuous (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):Continuous (ratioAct Γ l f):=by
  unfold ratioAct
  have hC:Continuous (𝓕 (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (ratioAct_freq_integrable Γ l hfi hF)
  rw [show (𝓕⁻ (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ))=(fun x=>𝓕 (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ) (-x)) from funext (Real.fourierInv_eq_fourier_neg _)]
  exact hC.comp continuous_neg
lemma ratioRectSum_freq (Γ:Finset (CoordinatePair (n+1)))(N:ℕ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (ratioRectSum Γ (dyadicBox N) l f) ξ=
      rectBoxMultiplier N ξ*(ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  rw [Real.fourier_eq']
  unfold ratioRectSum
  simp_rw [smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _=>?_)]
  swap
  · have hi:=ratioRect_integrable Γ (fun i=>(j i).val) l hf hfi
    apply hi.bdd_mul_uniform
    · exact (by fun_prop:Continuous (fun x:DSpace n=>cexp (↑(-2*π*⟪x,ξ⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun x=>by rw [Complex.norm_exp];simp⟩
  have he:∀j:Fin (n+1)→dyadicBox N,(∫x:DSpace n,cexp (↑(-2*π*⟪x,ξ⟫)*I)*ratioRect Γ (fun i=>(j i).val) l f x)=𝓕 (ratioRect Γ (fun i=>(j i).val) l f) ξ:=by
    intro j
    rw [Real.fourier_eq']
    rfl
  simp_rw [he,ratioRect_fourier Γ _ l hf hfi,mul_assoc,←Finset.sum_mul]
  rw [rectBoxMultiplier,Fintype.prod_sum]
lemma ratioRectSum_limit (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:DSpace n):
    Tendsto (fun N:ℕ=>ratioRectSum Γ (dyadicBox N) l f x) atTop (𝓝 (ratioAct Γ l f x)):=by
  have he:∀N,ratioRectSum Γ (dyadicBox N) l f=
      𝓕⁻ (fun ξ=>rectBoxMultiplier N ξ*(ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=by
    intro N
    have hi:Integrable (ratioRectSum Γ (dyadicBox N) l f):=integrable_finsetSum _ (fun j _=>ratioRect_integrable Γ _ l hf.measurable hfi)
    have hc:Continuous (ratioRectSum Γ (dyadicBox N) l f):=continuous_finsetSum _ (fun j _=>ratioRect_continuous Γ _ l hf hM)
    have hiF:Integrable (𝓕 (ratioRectSum Γ (dyadicBox N) l f)):=by
      rw [funext (ratioRectSum_freq Γ N l hf.measurable hfi)]
      exact (ratioAct_freq_integrable Γ l hfi hF).bdd_mul_uniform (rectBoxMultiplier_measurable N).aestronglyMeasurable
        ⟨1,fun ξ=>rectBoxMultiplier_bound N ξ⟩
    rw [←hc.fourierInv_fourier_eq hi hiF,funext (ratioRectSum_freq Γ N l hf.measurable hfi)]
  simp_rw [he,ratioAct,Real.fourierInv_eq',smul_eq_mul]
  apply tendsto_integral_of_dominated_convergence (bound:=fun ξ=>‖𝓕 f ξ‖)
  · intro N
    exact ((by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).measurable.mul
      ((rectBoxMultiplier_measurable N).mul (ratioProduct_measurable _ _ _ |>.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi).measurable))).aestronglyMeasurable
  · exact hF.norm
  · intro N
    filter_upwards with ξ
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul]
    exact (mul_le_mul (rectBoxMultiplier_bound N ξ)
      (mul_le_mul_of_nonneg_right (ratioProduct_bound _ _ _ ξ) (norm_nonneg _))
      (by positivity) zero_le_one).trans_eq (by simp)
  · filter_upwards [ae_coordinate_nonzero (n:=n)] with ξ hξ
    exact tendsto_const_nhds.congr' (by filter_upwards [rectBoxMultiplier_eventually_one hξ] with N hN; simp [hN])
end
end Directional

end

/-! ## Directional.InverseShiftConvolution -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {V P:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
  [MeasurableSpace P]
/-- Actual Fourier shift identity acting directly on an inverse-transform
representation; no spatial integrability of the receiver is assumed. -/
theorem shiftConvolution_inverse_fourier (ν:Measure P)[SigmaFinite ν]
    {h:P→ℂ}{z:P→V}{g:V→ℂ}(hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)
    (hmg:Measurable g)(hg:Integrable g)(x:V):
    shiftConvolution ν h z (𝓕⁻ g) x=𝓕⁻ (fun ξ=>shiftMultiplier ν h z ξ*g ξ) x:=by
  let E:V→ℂ:=fun ξ=>cexp (↑(2*π*⟪ξ,x⟫)*I)
  let A:P→V→ℂ:=fun p ξ=>cexp (↑(-2*π*⟪z p,ξ⟫)*I)
  have hE:Continuous E:=by fun_prop
  have hA:Measurable (fun t:P×V=>A t.1 t.2):=by
    unfold A
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (((hmz.comp measurable_fst).inner measurable_snd).const_mul _)).mul_const _)
  have he:∀p: P,∀ξ:V,cexp (↑(2*π*⟪ξ,x-z p⟫)*I)=E ξ*A p ξ:=by
    intro p ξ
    unfold E A
    rw [←Complex.exp_add,inner_sub_right,real_inner_comm ξ (z p)]
    congr 1
    push_cast
    ring
  unfold shiftConvolution shiftMultiplier
  simp_rw [Real.fourierInv_eq',smul_eq_mul,he]
  simp_rw [←integral_const_mul]
  have hi:Integrable (fun t:P×V=>h t.1*(E t.2*A t.1 t.2*g t.2)) (ν.prod volume):=by
    have hB:Integrable (fun t:P×V=>‖h t.1‖*‖g t.2‖) (ν.prod volume):=hh.norm.mul_prod hg.norm
    apply hB.mono' ((hmh.comp measurable_fst).mul (((hE.measurable.comp measurable_snd).mul hA).mul
      (hmg.comp measurable_snd))).aestronglyMeasurable
    filter_upwards with t
    change ‖h t.1*(E t.2*A t.1 t.2*g t.2)‖ ≤ ‖h t.1‖*‖g t.2‖
    rw [norm_mul,norm_mul,norm_mul]
    have h1:‖E t.2‖=1:=by unfold E;rw [Complex.norm_exp];simp
    have h2:‖A t.1 t.2‖=1:=by unfold A;rw [Complex.norm_exp];simp
    simp only [Function.comp_apply,h1,h2,one_mul]
    exact le_rfl
  rw [←integral_prod _ hi,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with ξ
  calc
    _=∫p,h p*A p ξ*(E ξ*g ξ) ∂ν:=by apply integral_congr_ae;filter_upwards with p;ring
    _=E ξ*((∫p,h p*A p ξ ∂ν)*g ξ):=by rw [integral_mul_const];ring
end
end Directional

end

/-! ## Directional.HighLineInclusion -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}
def allNonemptyPairs (n:ℕ):Finset (Finset (CoordinatePair (n+1))):=Finset.univ.erase ∅
def inclusionSign (Γ:Finset (CoordinatePair (n+1))):ℂ:=-(-1:ℂ)^Γ.card
lemma inclusionSign_norm (Γ:Finset (CoordinatePair (n+1))):‖inclusionSign Γ‖=1:=by
  simp [inclusionSign]
lemma highLineSymbol_inclusion (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1)):
    highLineSymbol r u hu ξ=
      ∑Γ∈allNonemptyPairs n,inclusionSign Γ*highLineSymbol r u hu ξ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ:=by
  let H:=highLineSymbol r u hu ξ
  let a:=fun s:CoordinatePair (n+1)=>ratioFactor (Nat.succ_pos n) s (l s) ξ
  by_cases h:H=0
  · simp [H] at h
    simp [h]
  obtain ⟨s,hs⟩:=highLineSymbol_detect r u hu ξ l hl h
  have Z:∏s,(1-a s)=0:=Finset.prod_eq_zero (Finset.mem_univ s) (by change 1-ratioFactor _ _ _ _=0;rw [hs,sub_self])
  have he:∑Γ:Finset (CoordinatePair (n+1)),(-1:ℂ)^Γ.card*∏s∈Γ,a s=0:=by
    have h:=Finset.prod_sub (fun _:CoordinatePair (n+1)=> (1:ℂ)) a Finset.univ
    simp only [Finset.prod_const_one,mul_one,Finset.powerset_univ] at h
    rw [Z] at h
    exact h.symm
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (∅:Finset (CoordinatePair (n+1))))] at he
  simp only [Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at he
  have H1:∑Γ∈allNonemptyPairs n,inclusionSign Γ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ=1:=by
    unfold allNonemptyPairs inclusionSign ratioProduct
    have hAttach:∀Γ:Finset (CoordinatePair (n+1)),(∏s:Γ,a s)=(∏s∈Γ,a s):=fun Γ=>by
      rw [Finset.univ_eq_attach,Finset.prod_attach Γ a]
    change (∑Γ∈(Finset.univ.erase (∅:Finset (CoordinatePair (n+1)))),-(-1:ℂ)^Γ.card*∏s:Γ,a s)=1
    simp_rw [hAttach,neg_mul,Finset.sum_neg_distrib]
    linear_combination -he
  change H=_
  calc
    H=H*1:=by ring
    _=H*(∑Γ∈allNonemptyPairs n,inclusionSign Γ*ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ):=by rw [H1]
    _=_:=by rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun Γ _=>by ring)

lemma rectShiftMultiplier (r:Fin (n+1)→PosRadius)(K:SchwartzMap (DSpace n) ℂ)(ξ:DSpace n):
    shiftMultiplier volume (K:DSpace n→ℂ) (diagonalShift r) ξ=𝓕 (K:DSpace n→ℂ) (diagonalShift r ξ):=by
  rw [shiftMultiplier,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [diagonalShift_inner,smul_eq_mul,mul_comm]

lemma smoothLine_inverse (r:PosRadius)(u:DSpace n){g:DSpace n→ℂ}(hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    smoothLine r u (𝓕⁻ g) x=𝓕⁻ (fun ξ=>smoothLineSymbol r u ξ*g ξ) x:=by
  unfold smoothLine axisSchwartzConv
  rw [shiftConvolution_inverse_fourier _ (z:=fun s:ℝ=>(r.val*s)•u) lineMajorant.continuous.measurable lineMajorant.integrable
    ((measurable_id.const_mul r.val).smul_const u) hmg hg]
  simp_rw [lineMajorant_symbol,smoothLineSymbol]
lemma lowLine_inverse (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}
    (hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    lowLine r u hu (𝓕⁻ g) x=𝓕⁻ (fun ξ=>lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)*g ξ) x:=by
  unfold lowLine rectSchwartzConv
  rw [shiftConvolution_inverse_fourier _ (lowLineKernel n).continuous.measurable (lowLineKernel n).integrable
    (diagonalShift_measurable _) hmg hg]
  simp_rw [rectShiftMultiplier,lowLineKernel,schwartzInv_fourier,smoothCompactSchwartz_apply]
lemma smoothLineSymbol_bound (r:PosRadius)(u ξ:DSpace n):
    ‖smoothLineSymbol r u ξ‖≤∫t:ℝ,‖lineMajorant t‖:=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
lemma lowLineSymbol_bound (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)(ξ:DSpace n):
    ‖lowLineSymbol (diagonalShift (coordRadius r u hu) ξ)‖≤∫t:ℝ,‖lineMajorant t‖:=by
  rw [lowLineSymbol_scaled,norm_mul,norm_prod]
  have H:∏i:Fin (n+1),‖(wideOuterBump (r.val*u i*ξ i):ℂ)‖≤1:=by
    refine (Finset.prod_le_prod₀ (g:=fun _:Fin (n+1)=>(1:ℝ)) (fun _ _=>norm_nonneg _) (fun i _=>?_)).trans_eq (by simp)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg wideOuterBump.nonneg]
    exact wideOuterBump.le_one
  exact (mul_le_mul H (smoothLineSymbol_bound r u ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
lemma highLine_inverse (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}
    (hmg:Measurable g)(hg:Integrable g)(x:DSpace n):
    highLine r u hu (𝓕⁻ g) x=𝓕⁻ (fun ξ=>highLineSymbol r u hu ξ*g ξ) x:=by
  unfold highLine
  rw [smoothLine_inverse r u hmg hg,lowLine_inverse r u hu hmg hg]
  simp_rw [Real.fourierInv_eq',smul_eq_mul,highLineSymbol,sub_mul,mul_sub]
  rw [integral_sub]
  · have hc:Continuous (smoothLineSymbol r u):=by
      unfold smoothLineSymbol
      exact (actualSchwartzFourier lineMajorant).continuous.comp (by fun_prop)
    have hI:=hg.bdd_mul_uniform hc.measurable.aestronglyMeasurable ⟨_,smoothLineSymbol_bound r u⟩
    apply hI.bdd_mul_uniform
    · exact (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩
  · have hI:=hg.bdd_mul_uniform ((lowLineSymbol_smooth.continuous.measurable.comp (diagonalShift_measurable _))).aestronglyMeasurable ⟨_,lowLineSymbol_bound r u hu⟩
    apply hI.bdd_mul_uniform
    · exact (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩

end
end Directional

end

/-! ## Directional.RatioActSquare -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}
def actualRatioC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  ((rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1))))^p
lemma actualRatioC_finite (Γ:Finset (CoordinatePair (n+1))){p:ℝ}(hp:1<p):
    actualRatioC Γ p≠⊤:=by
  have hq:1<p/(p-1):=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<p/(p-1):=by linarith
  have hR:rectFamilyC Γ p≠⊤:=by
    unfold rectFamilyC
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        · exact ENNReal.pow_ne_top (axisVectorC_finite hp)
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
    · exact ENNReal.pow_ne_top (smoothLPC_finite _ hp)
  unfold actualRatioC
  exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hR)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (smoothLPC_finite _ hq))))

/-- Genuine square inequality for arbitrary finite sets of actual ratio
multipliers, without a product-Marcinkiewicz theorem premise. All
rectangular truncations are removed by true inverse Fourier convergence. -/
theorem actual_ratio_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2))≤
      actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hp0:0<p:=by linarith
  let F:ℕ→DSpace n→ℝ≥0∞:=fun N x=>(∑l:J,ENNReal.ofReal (‖ratioRectSum Γ (dyadicBox N) l f x‖^2))^(p/2)
  have hm:∀N,Measurable (F N):=fun N=>(Finset.univ.measurable_sum (fun (l:J) _=>
    ((Finset.univ.measurable_sum (fun (j:Fin (n+1)→dyadicBox N) _=>ratioRect_measurable Γ (fun i=>(j i).val) l hf.measurable)).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hP:∀x:DSpace n,(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2)≤ liminf (fun N=>F N x) atTop:=by
    intro x
    have hT:Tendsto (fun N=>∑l:J,ENNReal.ofReal (‖ratioRectSum Γ (dyadicBox N) l f x‖^2)) atTop
      (𝓝 (∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))):=by
      apply tendsto_finsetSum
      intro l hl
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ratioRectSum_limit Γ l hf hfi hF hM x).norm.pow 2)
    exact ((ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp hT).liminf_eq.ge
  refine (lintegral_mono hP).trans ((lintegral_liminf_le hm).trans ?_)
  have hBd:∀N,(∫⁻x,F N x)≤ actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro N
    refine (ratioRectSum_square Γ J (dyadicBox N) hf hfi hF hM hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one]
    rfl
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)

end
end Directional

end

/-! ## Directional.LinePointMajorants -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}
def smoothLinePointC:ℝ≥0∞:=ENNReal.ofReal (Classical.choose (schwartz_one_add_decay lineMajorant 2))*16
def lowLinePointC (n:ℕ):ℝ≥0∞:=ENNReal.ofReal (Classical.choose (schwartz_one_add_decay (lowLineKernel n) (2*(n+1))))*(16:ℝ≥0∞)^(n+1)
lemma smoothLinePointC_finite:smoothLinePointC≠⊤:=by unfold smoothLinePointC;exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
lemma lowLinePointC_finite (n:ℕ):lowLinePointC n≠⊤:=by unfold lowLinePointC;exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
lemma smoothLine_point_upper (r:PosRadius)(u:DSpace n){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖smoothLine r u f x‖≤ smoothLinePointC*lineMax {u} (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  obtain ⟨hC,hK⟩:=Classical.choose_spec (schwartz_one_add_decay lineMajorant 2)
  exact (axisSchwartzConv_majorant r u lineMajorant hC.le (fun s=>by simpa [Real.norm_eq_abs] using hK s) hf x).trans
    (mul_le_mul_right (dyadicProbability_axisConv_le_max r u _ x) smoothLinePointC)
lemma lowLine_point_upper (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖lowLine r u hu f x‖≤ lowLinePointC n*coordinateStrong (n+1) (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  obtain ⟨hC,hK⟩:=Classical.choose_spec (schwartz_one_add_decay (lowLineKernel n) (2*(n+1)))
  exact (rectSchwartzConv_majorant (coordRadius r u hu) (lowLineKernel n) hC.le hK hf x).trans
    (mul_le_mul_right (productAxisAverage_le_coordinateStrong _ _ _ hf.norm.ennreal_ofReal x) (lowLinePointC n))

lemma lineAverage_normalized (r:PosRadius)(u:DSpace n){F:DSpace n→ℝ≥0∞}(hF:Measurable F)(x:DSpace n):
    lineAverage F x u r.val=(1/2:ℝ≥0∞)*(∫⁻s in Icc (-1:ℝ) 1,F (x-(r.val*s)•u)):=by
  have hs:=boxProbability_scale r 0
  have he:dyadicExpand unitRadius 0=unitRadius:=by apply Subtype.ext;norm_num [dyadicExpand,unitRadius]
  have he':dyadicExpand r 0=r:=by apply Subtype.ext;norm_num [dyadicExpand]
  rw [he,he'] at hs
  rw [←boxProbability_axisConv,positiveAxisConv,←hs]
  have hm0:Measurable (fun s:ℝ=>F (x+s•u)):=hF.comp (measurable_const.add (measurable_id.smul_const u))
  have hm1:Measurable (fun s:ℝ=>r.val*s):=measurable_const.mul measurable_id
  rw [lintegral_map hm0 hm1]
  have hM:Measurable (fun s:ℝ=>F (x+(r.val*s)•u)):=hF.comp (measurable_const.add ((measurable_id.const_mul r.val).smul_const u))
  conv_lhs=> rw [←boxProbability_symm unitRadius]
  rw [lintegral_map hM measurable_neg]
  simp_rw [mul_neg,neg_smul,←sub_eq_add_neg]
  unfold boxProbability unitRadius
  rw [lintegral_smul_measure,smul_eq_mul]
  norm_num

lemma smoothLine_point_lower (r:PosRadius)(u:DSpace n){f:DSpace n→ℂ}(hf:Measurable f)
    (hF:∀x,f x=((‖f x‖:ℝ):ℂ)){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:DSpace n):
    lineAverage (fun y=>ENNReal.ofReal ‖f y‖) x u r.val≤ ENNReal.ofReal ‖smoothLine r u f x‖:=by
  let F:=fun y:DSpace n=>ENNReal.ofReal ‖f y‖
  have hm:Measurable F:=hf.norm.ennreal_ofReal
  rw [lineAverage_normalized r u hm]
  have he:∀s:ℝ,lineMajorant s*f (x-(r.val*s)•u)=
      (((lineMajorant s).re*‖f (x-(r.val*s)•u)‖:ℝ):ℂ):=by
    intro s
    nth_rw 1 [(lineMajorant_real_nonneg s).1,hF (x-(r.val*s)•u)]
    push_cast
    rfl
  have hI:Integrable (fun s:ℝ=>(lineMajorant s).re*‖f (x-(r.val*s)•u)‖):=by
    apply (lineMajorant.integrable.norm.const_mul M).mono'
      ((Complex.continuous_re.measurable.comp lineMajorant.continuous.measurable).mul
        (hf.norm.comp (measurable_const.sub ((measurable_id.const_mul r.val).smul_const u)))).aestronglyMeasurable
    filter_upwards with s
    change ‖(lineMajorant s).re*‖f (x-(r.val*s)•u)‖‖≤ M*‖lineMajorant s‖
    rw [Real.norm_of_nonneg (mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _)),mul_comm M]
    exact mul_le_mul (Complex.re_le_norm _) (hM _) (norm_nonneg _) (norm_nonneg _)
  unfold smoothLine
  rw [axisSchwartzConv_apply]
  simp_rw [he,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun s=>mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _))),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun s=>mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _)))]
  refine (mul_le_of_le_one_left' (by norm_num: (1/2:ℝ≥0∞)≤1)).trans ?_
  rw [←lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro s
  by_cases hs:s∈Icc (-1:ℝ) 1
  · rw [indicator_of_mem hs]
    change ENNReal.ofReal ‖f (x-(r.val*s)•u)‖ ≤ ENNReal.ofReal ((lineMajorant s).re*‖f (x-(r.val*s)•u)‖)
    rw [ENNReal.ofReal_mul (lineMajorant_real_nonneg s).2]
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (lineMajorant_ge_one (abs_le.mpr ⟨hs.1,hs.2⟩)))
  · rw [indicator_of_notMem hs]
    exact bot_le

end
end Directional

end
