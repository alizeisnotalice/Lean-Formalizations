module
public import R529.StepDensity

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n d:ℕ}

def centerCorner (n:ℕ)(s:ℝ):Coord n:=fun _=>-s/2

def shiftAverage (A:RadialMatrix n d)(s:ℝ)(x:Coord n)(v:Space n):ℝ:=
  ∫z,directionalSpeed A (WithLp.toLp 2 (x+z)) v ∂normalizedCubeMeasure (centerCorner n s) s

lemma shiftSpeed_continuous (A:RadialMatrix n d)(hA:IsUnit A):
    Continuous (fun p:(Coord n×Space n)×Coord n=>directionalSpeed A
      (WithLp.toLp 2 (p.1.1+p.2)) p.1.2):=by
  have h1:Continuous (fun p:(Coord n×Space n)×Coord n=>p.1.1+p.2) :=
    (continuous_fst.comp continuous_fst).add continuous_snd
  have h2:Continuous (fun p:(Coord n×Space n)×Coord n=> (WithLp.toLp 2 (p.1.1+p.2):Space n)):=
    (toSpaceCLM n).continuous.comp h1
  have h3:Continuous (fun p:(Coord n×Space n)×Coord n=>p.1.2):=continuous_snd.comp continuous_fst
  have h4:Continuous (fun p:(Coord n×Space n)×Coord n=>((WithLp.toLp 2 (p.1.1+p.2):Space n),p.1.2)):=h2.prodMk h3
  change Continuous ((fun q:Space n×Space n=>directionalSpeed A q.1 q.2) ∘
      (fun p:(Coord n×Space n)×Coord n=>((WithLp.toLp 2 (p.1.1+p.2):Space n),p.1.2)))
  exact (directionalSpeed_continuous A hA).comp h4

lemma shiftAverage_measurable (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s):
    Measurable (fun p:Coord n×Space n=>shiftAverage A s p.1 p.2):=by
  letI:=normalizedCube_probability (centerCorner n s) hs
  exact ((shiftSpeed_continuous A hA).stronglyMeasurable.integral_prod_right').measurable

lemma shiftAverage_integrable (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    Integrable (fun z=>directionalSpeed A (WithLp.toLp 2 (x+z)) v) (normalizedCubeMeasure (centerCorner n s) s):=by
  apply (integrable_smul_measure (by positivity:ENNReal.ofReal (s^n)⁻¹≠0) ENNReal.ofReal_ne_top).mpr
  have hc:Continuous (fun z:Coord n=>directionalSpeed A (WithLp.toLp 2 (x+z)) v):=by
    have h:Continuous (fun z:Coord n=>((x,v),z)):=continuous_const.prodMk continuous_id
    change Continuous ((fun p:(Coord n×Space n)×Coord n=>directionalSpeed A
      (WithLp.toLp 2 (p.1.1+p.2)) p.1.2) ∘ (fun z:Coord n=>((x,v),z)))
    exact (shiftSpeed_continuous A hA).comp h
  exact cubeRect_integrable hc _ _

lemma shiftAverage_nonneg (A:RadialMatrix n d)(s:ℝ)(x:Coord n)(v:Space n):0≤shiftAverage A s x v:=
  integral_nonneg (fun _=>norm_nonneg _)

lemma shiftAverage_eq_cube (A:RadialMatrix n d){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    shiftAverage A s x v=(s^n)⁻¹*∫y in cubeRect (fun i=>x i-s/2) s,directionalSpeed A (WithLp.toLp 2 y) v:=by
  unfold shiftAverage
  rw [normalizedCube_integral _ hs]
  have he:(fun z:Coord n=>z+x) '' cubeRect (centerCorner n s) s=cubeRect (fun i=>x i-s/2) s:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      intro i hi
      have h:=hz i hi
      change -s/2<z i ∧ z i≤ -s/2+s at h
      change x i-s/2<z i+x i ∧ z i+x i≤x i-s/2+s
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro hy
      refine ⟨y-x,?_,by abel⟩
      intro i hi
      have h:=hy i hi
      change x i-s/2<y i ∧ y i≤x i-s/2+s at h
      change -s/2<y i-x i ∧ y i-x i≤ -s/2+s
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [←he,translate_integral_image x (cubeRect_measurable _ _)]
  simp_rw [add_comm x]

lemma shiftAverage_line (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    (∫⁻t:ℝ,ENNReal.ofReal (shiftAverage A s (x+t•WithLp.ofLp v) v))≤ENNReal.ofReal (Real.pi*d):=by
  let ν:=normalizedCubeMeasure (centerCorner n s) s
  letI:IsProbabilityMeasure ν:=normalizedCube_probability _ hs
  let H:ℝ×Coord n→ℝ≥0∞:=fun p=>ENNReal.ofReal (directionalSpeed A
    (WithLp.toLp 2 ((x+p.1•WithLp.ofLp v)+p.2)) v)
  have hH:Measurable H:=
    ENNReal.measurable_ofReal.comp ((shiftSpeed_continuous A hA).comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_const |>.prodMk continuous_snd)).measurable
  have he(t:ℝ):ENNReal.ofReal (shiftAverage A s (x+t•WithLp.ofLp v) v)=
      ∫⁻z,H (t,z) ∂ν:=
    ofReal_integral_eq_lintegral_ofReal (shiftAverage_integrable A hA hs _ _) (Eventually.of_forall fun _=>norm_nonneg _)
  simp_rw [he]
  rw [←lintegral_prod _ hH.aemeasurable,lintegral_prod_symm _ hH.aemeasurable]
  calc
    _≤∫⁻z,ENNReal.ofReal (Real.pi*d) ∂ν:=by
      apply lintegral_mono
      intro z
      have h:=actual_line_variation A hA (WithLp.toLp 2 (x+z)) v
      have he(t:ℝ):WithLp.toLp 2 ((x+t•WithLp.ofLp v)+z)=(WithLp.toLp 2 (x+z):Space n)+t•v:=by
        rw [show x+t•WithLp.ofLp v+z=x+z+t•WithLp.ofLp v by abel,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp]
      simp only [H]
      simp_rw [he,←ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall fun _=>norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h.2
    _=_:=by simp

lemma support_line_mass (P:StepDensity n)(x:Coord n)(v:Space n)(hv:‖v‖=1):
    (volume:Measure ℝ) {t|0<P.value (x+t•WithLp.ofLp v)}≤ENNReal.ofReal (2*P.radius):=by
  let c:=inner ℝ v (WithLp.toLp 2 x:Space n)
  calc
    _≤volume (Set.Icc (-P.radius-c) (P.radius-c)):=by
      apply measure_mono
      intro t ht
      have H:=P.value_support ht
      rw [WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp] at H
      have H':=abs_real_inner_le_norm v ((WithLp.toLp 2 x:Space n)+t•v)
      rw [hv,one_mul,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at H'
      have ha:=abs_le.mp (H'.trans H)
      exact ⟨by dsimp [c];linarith [ha.1],by dsimp [c];linarith [ha.2]⟩
    _=_:=by rw [Real.volume_Icc];congr 1;ring

end
end R529
