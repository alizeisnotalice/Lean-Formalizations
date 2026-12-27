module

public import R17.CubeGeometryLocal
public import R136.BVPolarLimit
public import R136.SmoothAnnularCutoff
public import R136.BVLipschitzPolar
public import R136.BVDensityPolar

/-! ## R17.CubeTranslationLocal -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma smoothKernel_cube_integral {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (n:ℕ) (c:BVSpace d) {r R:ℝ} (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in openCube c r,smoothKernel G n x)  ≤  G.mass (openCube c R):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  unfold smoothKernel
  have hm:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have H(y:BVSpace d):(∫⁻ x in openCube c r,ENNReal.ofReal (φ.normed volume (x-y)))  ≤  (openCube c R).indicator (fun _=>1) y:=by
    by_cases hy:y∈openCube c R
    · rw [indicator_of_mem hy]
      exact (lintegral_mono' (Measure.restrict_le_self) (le_refl _)).trans_eq (normedBump_shift_integral n y)
    · rw [indicator_of_notMem hy]
      apply le_of_eq
      have Hz:∀ᵐ x ∂volume.restrict (openCube c r),ENNReal.ofReal (φ.normed volume (x-y))=0 :=by
        filter_upwards [ae_restrict_mem (μ:=volume) (openCube_measurable c r)] with x hx
        have hker:φ.normed volume (x-y)=0 :=by
          by_contra hn
          have H':x-y∈Function.support (φ.normed volume):=hn
          rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H'
          apply hy
          exact cube_add_ball_buffer hx (by simpa only [dist_eq_norm,φ] using H') hR
        simp [hker]
      exact (lintegral_congr_ae Hz).trans lintegral_zero
  exact (lintegral_mono H).trans_eq (by rw [lintegral_indicator (openCube_measurable _ _)];simp)

/-- Starting points and their translates both remain in the same ball. -/
def cubeTranslationDomain {d:ℕ}[Nonempty (Fin d)] (c v:BVSpace d) (r:ℝ):Set (BVSpace d):=
  openCube c r ∩ (fun x=>x+v) ⁻¹' (openCube c r)

lemma cubeTranslationDomain_measurable {d:ℕ}[Nonempty (Fin d)] (c v:BVSpace d) (r:ℝ):MeasurableSet (cubeTranslationDomain c v r):=
  (openCube_measurable _ _).inter ((openCube_measurable _ _).preimage (measurable_id.add measurable_const))

lemma cubeTranslationDomain_segment {d:ℕ}[Nonempty (Fin d)] (c v:BVSpace d) (r:ℝ) {x:BVSpace d} (hx:x∈cubeTranslationDomain c v r)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1): x+t•v∈openCube c r:=by
  have H: (1-t)•x+t•(x+v)∈openCube c r:= (openCube_convex c r) hx.1 hx.2 (by linarith [ht.2]) ht.1 (by ring)
  rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul] at H
  exact H

lemma smooth_cube_translation_local {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c v:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |mollification u n (x+v)-mollification u n x|)  ≤ 
      ENNReal.ofReal ‖v‖*G.mass (openCube c R) :=by
  let D:=cubeTranslationDomain c v r
  calc
    _ ≤ ∫⁻ x in D,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x in D,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass (openCube c R) :=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_right
      have hM:Measurable (smoothKernel G n):=smoothKernel_measurable G n
      have hD:MeasurableSet D:=cubeTranslationDomain_measurable c v r
      have hsub:D⊆(fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r:=
        fun _ hx=>cubeTranslationDomain_segment c v r hx ⟨ht.1.le,ht.2⟩
      calc
        _ ≤ ∫⁻ x in (fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r,smoothKernel G n (x+t•v):=
          lintegral_mono' (Measure.restrict_mono hsub (le_refl _)) (le_refl _)
        _=∫⁻ x in openCube c r,smoothKernel G n x:=by
          have hP:MeasurableSet ((fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r):=(openCube_measurable _ _).preimage (measurable_id.add measurable_const)
          rw [←lintegral_indicator hP,←lintegral_indicator (openCube_measurable _ _)]
          have eq:(fun x:BVSpace d=>((fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r).indicator
            (fun x=>smoothKernel G n (x+t•v)) x)=fun x=>((openCube c r).indicator (smoothKernel G n)) (x+t•v):=by
            funext x
            by_cases hx:x+t•v∈openCube c r
            · rw [indicator_of_mem (show x∈(fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r from hx),indicator_of_mem hx]
            · rw [indicator_of_notMem (show x∉(fun x:BVSpace d=>x+t•v) ⁻¹' openCube c r from hx),indicator_of_notMem hx]
          rw [eq]
          exact (measurePreserving_add_right volume (t•v)).lintegral_comp (hM.indicator (openCube_measurable _ _))
        _ ≤ _:=smoothKernel_cube_integral G n c hR
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

/-- Local translation bound with outer radius R (open ball). -/
theorem bv_cube_translation_local {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c v:BVSpace d) {r R:ℝ} (hR:r<R):
    (∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ ENNReal.ofReal ‖v‖*G.mass (openCube c R) :=by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| :=by
    filter_upwards [ha,ha'] with x hx hx'
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs).liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume.restrict (cubeTranslationDomain c v r)]fun x=>ENNReal.ofReal |u (x+v)-u x| :=ae_restrict_of_ae hlim
  have hSmall:∀ᶠ n:ℕ in atTop,r+(shrinkingBump d n).rOut  ≤  R:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (by linarith:0<R-r))] with n hn
    linarith
  calc
    _ = ∫⁻ x in cubeTranslationDomain c v r,liminf (fun n=>F n x) atTop :=lintegral_congr_ae hlim'.symm
    _  ≤  liminf (fun n=>∫⁻ x in cubeTranslationDomain c v r,F n x) atTop :=lintegral_liminf_le hm
    _  ≤  _:=liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn,hs⟩:=(hb.and hSmall).exists
      exact hn.trans (smooth_cube_translation_local hu G n c v hs))

end
end R17

end

/-! ## R17.CubePoincarePair -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma cube_pair_integral {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in openCube c r,∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|) ≤
      volume (openCube (0:BVSpace d) (2*r)) * (ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)):=by
  let B:=openCube c r
  let E:=fun z:BVSpace d×BVSpace d=>ENNReal.ofReal |u (z.1+z.2)-u z.1|
  have hq:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1+z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have hE:AEMeasurable E (volume.prod volume):=
    ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).sub
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hB:MeasurableSet B:=openCube_measurable c r
  let K:Set (BVSpace d×BVSpace d):={z|z.1∈B ∧ z.1+z.2∈B}
  have hK:MeasurableSet K:=(hB.preimage measurable_fst).inter (hB.preimage (measurable_fst.add measurable_snd))
  have hfun:AEMeasurable (K.indicator E) (volume.prod volume):=hE.indicator hK
  have eq1(x:BVSpace d):(∫⁻ y in B,ENNReal.ofReal |u y-u x|)=
      (∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,ENNReal.ofReal |u (x+v)-u x|):=by
    have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
    rw [←lintegral_indicator hB,←lintegral_indicator hP]
    let f:=B.indicator (fun y:BVSpace d=>ENNReal.ofReal |u y-u x|)
    have hm:AEMeasurable f volume:=((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator hB
    have hf:(fun v:BVSpace d=>((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v)=f ∘ (fun v=>x+v):=by
      funext v
      change ((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v=B.indicator (fun y=>ENNReal.ofReal |u y-u x|) (x+v)
      by_cases hv:x+v∈B
      · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem hv]
      · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem hv]
    rw [hf]
    exact ((measurePreserving_add_left volume x).lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding f).symm
  calc
    _=∫⁻ x in B,∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,E (x,v):=by
      apply lintegral_congr
      exact eq1
    _=∫⁻ x,∫⁻ v,K.indicator E (x,v):=by
      rw [←lintegral_indicator hB]
      apply lintegral_congr
      intro x
      have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
      by_cases hx:x∈B
      · rw [indicator_of_mem hx,←lintegral_indicator hP]
        apply lintegral_congr
        intro v
        by_cases hv:x+v∈B
        · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem (show (x,v)∈K from ⟨hx,hv⟩)]
        · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem (show (x,v)∉K from fun h=>hv h.2)]
      · rw [indicator_of_notMem hx]
        have H:(fun v:BVSpace d=>K.indicator E (x,v))=fun _=>0:=by
          funext v;rw [indicator_of_notMem (show (x,v)∉K from fun h=>hx h.1)]
        rw [H,lintegral_zero]
    _=∫⁻ v,∫⁻ x,K.indicator E (x,v):=lintegral_lintegral_swap hfun
    _=∫⁻ v,∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |u (x+v)-u x|:=by
      apply lintegral_congr
      intro v
      rw [←lintegral_indicator (cubeTranslationDomain_measurable c v r)]
      apply lintegral_congr
      intro x
      by_cases hx:x∈cubeTranslationDomain c v r
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,v)∈K from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,v)∉K from hx)]
    _≤∫⁻ v,(openCube (0:BVSpace d) (2*r)).indicator (fun _=>ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)) v:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈openCube (0:BVSpace d) (2*r)
      · rw [indicator_of_mem hv]
        refine (bv_cube_translation_local hu G c v hR).trans ?_
        apply mul_le_mul_left
        have H:‖v‖≤(d:ℝ)*(2*r):=by
          refine (euclidean_norm_le_coord_sum v).trans ?_
          calc
            _≤∑ i:Fin d,2*r:=Finset.sum_le_sum fun i _=>by simpa using (hv i).le
            _=_:=by simp
        exact ENNReal.ofReal_le_ofReal H
      · rw [indicator_of_notMem hv]
        have hEmpty:cubeTranslationDomain c v r=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          apply hv
          intro i
          have h1:=hx.1 i
          have h2:=hx.2 i
          change |x i-c i|<r at h1
          change |(x+v) i-c i|<r at h2
          simp only [PiLp.add_apply] at h2
          have HH:=abs_sub (x i+v i-c i) (x i-c i)
          rw [show x i+v i-c i-(x i-c i)=v i by ring] at HH
          simp only [PiLp.zero_apply,sub_zero]
          linarith
        change (∫⁻ x in cubeTranslationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ 0
        rw [hEmpty,Measure.restrict_empty,lintegral_zero_measure]
    _=_:=by rw [lintegral_indicator (openCube_measurable _ _),setLIntegral_const,mul_comm]

end
end R17

end

/-! ## R17.CubePoincare -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def realCubeMean {d:ℕ}[Nonempty (Fin d)] (u:BVSpace d→ℝ) (c:BVSpace d) (r:ℝ):ℝ:=
  (volume (openCube c r)).toReal⁻¹*(∫ x in openCube c r,u x)

lemma localIntegrable_cube {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (c:BVSpace d) (r:ℝ):
    IntegrableOn u (openCube c r) volume :=
  by
  by_cases hr:0≤r
  · exact (hu.integrableOn_isCompact (closedCube_isCompact c hr)).mono_set (openCube_subset_closedCube c r)
  · push_neg at hr
    have hE:openCube c r=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin d))
      linarith [abs_nonneg (x i-c i),hx i]
    simp [hE]

lemma cube_mean_deviation_bound {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r:ℝ} (hr:0< r):
    ENNReal.ofReal |u x-realCubeMean u c r| ≤ (volume (openCube c r))⁻¹*(∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=by
  let μ:=volume.restrict (openCube c r)
  let v:ℝ≥0∞:=volume (openCube c r)
  have hv0:v≠0:=(openCube_volume_pos c hr).ne'
  have hvt:v≠⊤:=(openCube_volume_lt_top c r).ne
  have hv:0<v.toReal:=ENNReal.toReal_pos hv0 hvt
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,v] using (openCube_volume_lt_top c r)⟩
  have hI:Integrable u μ:=localIntegrable_cube hu c r
  have hE:Integrable (fun y=>u y-u x) μ:=hI.sub (integrable_const _)
  have heq:realCubeMean u c r-u x=v.toReal⁻¹*(∫ y,u y-u x ∂μ):=by
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    simp only [μ,Measure.real_def,Measure.restrict_apply_univ]
    unfold realCubeMean
    change v.toReal⁻¹*(∫ y,u y ∂μ)-u x=v.toReal⁻¹*((∫ y,u y ∂μ)-v.toReal*u x)
    field_simp [hv.ne']
  rw [abs_sub_comm,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvt]
  apply mul_le_mul_right
  rw [←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  simp only [Real.norm_eq_abs,μ]

/-- Genuine ball BV Poincaré estimate: the mean on the inner open cube is
used and the variation is measured on any strictly larger open cube. -/
theorem bv_poincare_cube {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (c:BVSpace d)
    {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in openCube c r,ENNReal.ofReal |u x-realCubeMean u c r|) ≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R):=by
  let V:=volume (openCube c r)
  have hV0:V≠0:=(openCube_volume_pos c hr).ne'
  have hVt:V≠⊤:=(openCube_volume_lt_top c r).ne
  have hV:volume (openCube (0:BVSpace d) (2*r))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [openCube_volume,openCube_volume,show 2*(2*r)=2*(2*r) by rfl]
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,mul_pow]
  calc
    _≤ ∫⁻ x in openCube c r,V⁻¹*(∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=lintegral_mono (cube_mean_deviation_bound hu c · hr)
    _=V⁻¹*(∫⁻ x in openCube c r,∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)
    _≤V⁻¹*((2:ℝ≥0∞)^d*V*(ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R))):=by
      apply mul_le_mul_right
      rw [←hV]
      exact cube_pair_integral hu G c hr hR
    _=_:=by
      calc
        _=(V⁻¹*V)*((2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hV0 hVt,one_mul]

end
end R17

end

/-! ## R17.CubeCutoff -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

def cubeCutoffLine (i:Fin d):X d→L[ℝ]X 1:=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single 0 (1:ℝ))
def cubeCutoffFactor (c:X d)(r:ℝ)(i:Fin d)(x:X d):ℝ:=
  annularCutoff (0:X 1) (2*r) (r/2) (cubeCutoffLine i (x-c))
def cubeCutoff (c:X d)(r:ℝ)(x:X d):ℝ:=∏i:Fin d,cubeCutoffFactor c r i x

lemma cubeCutoffLine_norm {i:Fin d}(x:X d):‖cubeCutoffLine i x‖=|x i|:=by
  simp [cubeCutoffLine,ContinuousLinearMap.smulRight_apply,norm_smul,EuclideanSpace.single, PiLp.norm_single,Real.norm_eq_abs]

lemma cubeCutoffFactor_range (c:X d)(r:ℝ)(i:Fin d)(x:X d):
    0≤cubeCutoffFactor c r i x∧cubeCutoffFactor c r i x≤1:=annularCutoff_range _ _ _ _

lemma cubeCutoffFactor_smooth (c:X d)(r:ℝ)(i:Fin d):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (cubeCutoffFactor c r i):=
  (annularCutoff_smooth (0:X 1) (2*r) (r/2)).comp ((cubeCutoffLine i).contDiff.comp (contDiff_id.sub contDiff_const))

lemma cubeCutoff_smooth (c:X d)(r:ℝ):ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (cubeCutoff c r):=by
  change ContDiff ℝ _ (fun x=>∏i∈(Finset.univ:Finset (Fin d)),cubeCutoffFactor c r i x)
  apply contDiff_prod
  exact fun i _=>cubeCutoffFactor_smooth c r i

lemma cubeCutoff_range (c:X d)(r:ℝ)(x:X d):0≤cubeCutoff c r x∧cubeCutoff c r x≤1:=by
  exact ⟨Finset.prod_nonneg (fun i _=>(cubeCutoffFactor_range c r i x).1),
    Finset.prod_le_one₀ (fun i _=>(cubeCutoffFactor_range c r i x).1) (fun i _=>(cubeCutoffFactor_range c r i x).2)⟩

lemma cubeCutoff_one (c:X d){r:ℝ}(hr:0<r){x:X d}(hx:x∈closedCube c (2*r)):
    cubeCutoff c r x=1:=by
  unfold cubeCutoff
  apply Finset.prod_eq_one
  intro i _
  apply annularCutoff_one (0:X 1) (by positivity) (by positivity)
  rw [mem_closedBall,dist_zero_right,cubeCutoffLine_norm,PiLp.sub_apply]
  exact hx i

lemma cubeCutoff_zero (c:X d){r:ℝ}(hr:0<r){x:X d}(hx:x∉openCube c ((5/2)*r)):cubeCutoff c r x=0:=by
  have H:∃i:Fin d,((5/2)*r)≤|x i-c i|:=by
    by_contra h
    push_neg at h
    exact hx h
  obtain ⟨i,hi⟩:=H
  unfold cubeCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply annularCutoff_zero (0:X 1) (by positivity) (by positivity)
  rw [mem_ball,dist_zero_right,cubeCutoffLine_norm,PiLp.sub_apply,not_lt]
  linarith

lemma cubeCutoff_support (c:X d){r:ℝ}(hr:0<r):
    tsupport (cubeCutoff c r)⊆closedCube c ((5/2)*r):=by
  apply closure_minimal _ (closedCube_isClosed _ _)
  intro x hx
  apply openCube_subset_closedCube
  by_contra h
  exact hx (cubeCutoff_zero c hr h)

lemma cubeCutoff_compact (c:X d){r:ℝ}(hr:0<r):HasCompactSupport (cubeCutoff c r):=
  (closedCube_isCompact c (by positivity:0≤(5/2)*r)).of_isClosed_subset isClosed_closure (cubeCutoff_support c hr)

lemma cubeCutoff_deriv_zero_outside (c:X d){r:ℝ}(hr:0<r){x:X d}
    (hx:x∉closedCube c ((5/2)*r)):fderiv ℝ (cubeCutoff c r) x=0:=by
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
  filter_upwards [(closedCube_isClosed c ((5/2)*r)).isOpen_compl.mem_nhds hx] with y hy
  exact cubeCutoff_zero c hr (fun H=>hy (openCube_subset_closedCube _ _ H))

lemma cubeCutoffFactor_deriv_bound (c:X d){r:ℝ}(hr:0<r)(i:Fin d)(x v:X d):
    |fderiv ℝ (cubeCutoffFactor c r i) x v|≤(2*annularCutoffC/r)*‖v‖:=by
  let L:=cubeCutoffLine i
  have H:(fun y:X d=>L (y-c))=fun y=>L y-L c:=by funext y;rw [map_sub]
  have hDiff:HasFDerivAt (fun y:X d=>L (y-c)) L x:=by
    rw [H]
    simpa using L.hasFDerivAt.sub_const (L c)
  have hF:HasFDerivAt (cubeCutoffFactor c r i)
      ((fderiv ℝ (annularCutoff (0:X 1) (2*r) (r/2)) (L (x-c))).comp L) x:=
    (((annularCutoff_smooth (0:X 1) (2*r) (r/2)).differentiable (by norm_num) _).hasFDerivAt.comp x hDiff)
  rw [hF.fderiv,ContinuousLinearMap.comp_apply]
  have h:=annularCutoff_deriv_bound (0:X 1) (by positivity:0<2*r) (by positivity:0<r/2) (L (x-c)) (L v)
  rw [show annularCutoffC/(r/2)=2*annularCutoffC/r by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by have:=annularCutoffC_pos;positivity))
  rw [cubeCutoffLine_norm]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma cubeCutoff_deriv_bound (c:X d){r:ℝ}(hr:0<r)(x v:X d):
    |fderiv ℝ (cubeCutoff c r) x v|≤(2*(d:ℝ)*annularCutoffC/r)*‖v‖:=by
  have hC:=annularCutoffC_pos
  change |fderiv ℝ (fun y => ∏ i : Fin d, cubeCutoffFactor c r i y) x v| ≤ _
  rw [fderiv_finsetProd (u:=Finset.univ) (g:=fun i => cubeCutoffFactor c r i) (fun i _ => (cubeCutoffFactor_smooth c r i).differentiable (by norm_num) x)]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑i:Fin d,(2*annularCutoffC/r)*‖v‖:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg fun j _=>(cubeCutoffFactor_range c r j x).1)]
      refine (mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun j _=>(cubeCutoffFactor_range c r j x).1)
          (fun j _=>(cubeCutoffFactor_range c r j x).2))
        (abs_nonneg _)).trans ?_
      simpa only [one_mul] using cubeCutoffFactor_deriv_bound c hr i x v
    _=_:=by simp;ring
end
end R17

end

/-! ## R17.BVOpenLocality -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Almost-everywhere local constancy implies a true strong approximate
value at every interior point, including points on Lebesgue null sets. -/
lemma strongApproxValue_of_ae_local_constant {d:ℕ}{u:BVSpace d→ℝ}{O:Set (BVSpace d)}
    (hO:IsOpen O){m:ℝ}(he:u=ᵐ[(volume:Measure (BVSpace d)).restrict O]fun _=>m)
    {x:BVSpace d}(hx:x∈O):strongApproxValue u x m:=by
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  unfold strongApproxValue
  apply (tendsto_const_nhds (x:=(0:ℝ≥0∞))).congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  have H:u=ᵐ[(volume:Measure (BVSpace d)).restrict (ball x r)]fun _=>m:=
    he.filter_mono (ae_mono (Measure.restrict_mono ((ball_subset_ball hr.2.le).trans hsub) le_rfl))
  have heq:(fun z=>ENNReal.ofReal |u z-m|)=ᵐ[(volume:Measure (BVSpace d)).restrict (ball x r)]fun _=>0:=by
    filter_upwards [H] with y hy
    simp [hy]
  rw [lintegral_congr_ae heq,lintegral_zero];simp [div_eq_mul_inv]

/-- Actual local equality of variation measures when two BV data differ
by a constant almost everywhere on an open set. No continuity at jumps
or Cantor points is required. -/
theorem actualBV_mass_eq_on_open_const_difference {d:ℕ}[Nonempty (Fin d)]
    {u w:BVSpace d→ℝ}(hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)
    {O:Set (BVSpace d)}(hO:IsOpen O){m:ℝ}
    (he:(fun x=>u x-w x)=ᵐ[(volume:Measure (BVSpace d)).restrict O]fun _=>m):
    G.mass.restrict O=H.mass.restrict O:=by
  let D:=differencePolar hu hw G H
  let D':=subtractConstantPolar (hu.sub hw) D m
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hzero:=actualBV_mass_zero_strongLevel (datum_sub_const_locallyIntegrable (hu.sub hw) m)
    D' hO.measurableSet (fun x hx=>by
      change strongApproxValue (fun y => u y-w y-m) x 0
      simpa only [sub_self] using strongApproxValue_sub_const (strongApproxValue_of_ae_local_constant hO he hx) m)
  change vectorDensity μ (differenceDensity G H) O=0 at hzero
  have hF:Measurable (differenceDensity G H):=(pullPolar_measurable G _).sub (pullPolar_measurable H _)
  have hv:pullPolar G μ=ᵐ[μ.restrict O]pullPolar H μ:=by
    filter_upwards [vectorDensity_zero_ae hF hO.measurableSet hzero] with x hx
    exact sub_eq_zero.mp hx
  have hrn:G.mass.rnDeriv μ=ᵐ[μ.restrict O]H.mass.rnDeriv μ:=by
    filter_upwards [hv,ae_restrict_of_ae (pullPolar_norm G μ hG),ae_restrict_of_ae (pullPolar_norm H μ hH),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.mass μ),ae_restrict_of_ae (Measure.rnDeriv_lt_top H.mass μ)] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite G.mass μ
  letI : H.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite H.mass μ
  rw [←Measure.withDensity_rnDeriv_eq G.mass μ hG,←Measure.withDensity_rnDeriv_eq H.mass μ hH,
    restrict_withDensity hO.measurableSet,restrict_withDensity hO.measurableSet,withDensity_congr_ae hrn]

end
end R17

end
