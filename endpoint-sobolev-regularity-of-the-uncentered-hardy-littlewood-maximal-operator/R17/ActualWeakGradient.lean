module

public import R17.ActualSignedHalfBands
public import R17.BVOpenLocality
public import R136.BVLocalCutoffMass
public import R136.BVStrongApproximation
public import R17.CubeGeometryLocal
public import R136.BVDensityPolar
public import R136.BVLipschitzPolar
public import R17.PotentialKernelBounds
public import R136.SmoothAnnularCutoff
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! ## R17.ActualSmallCubeCutoff -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine local cutoff of a mean-subtracted signed BV function, with
support in the (5/2)-fold cube and mass measured in the triple cube. -/
theorem actual_mean_cube_cutoff_budget {g:X d→ℝ}(hg:LocallyIntegrable g volume)
    (G:PolarGradient univ g)(c:X d){r:ℝ}(hr:0<r):
    let m:=realCubeMean g c ((11/4)*r)
    let w:=fun x=>cubeCutoff c r x*(g x-m)
    Integrable w volume ∧
    ∃ W:PolarGradient univ w,
      W.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))*G.mass (openCube c (3*r)):=by
  let m:=realCubeMean g c ((11/4)*r)
  let v:=fun x=>g x-m
  let φ:=cubeCutoff c r
  let w:=fun x=>φ x*v x
  let B:=openCube c ((11/4)*r)
  let B':=openCube c (3*r)
  let K:=closedCube c ((5/2)*r)
  have hC:=annularCutoffC_pos
  have hv:LocallyIntegrable v volume:=datum_sub_const_locallyIntegrable hg m
  let V:=subtractConstantPolar hg G m
  have hφ:=cubeCutoff_smooth c r
  have hφK:=cubeCutoff_compact c hr
  have hS:tsupport φ⊆K:=by
    exact cubeCutoff_support c hr
  have hφb(x:X d):‖φ x‖≤1:=by
    rw [Real.norm_of_nonneg (cubeCutoff_range c r x).1]
    exact (cubeCutoff_range c r x).2
  have hw:Integrable w volume:=compact_cutoff_integrable hv hφ.continuous hφK
  obtain ⟨W,hW⟩:=actualBV_cutoff_mass_bound hv V hφ hφK (closedCube_isClosed c ((5/2)*r)).measurableSet hS 1 zero_le_one hφb
  have hKsub:K⊆B':=closedCube_subset_openCube c (by linarith)
  have hGi:G.mass B'≠⊤:=(measure_mono (subset_univ _)).trans_lt G.finite |>.ne
  have hGi':G.mass K≠⊤:=(measure_mono (subset_univ _)).trans_lt G.finite |>.ne
  have hGM:(V.mass K).toReal≤(G.mass B').toReal:=ENNReal.toReal_mono hGi (measure_mono hKsub)
  have hInt:Integrable (fun x=>|v x|) (volume.restrict B):=(localIntegrable_cube hv c ((11/4)*r)).abs
  have hp:=bv_poincare_cube hg G c (by positivity:0<(11/4)*r) (show (11/4)*r<3*r by linarith)
  change (∫⁻ x in B,ENNReal.ofReal |v x|)≤(2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*((11/4)*r)))*G.mass B' at hp
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>abs_nonneg _),
    ←show ENNReal.ofReal ((2:ℝ)^d)=(2:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat],←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_toReal hGi,←ENNReal.ofReal_mul (by positivity)] at hp
  have hp':(∫x in B,|v x|)≤(2:ℝ)^d*((11/2)*(d:ℝ)*r)*(G.mass B').toReal:=by
    have H:=(ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(2:ℝ)^d*((d:ℝ)*(2*((11/4)*r)))*(G.mass B').toReal)).mp hp
    simpa only [show (d:ℝ)*(2*((11/4)*r))=(11/2)*(d:ℝ)*r by ring] using H
  have hder(i:Fin d):(∫ x,|v x*fderiv ℝ φ x (EuclideanSpace.single i 1)|)≤
      annularCutoffC*11*(d:ℝ)^2*2^d*(G.mass B').toReal:=by
    let e:=EuclideanSpace.single i (1:ℝ)
    have he:‖e‖=1:=by simp [e]
    let E:=fun x=>|v x*fderiv ℝ φ x e|
    let T:=2*(d:ℝ)*annularCutoffC/r
    have hT:0≤ T:=by positivity
    have hE:Integrable E volume:=(local_test_product_integrable hv φ (hφ.of_le (by norm_num)) hφK e).abs
    have hJ:Integrable (B.indicator (fun x=>T*|v x|)) volume:=(integrable_indicator_iff (openCube_measurable _ _)).mpr (hInt.const_mul T)
    have hP:∀x,E x≤ B.indicator (fun x=>T*|v x|) x:=by
      intro x
      by_cases hx:x∈B
      · rw [indicator_of_mem hx]
        unfold E
        rw [abs_mul,mul_comm (|v x|)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have H:=cubeCutoff_deriv_bound c hr x e
        simpa only [he,mul_one,T,φ] using H
      · rw [indicator_of_notMem hx]
        have hnot:x∉closedCube c ((5/2)*r):=by
          intro hy
          apply hx
          exact closedCube_subset_openCube c (by linarith) hy
        unfold E φ
        rw [cubeCutoff_deriv_zero_outside c hr hnot,_root_.zero_apply,mul_zero,abs_zero]
    calc
      _=∫x,E x:=rfl
      _≤∫x,B.indicator (fun x=>T*|v x|) x:=integral_mono hE hJ hP
      _=T*(∫x in B,|v x|):=by rw [integral_indicator (openCube_measurable _ _),integral_const_mul]
      _≤ T*((2:ℝ)^d*((11/2)*(d:ℝ)*r)*(G.mass B').toReal):=mul_le_mul_of_nonneg_left hp' hT
      _=_:=by unfold T;field_simp <;> ring
  refine ⟨hw,W,hW.trans ?_⟩
  calc
    _≤∑ i:Fin d,ENNReal.ofReal (3*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal):=by
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      linarith [hGM,hder i]
    _=ENNReal.ofReal (3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))*G.mass B':=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
      rw [show (d:ℝ)*(3*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal)=
        3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)*(G.mass B').toReal by ring,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hGi]

end
end R17

end

/-! ## R17.GenericApertureLocalReceiver -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}[Nonempty (Fin d)]

/-- An explicitly proved uniform global BV estimate for the signed
restricted-interval operator. The actual averaging family supplies this
interface, not a hypothesis on the localized conclusion. -/
def GlobalSignedBandBudget (S:Set ℝ→(X d→ℝ)→X d→ℝ)(C:ℝ):Prop:=
  ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→I⊆Ioi 0→
  ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
    LocallyIntegrable (S I g) volume ∧
    ∃ H:PolarGradient univ (S I g),H.mass univ≤ ENNReal.ofReal C*G.mass univ

/-- Exact local signed-shift identity derived from the support of
the actual averaging family; only the local input identity is required. -/
def LocalSignedBandShift (S:Set ℝ→(X d→ℝ)→X d→ℝ):Prop:=
  ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
  ∀g:X d→ℝ,Integrable g volume→∀w:X d→ℝ,Integrable w volume→
  ∀c:X d,∀r:ℝ,0<r→2*t≤ r→∀m:ℝ,
  (∀x∈closedCube c (2*r),g x-w x=m)→
    (fun x=>S I g x-S I w x)=ᵐ[(volume:Measure (X d)).restrict (openCube c r)]fun _=>m

/-- Genuine operator-independent cutoff receiver: exact source triple
cube and radius threshold, for every nonempty positive convex interval.
Both premises are substantive concrete averaging theorems proved
separately; no local variation assertion is assumed. -/
theorem generic_signedBand_local_BV (S:Set ℝ→(X d→ℝ)→X d→ℝ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget S C)(hShift:LocalSignedBandShift S):
    ∃D:ℝ,0<D ∧ ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
      ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
      ∀K:PolarGradient univ (S I g),∀c:X d,∀r:ℝ,0<r→2*t≤ r→
        K.mass (openCube c r)≤ ENNReal.ofReal D*G.mass (openCube c (3*r)):=by
  let E:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  have hcut:=annularCutoffC_pos
  have hd0:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hE:0<E:=by unfold E;positivity
  refine ⟨C*E,mul_pos hC hE,?_⟩
  intro I hI hn t ht hIt g hg G K c r hr htr
  have hp:I⊆Ioi (0:ℝ):=fun x hx=>(hIt hx).1
  obtain ⟨hUloc,U,hU⟩:=hGlobal I hI hn hp g hg G
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=hGlobal I hI hn hp w hw W
  have he:=hShift I hI hn t ht hIt g hg w hw c r hr htr m (by
    intro x hx
    unfold w
    rw [cubeCutoff_one c hr hx,one_mul]
    ring)
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤ V.mass univ:=measure_mono (subset_univ _)
    _≤ ENNReal.ofReal C*W.mass univ:=hV
    _≤ ENNReal.ofReal C*(ENNReal.ofReal E*G.mass (openCube c (3*r))):=mul_le_mul_right hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]


theorem generic_signedBand_local_BV_explicit (S:Set ℝ→(X d→ℝ)→X d→ℝ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget S C)(hShift:LocalSignedBandShift S):
    ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
      ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
      ∀K:PolarGradient univ (S I g),∀c:X d,∀r:ℝ,0<r→2*t≤ r→
        K.mass (openCube c r)≤ ENNReal.ofReal (C*(3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)))*G.mass (openCube c (3*r)):=by
  let E:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  intro I hI hn t ht hIt g hg G K c r hr htr
  have hp:I⊆Ioi (0:ℝ):=fun x hx=>(hIt hx).1
  obtain ⟨hUloc,U,hU⟩:=hGlobal I hI hn hp g hg G
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=hGlobal I hI hn hp w hw W
  have he:=hShift I hI hn t ht hIt g hg w hw c r hr htr m (by
    intro x hx
    unfold w
    rw [cubeCutoff_one c hr hx,one_mul]
    ring)
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤ V.mass univ:=measure_mono (subset_univ _)
    _≤ ENNReal.ofReal C*W.mass univ:=hV
    _≤ ENNReal.ofReal C*(ENNReal.ofReal E*G.mass (openCube c (3*r))):=mul_le_mul_right hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]

end
end R17

end

/-! ## R17.GeneralActualLocalShift -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

lemma general_sample_cube {c x y:X d}{r s t:ℝ}
    (hr:0<r)(hs:0<s)(hst:s≤ t)(htr:2*t≤ r)(hx:x∈openCube c r)
    {b:X d}(hb:‖b‖≤1)(hy:‖y-(x-s • b)‖≤ s):
    y∈closedCube c (2*r):=by
  have h1:‖y-x‖≤2*s:=by
    have H:=norm_sub_le_norm_sub_add_norm_sub y (x-s • b) x
    have H':‖x-s • b-x‖≤ s:=by
      rw [show x-s • b-x=-(s • b) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left hb hs.le).trans_eq (mul_one _)
    linarith
  intro i
  have hi:|y i-x i|≤‖y-x‖:=by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  have H:=abs_add_le (y i-x i) (x i-c i)
  rw [show y i-x i+(x i-c i)=y i-c i by ring] at H
  linarith [hx i]

lemma generalParameter_const_shift {J:Set ℝ}{g w:X d→ℝ}(hg:Integrable g volume)(hw:Integrable w volume)
    {c x:X d}{r t m:ℝ}(hr:0<r)(ht:0<t)(htr:2*t≤ r)(hx:x∈openCube c r)
    (hJ:J⊆Ioc 0 t)(hLocal:∀y∈closedCube c (2*r),g y-w y=m)
    (p:GeneralParameter F J):
    generalParameterValue F g x p-generalParameterValue F w x p=m:=by
  let k:=(F p.i).κ
  let z:=x-p.r • p.b
  have hs:0<p.r:=(hJ p.hr).1
  have hst:p.r≤ t:=(hJ p.hr).2
  have hb:‖p.b‖≤1:=by simpa using (F p.i).L.bounded_body p.hb
  unfold generalParameterValue pairValue
  rw [kernelAvg_density k g z hs,kernelAvg_density k w z hs,
    ←integral_sub (kernelAvg_product_integrable k hg z hs) (kernelAvg_product_integrable k hw z hs)]
  have he:∀y,g y*scaledDensity k p.r (y-z)-w y*scaledDensity k p.r (y-z)=m*scaledDensity k p.r (y-z):=by
    intro y
    by_cases h:scaledDensity k p.r (y-z)=0
    · simp [h]
    · have hy:‖y-(x-p.r • p.b)‖≤ p.r:=by
        simpa [z] using scaledDensity_support k hs h
      rw [←sub_mul,hLocal y (general_sample_cube hr hs hst htr hx hb hy)]
  simp_rw [he]
  rw [integral_const_mul]
  have hMass:∫y,scaledDensity k p.r (y-z)=1:=by
    simpa [kernelAvg,densityLaw_probability k] using (kernelAvg_density k (fun _=>1) z hs).symm
  rw [hMass,mul_one]

/-- True local signed-shift for arbitrary, even uncountably indexed,
actual source kernels and convex bodies. Only pointwise agreement
up to a constant on the doubled cube is required. -/
theorem generalBand_local_signed_shift (hρ:0≤ρ):
    LocalSignedBandShift (fun I g=>generalBand F g I):=by
  intro J _ hJn t ht hJ g hg w hw c r hr htr m hLocal
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  have hFin(q:X d→ℝ)(hq:Integrable q volume):
      ∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |q y|) x≠⊤:=
    apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) (by norm_num) _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hq.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem (μ:=volume) (openCube_measurable c r),ae_restrict_of_ae (hFin g hg),ae_restrict_of_ae (hFin w hw)] with x hx hMg hMw
  have hB(q:X d→ℝ)(hq:Integrable q volume)(hMq:R136.posMax 1 (fun y=>ENNReal.ofReal |q y|) x≠⊤):
      BddAbove (range (generalParameterValue F q x (J:=J))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|q y|) x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hq (fun r hr=>(hJ hr).1) x p hMq)
  have hV(p:GeneralParameter F J):generalParameterValue F g x p=generalParameterValue F w x p+m:=by
    linarith [generalParameter_const_shift F hg hw hr ht htr hx hJ hLocal p]
  have he:generalBand F g J x=generalBand F w J x+m:=by
    unfold generalBand
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      rw [hV p]
      exact add_le_add_left (le_csSup (hB w hw hMw) (mem_range_self p)) m
    · apply (le_sub_iff_add_le).mp
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      apply (le_sub_iff_add_le).mpr
      rw [←hV p]
      exact le_csSup (hB g hg hMg) (mem_range_self p)
  change generalBand F g J x-generalBand F w J x=m
  linarith

end
end R17

end

/-! ## R17.GeneralLargeBand -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

lemma kernelAvg_BV_translation (k:GeneralDensity d B){g:X d→ℝ}(hg:Integrable g volume)
    (G:PolarGradient univ g)(c v:X d){r a:ℝ}(ha:0<a)(hr:a≤ r):
    |kernelAvg k g (c+v) r-kernelAvg k g c r|≤
      (B/a^d)*‖v‖*(G.mass univ).toReal:=by
  let w:=fun y=>g (y+v)
  have hw:Integrable w volume:=((measurePreserving_add_right volume v).integrable_comp hg.1).mpr hg
  have he:kernelAvg k g (c+v) r=kernelAvg k w c r:=by
    unfold kernelAvg w
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    congr 1
    abel
  rw [he]
  have H:=bv_translation_lintegral hg.locallyIntegrable G v
  change (∫⁻ x,ENNReal.ofReal |w x-g x| ∂volume)≤ ENNReal.ofReal ‖v‖*G.mass univ at H
  have hInt:Integrable (fun x=>|w x-g x|) volume:=(hw.sub hg).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (norm_nonneg _)] at H
  have Hr:∫x,|w x-g x|≤‖v‖*(G.mass univ).toReal:=(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
  exact (kernelAvg_L1_bound k hw hg c ha hr).trans
    ((mul_le_mul_of_nonneg_left Hr (div_nonneg hB (pow_nonneg ha.le _))).trans_eq (by ring))

/-- Actual arbitrary rough-family large-radius signed supremum:
a single Lipschitz coefficient and absolute bound hold over all radii
≥a, without a maximizing-pair or continuity-of-density assumption. -/
theorem generalBand_large_lipschitz (hρ:0≤ρ){J:Set ℝ}(hJn:J.Nonempty)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤ r){g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g):
    (∃ L:ℝ≥0,LipschitzWith L (generalBand F g J)) ∧
    ∃M:ℝ,0≤ M ∧∀x,|generalBand F g J x|≤ M:=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let i:I0:=Classical.choice inferInstance
  have hB:0≤ B:=((F i).κ.nonnegative 0).trans ((F i).κ.bounded 0)
  let L:ℝ≥0:=⟨(B/a^d)*(G.mass univ).toReal,by positivity⟩
  let M:ℝ:=(B/a^d)*(∫x,|g x|)
  have hM:0≤ M:=by unfold M;positivity
  refine ⟨⟨L,?_⟩,M,hM,?_⟩
  · have hP(p:GeneralParameter F J)(x y:X d):
        |generalParameterValue F g x p-generalParameterValue F g y p|≤(L:ℝ)*dist x y:=by
      have H:=kernelAvg_BV_translation (F p.i).κ hg G (y-p.r • p.b) (x-y) ha (hJ p.r p.hr)
      unfold generalParameterValue pairValue
      rw [show y-p.r • p.b+(x-y)=x-p.r • p.b by abel] at H
      have hLval : (L:ℝ) = (B/a^d)*(G.mass univ).toReal := rfl
      rw [hLval,dist_eq_norm]
      exact H.trans_eq (by ring)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    apply abs_le.mpr
    have hSup(z w:X d):generalBand F g J z≤ generalBand F g J w+(L:ℝ)*dist z w:=by
      unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      have H:=hP p z w
      have H':=le_csSup (generalBand_value_bddAbove F hg ha hJ w) (mem_range_self p)
      linarith [le_abs_self (generalParameterValue F g z p-generalParameterValue F g w p)]
    have h:=hSup y x
    rw [dist_comm y x] at h
    exact ⟨by linarith,by linarith [hSup x y]⟩
  · intro x
    have hP(p:GeneralParameter F J):|generalParameterValue F g x p|≤ M:=by
      have H:=generalParameterValue_L1_bound F hg (integrable_zero (X d) ℝ volume) ha hJ x p
      have he:generalParameterValue F (fun _=>0) x p=0:=by simp [generalParameterValue,pairValue,kernelAvg]
      change |generalParameterValue F g x p - generalParameterValue F (fun _ => 0) x p| ≤ B/a^d*(∫y,|g y-0| ∂volume) at H
      rw [he,sub_zero] at H
      simpa [M] using H
    unfold generalBand
    apply abs_le.mpr
    refine ⟨?_,csSup_le (range_nonempty _) (fun z hz=>by obtain ⟨p,rfl⟩:=hz;exact (abs_le.mp (hP p)).2)⟩
    let p:GeneralParameter F J:=Classical.choice inferInstance
    exact (abs_le.mp (hP p)).1.trans (le_csSup (generalBand_value_bddAbove F hg ha hJ x) (mem_range_self p))

/-- Splitting a true radius interval into its small and large portions
gives the actual maximum of the two signed suprema at a.e. finite
points. No countability premise on the averaging family. -/
theorem generalBand_split_ae (hρ:0≤ρ){J:Set ℝ}(hJ:∀r∈J,0<r)
    {t:ℝ}(hL:(J∩Ioc 0 t).Nonempty)(hH:(J∩Ici t).Nonempty)
    {g:X d→ℝ}(hg:Integrable g volume):
    generalBand F g J=ᵐ[(volume:Measure (X d))]fun x=>max (generalBand F g (J∩Ioc 0 t) x) (generalBand F g (J∩Ici t) x):=by
  have hFin:∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) (by norm_num) _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ (hL.mono inter_subset_left)
  letI:Nonempty (GeneralParameter F (J∩Ioc 0 t)):=generalParameter_nonempty F hρ hL
  letI:Nonempty (GeneralParameter F (J∩Ici t)):=generalParameter_nonempty F hρ hH
  filter_upwards [hFin] with x hx
  have hB(T:Set ℝ)(hT:T⊆J):BddAbove (range (generalParameterValue F g x (J:=T))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hg (fun r hr=>hJ r (hT hr)) x p hx)
  change generalBand F g J x=max (generalBand F g (J∩Ioc 0 t) x) (generalBand F g (J∩Ici t) x)
  apply le_antisymm
  · unfold generalBand
    apply csSup_le (range_nonempty _)
    rintro _ ⟨p,rfl⟩
    by_cases h:p.r≤ t
    · let q:GeneralParameter F (J∩Ioc 0 t):=⟨p.i,p.r,⟨p.hr,hJ p.r p.hr,h⟩,p.b,p.hb⟩
      exact (le_csSup (hB _ inter_subset_left) (mem_range_self q)).trans (le_max_left _ _)
    · let q:GeneralParameter F (J∩Ici t):=⟨p.i,p.r,⟨p.hr,le_of_lt (lt_of_not_ge h)⟩,p.b,p.hb⟩
      exact (le_csSup (hB _ inter_subset_left) (mem_range_self q)).trans (le_max_right _ _)
  · apply max_le
    · unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      let q:GeneralParameter F J:=⟨p.i,p.r,p.hr.1,p.b,p.hb⟩
      exact le_csSup (hB _ (subset_refl _)) (mem_range_self q)
    · unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      let q:GeneralParameter F J:=⟨p.i,p.r,p.hr.1,p.b,p.hb⟩
      exact le_csSup (hB _ (subset_refl _)) (mem_range_self q)

end
end R17

end

/-! ## R17.PolarMeasureDomination -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- A weighted distribution test bound implies the same compact-set
bound on the actual coordinate vector measure. -/
theorem compact_polar_test_bound {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤ B)
    (hT:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→∀v:X d,
      |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤ B*‖v‖*(∫x,|φ x| ∂μ))
    {K:Set (X d)}(hK:IsCompact K)(v:X d):
    |∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤ B*‖v‖*(μ K).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let ν:=G.mass+μ
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have H:∀ε:ℝ,0<ε→|∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤
      B*‖v‖*(μ K).toReal+(B+1)*‖v‖*ε:=by
    intro ε hε
    obtain ⟨O,hKO,hO,_,hDiff⟩:=hK.measurableSet.exists_isOpen_diff_lt (μ:=ν)
      (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    obtain ⟨φ,hφ,hφK,hS,hRange,hOne⟩:=compact_smooth_cutoff hK hO hKO
    have hI:Integrable φ μ:=hφ.continuous.integrable_of_hasCompactSupport hφK
    have hA:(∫x,|φ x| ∂μ)≤(μ O).toReal:=by
      calc
        _≤∫x,O.indicator (fun _=>(1:ℝ)) x ∂μ:=by
          apply integral_mono hI.abs ((integrable_const 1).indicator hO.measurableSet)
          intro x
          change |φ x|≤ O.indicator (fun _=>1) x
          by_cases hx:x∈O
          · rw [abs_of_nonneg (hRange x).1,indicator_of_mem hx]
            exact (hRange x).2
          · have hZ:φ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hS h))
            simp [hZ,hx]
        _=_:=by rw [integral_indicator hO.measurableSet,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
    have hGdiff:(G.mass (O\K)).toReal≤ε:=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((show G.mass≤ν from Measure.le_add_right le_rfl) _ |>.trans hDiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have hMdiff:(μ (O\K)).toReal≤ε:=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((show μ≤ν from Measure.le_add_left le_rfl) _ |>.trans hDiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have hMass: (μ O).toReal≤(μ K).toReal+ε:=by
      have H:=measure_diff_add_inter (μ:=μ) O hK.measurableSet
      rw [inter_eq_right.mpr hKO] at H
      rw [←H,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    have hX:=hT φ hφ hφK v
    have hY:=compact_test_inner_error G v hK.measurableSet hO.measurableSet hKO φ hφ.continuous hφK hS hRange hOne
    let X:ℝ:=∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass
    let Y:ℝ:=∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass
    change |Y|≤ _
    have hXY:|Y|≤|X|+|X-Y|:=by
      calc
        _=|X-(X-Y)|:=by rw [sub_sub_cancel]
        _≤ _:=abs_sub _ _
    exact hXY.trans (by
      have hX':|X|≤ B*‖v‖*((μ K).toReal+ε):=hX.trans (mul_le_mul_of_nonneg_left (hA.trans hMass) (by positivity))
      have hY':|X-Y|≤‖v‖*ε:=hY.trans (mul_le_mul_of_nonneg_left hGdiff (norm_nonneg _))
      linarith [hX',hY'])
  have HT:Tendsto (fun n:ℕ=>B*‖v‖*(μ K).toReal+(B+1)*‖v‖*(1/((n:ℝ)+1))) atTop
      (𝓝 (B*‖v‖*(μ K).toReal)):=by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((B+1)*‖v‖))
  exact ge_of_tendsto' HT (fun n=>H _ (by positivity))

/-- On a measurable region where an actual polar direction has inner
product ≥1/d, the compact test bound dominates its mass quantitatively. -/
lemma polar_direction_mass_bound {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤ B)
    (hT:∀K:Set (X d),IsCompact K→∀v:X d,
      |∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤ B*‖v‖*(μ K).toReal)
    {A:Set (X d)}(hA:MeasurableSet A)(v:X d)(hv:‖v‖=1)
    (hDir:∀x∈A,1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) v):
    G.mass A≤ ENNReal.ofReal ((d:ℝ)*B)*μ A:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  by_contra hn
  push_neg at hn
  obtain ⟨K,hKA,hK,hKmass⟩:=hA.exists_lt_isCompact hn
  have H:=hT K hK v
  rw [hv,mul_one] at H
  have hInt:(1/(d:ℝ))*(G.mass K).toReal≤∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass:=by
    have H:=setIntegral_mono_on (integrableOn_const (C:=1/(d:ℝ)) (hs:=measure_ne_top _ _))
      (polar_inner_integrable G v).integrableOn hK.measurableSet (fun x hx=>hDir x (hKA hx))
    rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm] at H
    exact H
  have hRe:(G.mass K).toReal≤(d:ℝ)*B*(μ K).toReal:=by
    have hI:=hInt.trans ((le_abs_self _).trans H)
    rw [one_div_mul_eq_div] at hI
    exact ((div_le_iff₀ hd').mp hI).trans_eq (by ring)
  have hKle:G.mass K≤ ENNReal.ofReal ((d:ℝ)*B)*μ K:=by
    rw [←ENNReal.ofReal_toReal (measure_ne_top G.mass K),←ENNReal.ofReal_toReal (measure_ne_top μ K),←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hRe
  exact (not_lt_of_ge (hKle.trans (mul_le_mul_right (measure_mono hKA) _))) hKmass

/-- Quantitative measure domination from actual weighted directional
tests, with dimension-dependent coefficient (sufficient for all
endpoint estimates here). No BV structure axiom is used. -/
theorem polar_measure_domination {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤ B)
    (hT:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→∀v:X d,
      |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤ B*‖v‖*(∫x,|φ x| ∂μ)):
    G.mass≤ ENNReal.ofReal (2*(d:ℝ)^2*B) • μ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  let e:Fin d→X d:=fun i=>EuclideanSpace.single i 1
  have he(i:Fin d):‖e i‖=1:=by simp [e]
  have heI(x:X d)(i:Fin d):@inner ℝ _ _ x (e i)=x i:=by
    simp [e,EuclideanSpace.inner_single_right]
  let P:=fun i=>{x:X d|1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (e i)}
  let N:=fun i=>{x:X d|1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (-e i)}
  have hP(i:Fin d):MeasurableSet (P i):=measurableSet_le measurable_const (G.polar_measurable.inner measurable_const)
  have hN(i:Fin d):MeasurableSet (N i):=measurableSet_le measurable_const (G.polar_measurable.inner measurable_const)
  have hCover:∀ᵐ x ∂G.mass,x∈⋃i:Fin d,P i∪N i:=by
    filter_upwards [G.polar_unit] with x hx
    by_contra hn
    have hLt:∀i:Fin d,|(G.polar x) i|<1/(d:ℝ):=by
      intro i
      have hn':x∉P i∪N i:=fun H=>hn (mem_iUnion.mpr ⟨i,H⟩)
      have h1:¬ (1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (e i)):=fun H=>hn' (Or.inl H)
      have h2:¬ (1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (-e i)):=fun H=>hn' (Or.inr H)
      rw [heI] at h1
      rw [inner_neg_right,heI] at h2
      exact abs_lt.mpr ⟨by linarith [not_le.mp h2],not_le.mp h1⟩
    have H:(∑i:Fin d,|(G.polar x) i|)<∑i:Fin d,1/(d:ℝ):=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hLt i)
    have HH:(∑i:Fin d,1/(d:ℝ))=1:=by simp;field_simp
    linarith [euclidean_norm_le_coord_sum (G.polar x)]
  apply Measure.le_iff.mpr
  intro A hA
  have hEq:A=ᵐ[G.mass]⋃i:Fin d,(A∩P i)∪(A∩N i):=by
    filter_upwards [hCover] with x hx
    change (x∈A)↔(x∈⋃i:Fin d,(A∩P i)∪(A∩N i))
    constructor
    · intro ha
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hi.elim (fun h=>Or.inl ⟨ha,h⟩) (fun h=>Or.inr ⟨ha,h⟩)⟩
    · intro H
      obtain ⟨i,hi⟩:=mem_iUnion.mp H
      exact hi.elim And.left And.left
  have hPC(i:Fin d):G.mass (A∩P i)≤ ENNReal.ofReal ((d:ℝ)*B)*μ A:=
    (polar_direction_mass_bound G μ hB (fun _ hk=>compact_polar_test_bound G μ hB hT hk)
      (hA.inter (hP i)) (e i) (he i) (fun _ hx=>hx.2)).trans
      (mul_le_mul_right (measure_mono inter_subset_left) _)
  have hNC(i:Fin d):G.mass (A∩N i)≤ ENNReal.ofReal ((d:ℝ)*B)*μ A:=
    (polar_direction_mass_bound G μ hB (fun _ hk=>compact_polar_test_bound G μ hB hT hk)
      (hA.inter (hN i)) (-e i) (by rw [norm_neg,he]) (fun _ hx=>hx.2)).trans
      (mul_le_mul_right (measure_mono inter_subset_left) _)
  rw [measure_congr hEq,Measure.smul_apply,smul_eq_mul]
  calc
    _≤∑'i:Fin d,G.mass ((A∩P i)∪(A∩N i)):=measure_iUnion_le _
    _≤∑'i:Fin d,(ENNReal.ofReal ((d:ℝ)*B)*μ A+ENNReal.ofReal ((d:ℝ)*B)*μ A):=
      ENNReal.tsum_le_tsum (fun i=>(measure_union_le _ _).trans (add_le_add (hPC i) (hNC i)))
    _=_:=by
      simp only [tsum_fintype,←two_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←mul_assoc,←mul_assoc,show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp]
      have hscalar : ENNReal.ofReal (d:ℝ)*2*ENNReal.ofReal ((d:ℝ)*B) = ENNReal.ofReal (2*(d:ℝ)^2*B) := by
        rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      exact congrArg (fun t : ℝ≥0∞ => t * μ A) hscalar
end
end R17

end

/-! ## R17.BVMaxMassBound -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

lemma differencePolar_mass_le {u w:X d→ℝ}(hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w):
    (differencePolar hu hw G H).mass≤ G.mass+H.mass:=by
  let μ:=G.mass+H.mass
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  change μ.withDensity (fun x=>ENNReal.ofReal ‖differenceDensity G H x‖)≤μ
  nth_rw 2 [←withDensity_one (μ:=μ)]
  apply withDensity_mono
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite G.mass μ
  letI : H.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite H.mass μ
  filter_upwards [pullPolar_norm G μ hG,pullPolar_norm H μ hH,Measure.rnDeriv_lt_top G.mass μ,
    Measure.rnDeriv_lt_top H.mass μ,Measure.rnDeriv_add G.mass H.mass μ,Measure.rnDeriv_self μ] with x hx hy hxt hyt hsum hself
  have he:G.mass.rnDeriv μ x+H.mass.rnDeriv μ x=1:=hsum.symm.trans hself
  change ENNReal.ofReal ‖pullPolar G μ x-pullPolar H μ x‖≤1
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [hx,hy,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hxt.ne,ENNReal.ofReal_toReal hyt.ne,he]

lemma polar_weighted_test {u:X d→ℝ}(G:PolarGradient univ u)
    (φ:X d→ℝ)(hφ:Continuous φ)(hK:HasCompactSupport φ)(v:X d):
    |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤‖v‖*(∫x,|φ x| ∂G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [←Real.norm_eq_abs,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (polar_test_integrable G φ hφ hK v).norm ((hφ.integrable_of_hasCompactSupport hK).abs.const_mul _)
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*@inner ℝ _ _ (G.polar x) v‖≤‖v‖*|φ x|
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq ?_) (abs_nonneg _)
  rw [hx,one_mul]

lemma actual_max_abs_identity (u w:ℝ):max u w=(u+w+|u-w|)/2:=by
  rcases le_total u w with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring

/-- Actual variation of the maximum is dominated by both input
variations as measures (dimension factor is adequate here), directly
from weighted tests and the proven absolute-value chain rule. -/
theorem actualBV_max_mass_domination {u w:X d→ℝ}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)
    (K:PolarGradient univ (fun x=>max (u x) (w x))):
    K.mass≤ ENNReal.ofReal (4*(d:ℝ)^2) • (G.mass+H.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  let D:=differencePolar hu hw G H
  letI:IsFiniteMeasure D.mass:=⟨D.finite⟩
  have hD:D.mass≤μ:=differencePolar_mass_le hu hw G H
  have he:4*(d:ℝ)^2=2*(d:ℝ)^2*2:=by ring
  rw [he]
  apply polar_measure_domination K μ (by norm_num:0≤(2:ℝ))
  intro φ hφ hK v
  rw [←K.ibp φ hφ hK (subset_univ _) v,abs_neg]
  let F:=fun x=>fderiv ℝ φ x v
  let U:=∫x,u x*F x
  let W:=∫x,w x*F x
  let Z:=∫x,|u x-w x| *F x
  have hU:Integrable (fun x=>u x*F x) volume:=local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v
  have hW:Integrable (fun x=>w x*F x) volume:=local_test_product_integrable hw φ (hφ.of_le (by norm_num)) hK v
  have hAbs:LocallyIntegrable (fun x=>|u x-w x|) volume:=by
    have H := locallyIntegrableOn_univ.mp ((hu.sub hw).locallyIntegrableOn univ).norm
    change LocallyIntegrable (fun x => ‖u x-w x‖) volume at H
    simpa only [Real.norm_eq_abs] using H
  have hZ:Integrable (fun x=>|u x-w x| *F x) volume:=local_test_product_integrable hAbs φ (hφ.of_le (by norm_num)) hK v
  have h1:|U|≤‖v‖*(∫x,|φ x| ∂G.mass):=by
    rw [←abs_neg U,G.ibp φ hφ hK (subset_univ _) v]
    exact polar_weighted_test G φ hφ.continuous hK v
  have h2:|W|≤‖v‖*(∫x,|φ x| ∂H.mass):=by
    rw [←abs_neg W,H.ibp φ hφ hK (subset_univ _) v]
    exact polar_weighted_test H φ hφ.continuous hK v
  have h3:|Z|≤2*‖v‖*(∫x,|φ x| ∂μ):=
    (absolute_weighted_action (hu.sub hw) D φ hφ hK v).trans
      (mul_le_mul_of_nonneg_left (integral_mono_measure hD (Eventually.of_forall fun _=>abs_nonneg _)
        (hφ.continuous.integrable_of_hasCompactSupport hK).abs) (by positivity))
  have hInt:(∫x,|φ x| ∂μ)=(∫x,|φ x| ∂G.mass)+(∫x,|φ x| ∂H.mass):=
    integral_add_measure (hφ.continuous.integrable_of_hasCompactSupport hK).abs
      (hφ.continuous.integrable_of_hasCompactSupport hK).abs
  have hEq:(∫x,max (u x) (w x)*F x)=(U+W+Z)/2:=by
    have HH:∀x,max (u x) (w x)*F x=(u x*F x+w x*F x+|u x-w x| *F x)/2:=by
      intro x
      rw [actual_max_abs_identity]
      ring
    simp_rw [HH]
    rw [integral_div]
    change (∫x,((fun y=>u y*F y)+(fun y=>w y*F y)) x+|u x-w x| *F x)/2=(U+W+Z)/2
    rw [integral_add (hU.add hW) hZ]
    have hSum:=integral_add hU hW
    change (∫x,((fun y=>u y*F y)+(fun y=>w y*F y)) x)=U+W at hSum
    rw [hSum]
  change |∫x,max (u x) (w x)*F x|≤2*‖v‖*(∫x,|φ x| ∂μ)
  rw [hEq,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have H3:=abs_add_le (U+W) Z
  have H12:=abs_add_le U W
  rw [hInt] at h3 ⊢
  have hp:0≤‖v‖*((∫x,|φ x| ∂G.mass)+(∫x,|φ x| ∂H.mass)):=mul_nonneg (norm_nonneg _)
    (add_nonneg (integral_nonneg fun _=>abs_nonneg _) (integral_nonneg fun _=>abs_nonneg _))
  linarith

end
end R17

end

/-! ## R17.CubeCompactCover -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136 Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

lemma floor_grid_openCube {s:ℝ}(hs:0<s)(x:X d):
    x∈openCube (gridCenter s (fun i=>⌊x i/s⌋)) s:=by
  intro i
  have h1:=Int.floor_le (x i/s)
  have h2:=Int.lt_floor_add_one (x i/s)
  have H:0≤ x i-s*(⌊x i/s⌋:ℤ):=by
    have HH:((⌊x i/s⌋:ℤ):ℝ)*s≤ x i:=(le_div_iff₀ hs).mp h1
    linarith
  have H':x i-s*(⌊x i/s⌋:ℤ)<s:=by
    have HH:x i<((⌊x i/s⌋:ℤ)+1:ℝ)*s:=(div_lt_iff₀ hs).mp h2
    linarith
  change |x i-s*(⌊x i/s⌋:ℤ)|<s
  rwa [abs_of_nonneg H]

lemma near_floor_grid {s:ℝ}(hs:0<s)(x:X d){p:Fin d→ℤ}
    (hp:x∈openCube (gridCenter s p) (3*s))(i:Fin d):
    -4≤ p i-⌊x i/s⌋ ∧ p i-⌊x i/s⌋≤4:=by
  have h1:=Int.floor_le (x i/s)
  have h2:=Int.lt_floor_add_one (x i/s)
  have H:=abs_lt.mp (hp i)
  change -(3*s)<x i-s*(p i:ℝ) ∧ x i-s*(p i:ℝ)<3*s at H
  have Ha:(p i:ℝ)<x i/s+3:=by
    have HH:(p i:ℝ)-3<x i/s:= (lt_div_iff₀ hs).mpr (by linarith [H.1])
    linarith
  have Hb:x i/s-3<(p i:ℝ):=by
    have HH:x i/s<(p i:ℝ)+3:=(div_lt_iff₀ hs).mpr (by linarith [H.2])
    linarith
  have hlow:(-4:ℝ)≤(p i:ℝ)-(⌊x i/s⌋:ℤ):=by linarith
  have hhi:(p i:ℝ)-(⌊x i/s⌋:ℤ)≤4:=by linarith
  exact ⟨by exact_mod_cast hlow,by exact_mod_cast hhi⟩

/-- Uniform bounded overlap of triples of mesh cubes. No compactness or
separation assumption is needed beyond distinct lattice indices. -/
lemma triple_grid_overlap {s:ℝ}(hs:0<s)(P:Finset (Fin d→ℤ))(x:X d):
    (P.filter fun p=>x∈openCube (gridCenter s p) (3*s)).card≤9^d:=by
  let A:=P.filter fun p=>x∈openCube (gridCenter s p) (3*s)
  let f:↥A→(Fin d→Fin 9):=fun p i=>⟨(p.1 i-⌊x i/s⌋+4).toNat,by
    have H:=near_floor_grid hs x (Finset.mem_filter.mp p.2).2 i
    omega⟩
  have hf:Function.Injective f:=by
    intro p q h
    apply Subtype.ext
    funext i
    have hP:=near_floor_grid hs x (Finset.mem_filter.mp p.2).2 i
    have hQ:=near_floor_grid hs x (Finset.mem_filter.mp q.2).2 i
    have H:=congrArg (fun z:Fin d→Fin 9=>(z i).val) h
    change (p.1 i-⌊x i/s⌋+4).toNat=(q.1 i-⌊x i/s⌋+4).toNat at H
    omega
  have H:=Fintype.card_le_of_injective f hf
  simpa [A,Fintype.card_pi] using H

/-- A finite mesh of actual open cubes centered at integer multiples of
s covers every compact K; only cubes meeting K are retained, and their
triples lie in the 4ds metric thickening of K. -/
theorem compact_cube_cover {K:Set (X d)}(hK:IsCompact K){s:ℝ}(hs:0<s):
    ∃P:Finset (Fin d→ℤ),
      K⊆⋃p∈P,openCube (gridCenter s p) s ∧
      (∀p∈P,openCube (gridCenter s p) (3*s)⊆cthickening (4*(d:ℝ)*s) K) ∧
      ∀x:X d,(P.filter fun p=>x∈openCube (gridCenter s p) (3*s)).card≤9^d:=by
  obtain ⟨R,hR⟩:∃R:ℝ,K⊆closedBall 0 R:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (R/s))
  let P:Finset (Fin d→ℤ):=(gridBox d M).filter fun p=>(K∩openCube (gridCenter s p) s).Nonempty
  refine ⟨P,?_,?_,triple_grid_overlap hs P⟩
  · intro x hx
    let p:Fin d→ℤ:=fun i=>⌊x i/s⌋
    have hp:x∈openCube (gridCenter s p) s:=floor_grid_openCube hs x
    have hb:p∈gridBox d M:=by
      rw [gridBox_mem]
      intro i
      have hNorm:‖x‖≤ R:=by simpa using hR hx
      have H:|x i/s|<(M:ℝ):=by
        rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]
        exact ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i|≤‖x‖).trans hNorm).trans_lt
          ((div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hM))
      have HH:=abs_lt.mp H
      constructor
      · change -(M:ℤ)≤⌊x i/s⌋
        rw [Int.le_floor]
        exact_mod_cast HH.1.le
      · change ⌊x i/s⌋≤(M:ℤ)
        exact_mod_cast (Int.floor_le (x i/s)).trans HH.2.le
    have hP:p∈P:=Finset.mem_filter.mpr ⟨hb,⟨x,hx,hp⟩⟩
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hP,hp⟩⟩
  · intro p hp y hy
    obtain ⟨z,hz,hzp⟩: (K∩openCube (gridCenter s p) s).Nonempty:=(Finset.mem_filter.mp hp).2
    have h1:‖y-z‖≤4*(d:ℝ)*s:=by
      refine (euclidean_norm_le_coord_sum _).trans ?_
      simp only [PiLp.sub_apply]
      have H(i:Fin d):|y i-z i|≤4*s:=by
        have HH:=abs_sub (y i-gridCenter s p i) (z i-gridCenter s p i)
        rw [sub_sub_sub_cancel_right] at HH
        linarith [hy i,hzp i]
      exact (Finset.sum_le_sum fun i _=>H i).trans_eq (by simp;ring)
    exact mem_cthickening_of_dist_le y z _ K hz (by simpa [dist_eq_norm] using h1)

lemma grid_triple_measure_sum (μ:Measure (X d)){s:ℝ}(hs:0<s)(P:Finset (Fin d→ℤ))
    {O:Set (X d)}(hO:MeasurableSet O)(hsub:∀p∈P,openCube (gridCenter s p) (3*s)⊆O):
    ∑p∈P,μ (openCube (gridCenter s p) (3*s))≤(9:ℝ≥0∞)^d*μ O:=by
  let Q:=fun p:Fin d→ℤ=>openCube (gridCenter s p) (3*s)
  let f:=fun p:Fin d→ℤ=> (Q p).indicator (fun _=>(1:ℝ≥0∞))
  have he(p:Fin d→ℤ):μ (Q p)=∫⁻x,f p x ∂μ:=by
    unfold f
    rw [lintegral_indicator (openCube_measurable _ _),setLIntegral_const,one_mul]
  change ∑p∈P,μ (Q p)≤ _
  simp_rw [he]
  rw [←lintegral_finsetSum]
  · calc
      _≤∫⁻ x,O.indicator (fun _=>(9:ℝ≥0∞)^d) x ∂μ:=by
        apply lintegral_mono
        intro x
        change (∑p∈P,f p x)≤ O.indicator (fun _=>(9:ℝ≥0∞)^d) x
        by_cases hx:x∈O
        · rw [indicator_of_mem hx]
          have HH:(∑p∈P,f p x)=((P.filter fun p=>x∈Q p).card:ℝ≥0∞):=by
            unfold f Set.indicator
            rw [←Finset.sum_filter]
            simp
          rw [HH]
          exact_mod_cast triple_grid_overlap hs P x
        · rw [indicator_of_notMem hx]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro p hp
          exact indicator_of_notMem (fun H=>hx (hsub p hp H)) _
      _=_:=by rw [lintegral_indicator hO,setLIntegral_const]
  · intro p hp
    exact (measurable_const.indicator (openCube_measurable _ _))

end
end R17

end

/-! ## R17.ActualLipschitzNullMass -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine finite BV variation of a bounded global Lipschitz function
vanishes on every compact Lebesgue null set. This uses actual compact
Lipschitz polar construction and open-set distributional locality. -/
theorem actual_lipschitz_nullMass_compact {f:X d→ℝ}{L:ℝ≥0}(hL:LipschitzWith L f)
    {M:ℝ}(hM:0≤ M)(hb:∀x,|f x|≤ M)(G:PolarGradient univ f)
    {K:Set (X d)}(hK:IsCompact K)(hNull:volume K=0):G.mass K=0:=by
  obtain ⟨r,hr⟩:∃r:ℝ,K⊆closedBall 0 r:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let R:=r+1
  have hSub:K⊆ball (0:X d) R:=hr.trans (closedBall_subset_ball (by unfold R;linarith))
  obtain ⟨φ,hφ,hφK,_,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:X d) R) isOpen_univ (subset_univ _)
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hφK hφ (by norm_num)
  let w:=fun x=>φ x*f x
  have hW:=lipschitz_product_bounded hD hL zero_le_one hM
    (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2) hb
  have hWK:HasCompactSupport w:=hφK.mul_right
  let H:=compactLipschitzPolar hW hWK
  have hw:Integrable w volume:=hW.continuous.integrable_of_hasCompactSupport hWK
  have hf:LocallyIntegrable f volume:=hL.continuous.locallyIntegrable
  have he: (fun x=>f x-w x)=ᵐ[(volume:Measure (X d)).restrict (ball 0 R)]fun _=>0:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:X d)) (ε:=R))] with x hx
    simp [w,hOne x (ball_subset_closedBall hx)]
  have hE:=actualBV_mass_eq_on_open_const_difference hf hw.locallyIntegrable G H isOpen_ball he
  have hN:H.mass K=0:=compactLipschitzPolar_ac hW hWK hNull
  have hEq:G.mass K=H.mass K:=by
    have hh:=congrArg (fun μ:Measure (X d)=>μ K) hE
    simpa [Measure.restrict_apply hK.measurableSet,inter_eq_left.mpr hSub] using hh
  exact hEq.trans hN

end
end R17

end

/-! ## R17.GeneralActualSingular -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

def localCubeFactor (d:ℕ)(C:ℝ):ℝ:=C*(3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d))
def singularCubeFactor (d:ℕ)(C:ℝ):ℝ:=4*(d:ℝ)^2*localCubeFactor d C*(9:ℝ)^d

lemma localCubeFactor_pos {C:ℝ}(hC:0<C)(hd:0<d):0<localCubeFactor d C:=by
  have h:=annularCutoffC_pos
  unfold localCubeFactor
  positivity
lemma singularCubeFactor_pos {C:ℝ}(hC:0<C)(hd:0<d):0<singularCubeFactor d C:=by
  have h:=localCubeFactor_pos (d:=d) hC hd
  unfold singularCubeFactor
  positivity

lemma measure_small_cover_estimate (ν μ:Measure (X d))
    {D:ℝ}(hD:0≤ D){K O:Set (X d)}{s:ℝ}(hs:0<s)
    (hK:IsCompact K)(hO:IsOpen O)(hKO:cthickening (4*(d:ℝ)*s) K⊆O)
    (hLocal:∀c:X d,ν (openCube c s)≤ ENNReal.ofReal D*μ (openCube c (3*s))):
    ν K≤ ENNReal.ofReal (D*(9:ℝ)^d)*μ O:=by
  obtain ⟨P,hP,hSub,hCount⟩:=compact_cube_cover hK hs
  calc
    _≤ν (⋃p∈P,openCube (gridCenter s p) s):=measure_mono hP
    _≤∑p∈P,ν (openCube (gridCenter s p) s):=measure_biUnion_finset_le _ _
    _≤∑p∈P,ENNReal.ofReal D*μ (openCube (gridCenter s p) (3*s)):=
      Finset.sum_le_sum (fun p _=>hLocal (gridCenter s p))
    _=ENNReal.ofReal D*(∑p∈P,μ (openCube (gridCenter s p) (3*s))):=by rw [Finset.mul_sum]
    _≤ ENNReal.ofReal D*((9:ℝ≥0∞)^d*μ O):=
      mul_le_mul_right (grid_triple_measure_sum μ hs P hO.measurableSet (fun p hp=>(hSub p hp).trans hKO)) _
    _=_:=by rw [←mul_assoc,←show ENNReal.ofReal ((9:ℝ)^d)=(9:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(9:ℝ)),ENNReal.ofReal_ofNat],←ENNReal.ofReal_mul hD]

/-- Local cube estimate with the explicit source parameter t≤ℓ(Q)/4.
Global BV and the literal support/normalization are the only inputs. -/
theorem general_actual_local_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty){t:ℝ}(ht:0<t)(hJt:J⊆Ioc 0 t)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(K:PolarGradient univ (generalBand F g J))
    (c:X d){r:ℝ}(hr:0<r)(htr:2*t≤ r):
    K.mass (openCube c r)≤ ENNReal.ofReal (localCubeFactor d C)*G.mass (openCube c (3*r)):=
  generic_signedBand_local_BV_explicit (fun J g=>generalBand F g J) hC hGlobal
    (generalBand_local_signed_shift F hρ) J hJc hJn t ht hJt g hg G K c r hr htr

/-- Actual compact null-set estimate for unrestricted positive intervals.
For small radii use the proved triple-cube estimate on a finite mesh;
for large radii use the literal BV-translation Lipschitz estimate.
Splitting and the weighted lattice measure estimate handle all mixed
intervals without assuming continuity at singular points. -/
theorem general_actual_compact_null_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty)(hJp:J⊆Ioi 0)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(U:PolarGradient univ (generalBand F g J))
    {K:Set (X d)}(hK:IsCompact K)(hNull:volume K=0):
    U.mass K≤ ENNReal.ofReal (singularCubeFactor d C)*G.mass K:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let D:=localCubeFactor d C
  let E:=singularCubeFactor d C
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  have hD:0<D:=localCubeFactor_pos hC hd
  have hE:0<E:=singularCubeFactor_pos hC hd
  have hEO:U.mass K≤ ENNReal.ofReal E*G.mass K:=by
    rw [K.measure_eq_iInf_isOpen G.mass]
    simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hE) ENNReal.ofReal_ne_top]
    apply le_iInf
    intro O
    apply le_iInf
    intro hKO
    apply le_iInf
    intro hO
    obtain ⟨η,hη,hηsub⟩:=hK.exists_cthickening_subset_open hO hKO
    let s:=η/(4*(d:ℝ))
    let t:=s/2
    have hs:0<s:=by unfold s;positivity
    have ht:0<t:=by unfold t;positivity
    have hthick:cthickening (4*(d:ℝ)*s) K⊆O:=by
      have H:4*(d:ℝ)*s=η:=by unfold s;field_simp
      rwa [H]
    let JL:=J∩Ioc 0 t
    let JH:=J∩Ici t
    have hJLc:Convex ℝ JL:=hJc.inter (convex_Ioc _ _)
    have hJHc:Convex ℝ JH:=hJc.inter (convex_Ici _)
    have hJLp:JL⊆Ioi 0:=inter_subset_left.trans hJp
    have hJHp:JH⊆Ioi 0:=inter_subset_left.trans hJp
    have hJLt:JL⊆Ioc 0 t:=inter_subset_right
    have hJHlower:∀r∈JH,t≤ r:=fun r hr=>hr.2
    have hSmall(L:PolarGradient univ (generalBand F g JL))(hLn:JL.Nonempty):
        L.mass K≤ ENNReal.ofReal (D*(9:ℝ)^d)*G.mass O:=
      measure_small_cover_estimate L.mass G.mass hD.le hs hK hO hthick
        (fun c=>general_actual_local_from_global F hρ hC hGlobal hJLc hLn ht hJLt hg G L c hs (by unfold t;ring_nf;exact le_rfl))
    have hLarge(H:PolarGradient univ (generalBand F g JH))(hHn:JH.Nonempty):H.mass K=0:=by
      obtain ⟨⟨L,hL⟩,M,hM,hb⟩:=generalBand_large_lipschitz F hρ hHn ht hJHlower hg G
      exact actual_lipschitz_nullMass_compact hL hM hb H hK hNull
    have hCoeff:ENNReal.ofReal (D*(9:ℝ)^d)≤ ENNReal.ofReal E:=by
      apply ENNReal.ofReal_le_ofReal
      unfold E singularCubeFactor
      change D*(9:ℝ)^d≤4*(d:ℝ)^2*D*(9:ℝ)^d
      have hd1:1≤(d:ℝ):=by exact_mod_cast hd
      have H:1≤4*(d:ℝ)^2:=by nlinarith
      exact (le_mul_of_one_le_left (by positivity:D*(9:ℝ)^d≥0) H).trans_eq (by ring)
    by_cases hLn:JL.Nonempty
    · by_cases hHn:JH.Nonempty
      · obtain ⟨hUL,L,hL⟩:=hGlobal JL hJLc hLn hJLp g hg G
        obtain ⟨hUH,H,hH⟩:=hGlobal JH hJHc hHn hJHp g hg G
        have he:=generalBand_split_ae F hρ (fun r hr=>hJp hr) hLn hHn hg
        let V:=polarGradient_ae_congr U he
        have hMass:=actualBV_max_mass_domination hUL hUH L H V
        have HH:=hMass K
        change U.mass K≤(ENNReal.ofReal (4*(d:ℝ)^2) • (L.mass+H.mass)) K at HH
        rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hLarge H hHn,add_zero] at HH
        refine HH.trans ((mul_le_mul_right (hSmall L hLn) _).trans_eq ?_)
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold E singularCubeFactor D
        ring
      · have hEq:J=JL:=by
          ext r
          constructor
          · intro hr
            refine ⟨hr,hJp hr,?_⟩
            by_contra hn
            exact hHn ⟨r,hr,le_of_lt (lt_of_not_ge hn)⟩
          · exact fun h=>h.1
        let L:PolarGradient univ (generalBand F g JL):=polarGradient_ae_congr U (Eventually.of_forall (fun x=>congrArg (fun J=>generalBand F g J x) hEq))
        exact (hSmall L hLn).trans (mul_le_mul_left hCoeff _)
    · have hEq:J=JH:=by
        ext r
        constructor
        · intro hr
          refine ⟨hr,?_⟩
          change t≤ r
          exact le_of_not_gt (fun hn=>hLn ⟨r,hr,hJp hr,hn.le⟩)
        · exact fun h=>h.1
      have hHn:JH.Nonempty:=hEq ▸ hJn
      let H:PolarGradient univ (generalBand F g JH):=polarGradient_ae_congr U (Eventually.of_forall (fun x=>congrArg (fun J=>generalBand F g J x) hEq))
      have HH:=hLarge H hHn
      change U.mass K=0 at HH
      rw [HH]
      exact zero_le
  exact hEO

lemma measure_singular_apply_null (μ:Measure (X d))[IsFiniteMeasure μ]
    {A:Set (X d)}(hA:MeasurableSet A)(hNull:volume A=0):
    μ.singularPart volume A=μ A:=by
  have H:=μ.rnDeriv_add_singularPart (volume:Measure (X d))
  have hAC:volume.withDensity (μ.rnDeriv volume) A=0:=
    (withDensity_absolutelyContinuous _ _) hNull
  have HH:=congrArg (fun ν:Measure (X d)=>ν A) H
  change (volume.withDensity (μ.rnDeriv volume)+μ.singularPart volume) A=μ A at HH
  rw [Measure.add_apply,hAC,zero_add] at HH
  exact HH

/-- Source singular measure comparison on all measurable sets, via
actual compact inner regularity on a Lebesgue null carrier. -/
theorem general_actual_singular_from_global (hρ:0≤ρ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget (fun J g=>generalBand F g J) C)
    {J:Set ℝ}(hJc:Convex ℝ J)(hJn:J.Nonempty)(hJp:J⊆Ioi 0)
    {g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g)(U:PolarGradient univ (generalBand F g J)):
    U.mass.singularPart volume≤ ENNReal.ofReal (singularCubeFactor d C) • G.mass.singularPart volume:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure U.mass:=⟨U.finite⟩
  let μ:=U.mass.singularPart volume
  letI:IsFiniteMeasure μ:=isFiniteMeasure_of_le U.mass (Measure.singularPart_le _ _)
  have H:volume ⟂ₘ μ:=(U.mass.mutuallySingular_singularPart volume).symm
  obtain ⟨Z,hZ,hZN,hZμ⟩:=H
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul]
  have hEq:μ A=μ (A∩Z):=by
    have hE:(A:Set (X d))=ᵐ[μ](A∩Z:Set (X d)):=by
      have hz:∀ᵐ x ∂μ,x∈Z:=by rw [ae_iff];exact hZμ
      filter_upwards [hz] with x hx
      change x∈A ↔ x∈A∩Z
      simp [hx]
    exact measure_congr hE
  change μ A≤ _
  rw [hEq]
  apply le_of_not_gt
  intro hn
  obtain ⟨K,hKAZ,hK,hKm⟩:=(hA.inter hZ).exists_lt_isCompact (μ:=μ) hn
  have hKN:volume K=0:=measure_mono_null (hKAZ.trans inter_subset_right) hZN
  have hUc:=general_actual_compact_null_from_global F hρ hC hGlobal hJc hJn hJp hg G U hK hKN
  rw [←measure_singular_apply_null G.mass hK.measurableSet hKN] at hUc
  have hh:μ K≤ U.mass K:=Measure.singularPart_le _ _ _
  exact (not_lt_of_ge (hh.trans (hUc.trans (mul_le_mul_right (measure_mono (hKAZ.trans inter_subset_left)) _)))) hKm

end
end R17

end

/-! ## R17.GeneralFullBVTheorem -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Literal source Theorem 2.1: genuine arbitrary-cardinality
convex-body and bounded-density families; every nonempty positive
interval, all signed integrable BV data; actual local integrability,
total variation, singular measure domination and exact triple-cube
localization, with the actual strong value estimate in q-th moment
form. The constants depend only on structural parameters. -/
theorem actual_general_full_BV (n:ℕ)(hd:2≤ n+1){B ρ δ:ℝ}
    (hB:0≤ B)(hρ:0<ρ)(hδ:0<δ):
    ∃ C:ℝ,0<C ∧∀ {I0:Type*}[Nonempty I0](F:I0→GeneralPair (n+1) B ρ δ)
      (g:X (n+1)→ℝ)(hg:Integrable g volume)(G:PolarGradient univ g)
      {J:Set ℝ}(hJn:J.Nonempty)(hJp:J⊆Ioi 0)(hJc:OrdConnected J),
      LocallyIntegrable (generalBand F g J) volume ∧
      ∃ K:PolarGradient univ (generalBand F g J),
        K.mass univ≤ ENNReal.ofReal C*G.mass univ ∧
        K.mass.singularPart volume≤ ENNReal.ofReal C • G.mass.singularPart volume ∧
        (∀t:ℝ,0<t→J⊆Ioc 0 t→∀c:X (n+1),∀r:ℝ,0<r→t≤(2*r)/4→
          K.mass (openCube c r)≤ ENNReal.ofReal C*G.mass (openCube c (3*r))) ∧
        ((∫⁻x,ENNReal.ofReal (|generalBand F g J x|^(bvSobolevExponent (n+1))) ∂volume)≤
          (ENNReal.ofReal (generalKernelBallRatio (n+1) B))^(bvSobolevExponent (n+1))*
          ENNReal.ofReal ((2*((1+(1:ℝ))^(n+1))*(3:ℝ)^(n+1))*(bvSobolevExponent (n+1))*(2:ℝ)^(bvSobolevExponent (n+1)-1)/(bvSobolevExponent (n+1)-1))*
          ∫⁻x,ENNReal.ofReal (|g x|^(bvSobolevExponent (n+1))) ∂volume):=by
  let d:=n+1
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  obtain ⟨A,hA,HA⟩:=general_actual_global_BV n hd hB hρ hδ
  let D:=localCubeFactor d A
  let E:=singularCubeFactor d A
  have hD:0<D:=localCubeFactor_pos hA (by omega:d>0)
  have hE:0<E:=singularCubeFactor_pos hA (by omega:d>0)
  let C:=A+D+E
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro I0 _ F g hg G J hJn hJp hJc
  have hGlobal:GlobalSignedBandBudget (fun T f=>generalBand F f T) A:=by
    intro T hTc hTn hTp f hf H
    exact HA F f hf H hTn (fun r hr=>hTp hr) hTc.ordConnected
  obtain ⟨hLoc,K,hK⟩:=HA F g hg G hJn (fun r hr=>hJp hr) hJc
  refine ⟨hLoc,K,hK.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _),?_,?_,?_⟩
  · exact (general_actual_singular_from_global F hρ.le hA hGlobal hJc.convex hJn hJp hg G K).trans
      (by apply Measure.le_iff.mpr;intro S hS;rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _)
  · intro t ht hJt c r hr htr
    exact (general_actual_local_from_global F hρ.le hA hGlobal hJc.convex hJn ht hJt hg G K c hr (by linarith)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _)
  · exact general_actual_strong_endpoint n hd hB hρ hδ F g hg G hJn (fun r hr=>hJp hr) hJc

end
end R17

end

/-! ## R17.GeneralSourceDensity -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

/-- Source averaging densities are only specified up to Lebesgue null
sets. A bounded, supported measurable representative is constructed;
every literal average is unchanged, including signed inputs. -/
theorem general_density_of_ae {κ:X d→ℝ} (hκ:Integrable κ volume)
    (hn:∀ᵐz∂volume,0≤κ z) (hb:∀ᵐz∂volume,κ z≤ B)
    (hS:∀ᵐz∂volume,z∉closedBall (0:X d) 1→κ z=0)
    (hm:(∫z,κ z ∂volume)=1) (hB:0≤ B):
    ∃k:GeneralDensity d B,k.density=ᵐ[(volume:Measure (X d))]κ:=by
  let f:=hκ.1.mk κ
  have hmf:Measurable f:=hκ.1.stronglyMeasurable_mk.measurable
  let D:= (closedBall (0:X d) 1).indicator (fun z=>min B (max 0 (f z)))
  have hD:Measurable D:=(measurable_const.min (measurable_const.max hmf)).indicator measurableSet_closedBall
  have hDn:∀z,0≤ D z:=fun z=>indicator_nonneg (fun y _=>le_min hB (le_max_left _ _)) z
  have hDb(z:X d):D z≤ B:=by
    by_cases hz:z∈closedBall (0:X d) 1
    · unfold D;rw [indicator_of_mem hz];exact min_le_left _ _
    · unfold D;rw [indicator_of_notMem hz];exact hB
  have he:D=ᵐ[(volume:Measure (X d))]κ:=by
    filter_upwards [hκ.1.ae_eq_mk,hn,hb,hS] with z hz hzn hzb hs
    change κ z=f z at hz
    by_cases h:z∈closedBall (0:X d) 1
    · unfold D;rw [indicator_of_mem h,←hz,max_eq_right hzn,min_eq_right hzb]
    · unfold D;rw [indicator_of_notMem h,hs h]
  have hi:Integrable D volume:=hκ.congr he.symm
  have hd:(∫z,D z ∂volume)=1:=(integral_congr_ae he).trans hm
  have hs:Function.support D⊆closedBall (0:X d) 1:=fun z hz=>not_not.mp (fun hn=>hz (indicator_of_notMem hn _))
  exact ⟨⟨D,hD,hDn,hDb,hi,hd,hs⟩,he⟩

lemma source_density_actual_average (k:GeneralDensity d B) {κ:X d→ℝ}
    (he:k.density=ᵐ[(volume:Measure (X d))]κ)
    (g:X d→ℝ) (c:X d) (r:ℝ):
    kernelAvg k g c r=∫u,g (c+r • u)*κ u ∂volume:=by
  unfold kernelAvg
  rw [densityLaw_integral]
  apply integral_congr_ae
  filter_upwards [he] with u hu
  rw [hu,mul_comm]

end
end R17

end

/-! ## R17.JointValueAperture -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Enlarge radius at a fixed center to compare positive apertures.
Unlike a pointwise compactness argument this comparison is uniform in
all radii, all inputs, and all locations. -/
lemma posMax_aperture_ratio {a b:ℝ} (ha:0<a) (hab:a≤ b)
    (f:X d→ℝ≥0∞)(x:X d):
    R136.posMax b f x≤ ENNReal.ofReal ((b/a)^d)*R136.posMax a f x:=by
  have hb:=ha.trans_le hab
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with h
  · let R:=b/a*r
    have hR:0<R:=mul_pos (div_pos hb ha) h.1
    have hrR:r≤ R:=by
      exact (le_mul_iff_one_le_left h.1).mpr ((one_le_div ha).mpr hab)
    have hxy:dist y x≤ a*R:=by
      have he:a*R=b*r:=by unfold R;field_simp [ha.ne']
      rw [he];exact h.2
    have H:=R136.posAvg_le_max hR hxy (g:=f)
    have hV:=R136.volume_ball_scale y h.1
    have hVR:=R136.volume_ball_scale y hR
    have hM:(∫⁻ z in ball y r,f z ∂volume)≤∫⁻ z in ball y R,f z ∂volume:=lintegral_mono' (Measure.restrict_mono (ball_subset_ball hrR) le_rfl) le_rfl
    have hEq:volume (ball y R)=ENNReal.ofReal ((b/a)^d)*volume (ball y r):=by
      rw [hVR,hV]
      unfold R
      rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg (div_nonneg hb.le ha.le) _),mul_assoc]
    have hVpos:volume (ball y r)≠0:=(measure_ball_pos volume y h.1).ne'
    have hVfin:volume (ball y r)≠⊤:=measure_ball_lt_top.ne
    have hCpos:ENNReal.ofReal ((b/a)^d)≠0:=(ENNReal.ofReal_pos.mpr (pow_pos (div_pos hb ha) _)).ne'
    have hCfin:ENNReal.ofReal ((b/a)^d)≠⊤:=ENNReal.ofReal_ne_top
    calc
      R136.posBallAvg f y r≤(∫⁻z in ball y R,f z ∂volume)/volume (ball y r):=ENNReal.div_le_div_right hM _
      _=ENNReal.ofReal ((b/a)^d)*R136.posBallAvg f y R:=by
        unfold R136.posBallAvg
        rw [hEq]
        let C:=ENNReal.ofReal ((b/a)^d)
        let V:=volume (ball y r)
        let Z:=∫⁻z in ball y R,f z ∂volume
        change Z/V=C*(Z/(C*V))
        have hC0:C≠0:=hCpos
        have hCT:C≠⊤:=hCfin
        rw [div_eq_mul_inv Z V,div_eq_mul_inv Z (C*V),ENNReal.mul_inv (Or.inl hC0) (Or.inl hCT)]
        calc
          _=(C*C⁻¹)*(Z*V⁻¹):=by rw [ENNReal.mul_inv_cancel hC0 hCT,one_mul]
          _=_:=by ac_rfl
      _≤ _:=mul_le_mul_right H _
  · exact bot_le

/-- Real representative comparison on the common finite domain. -/
lemma maxReal_aperture_ratio {a b:ℝ} (ha:0<a) (hab:a≤ b)
    (f:X d→ℝ)(x:X d)
    (hF:R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤):
    maxReal b f x≤((b/a)^d)*maxReal a f x:=by
  have H:=posMax_aperture_ratio ha hab (fun y=>ENNReal.ofReal (f y)) x
  have hK:ENNReal.ofReal ((b/a)^d)*R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  have HH:=ENNReal.toReal_mono hK H
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)] at HH

lemma maxReal_aperture_difference {a b A:ℝ} (ha:0<a)(hb:0<b)(haA:a≤ A)(hbA:b≤ A)
    (f:X d→ℝ)(x:X d)
    (hF:R136.posMax A (fun y=>ENNReal.ofReal (f y)) x≠⊤):
    |maxReal b f x-maxReal a f x|≤
      ((max (b/a) (a/b))^d-1)*maxReal A f x:=by
  have hFa:R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤:=ne_top_of_le_ne_top hF (R136.posMax_mono_alpha haA _ x)
  have hFb:R136.posMax b (fun y=>ENNReal.ofReal (f y)) x≠⊤:=ne_top_of_le_ne_top hF (R136.posMax_mono_alpha hbA _ x)
  have hMa:maxReal a f x ≤ maxReal A f x:=ENNReal.toReal_mono hF (R136.posMax_mono_alpha haA _ x)
  have hMb:maxReal b f x ≤ maxReal A f x:=ENNReal.toReal_mono hF (R136.posMax_mono_alpha hbA _ x)
  by_cases h:a≤ b
  · have hmono:maxReal a f x ≤ maxReal b f x:=ENNReal.toReal_mono hFb (R136.posMax_mono_alpha h _ x)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have H:=maxReal_aperture_ratio ha h f x hFa
    have h1:1≤ b/a:=(one_le_div ha).mpr h
    have hC:0≤(b/a)^d-1:=sub_nonneg.mpr (one_le_pow₀ h1)
    have hP: (b/a)^d≤(max (b/a) (a/b))^d:=pow_le_pow_left₀ (div_nonneg hb.le ha.le) (le_max_left _ _) _
    calc
      _≤((b/a)^d-1)*maxReal a f x:=by linarith
      _≤((b/a)^d-1)*maxReal A f x:=mul_le_mul_of_nonneg_left hMa hC
      _≤ _:=mul_le_mul_of_nonneg_right (sub_le_sub_right hP _) ENNReal.toReal_nonneg
  · have h':b≤ a:=le_of_not_ge h
    have hmono:maxReal b f x ≤ maxReal a f x:=ENNReal.toReal_mono hFa (R136.posMax_mono_alpha h' _ x)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono),neg_sub]
    have H:=maxReal_aperture_ratio hb h' f x hFb
    have h1:1≤ a/b:=(one_le_div hb).mpr h'
    have hC:0≤(a/b)^d-1:=sub_nonneg.mpr (one_le_pow₀ h1)
    have hP:(a/b)^d≤(max (b/a) (a/b))^d:=pow_le_pow_left₀ (div_nonneg ha.le hb.le) (le_max_right _ _) _
    calc
      _≤((a/b)^d-1)*maxReal b f x:=by linarith
      _≤((a/b)^d-1)*maxReal A f x:=mul_le_mul_of_nonneg_left hMb hC
      _≤ _:=mul_le_mul_of_nonneg_right (sub_le_sub_right hP _) ENNReal.toReal_nonneg

end
end R17

end

/-! ## R17.JointValueMoment -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def qMoment (p:ℝ) (g:X d→ℝ):ℝ≥0∞:=∫⁻x,ENNReal.ofReal (|g x|^p) ∂volume

lemma posMax_subadd {f h:X d→ℝ≥0∞} (hf:Measurable f) (α:ℝ)(x:X d):
    R136.posMax α (fun y=>f y+h y) x≤ R136.posMax α f x+R136.posMax α h x:=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with ho
  · rw [R136.posBallAvg_add f h hf]
    exact add_le_add (R136.posAvg_le_max ho.1 ho.2) (R136.posAvg_le_max ho.1 ho.2)
  · exact bot_le

lemma posMax_pointwise_mono {f h:X d→ℝ≥0∞} (hh:∀y,f y≤ h y) (α:ℝ)(x:X d):
    R136.posMax α f x≤ R136.posMax α h x:=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with ho
  · exact (R136.posBallAvg_mono y r hh).trans (R136.posAvg_le_max ho.1 ho.2)
  · exact bot_le

lemma maxReal_input_difference {f g:X d→ℝ} (hf:Measurable f)(hg:Measurable g)
    (hfn:∀y,0≤ f y)(hgn:∀y,0≤ g y) {α:ℝ}(x:X d)
    (hF:R136.posMax α (fun y=>ENNReal.ofReal (f y)) x≠⊤)
    (hG:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hD:R136.posMax α (fun y=>ENNReal.ofReal |f y-g y|) x≠⊤):
    |maxReal α f x-maxReal α g x|≤ maxReal α (fun y=>|f y-g y|) x:=by
  let F:=fun y=>ENNReal.ofReal (f y)
  let G:=fun y=>ENNReal.ofReal (g y)
  let D:=fun y=>ENNReal.ofReal |f y-g y|
  have h1:∀y,F y≤ G y+D y:=by
    intro y
    change ENNReal.ofReal (f y)≤ ENNReal.ofReal (g y)+ENNReal.ofReal |f y-g y|
    rw [←ENNReal.ofReal_add (hgn _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f y-g y)])
  have h2:∀y,G y≤ F y+D y:=by
    intro y
    change ENNReal.ofReal (g y)≤ ENNReal.ofReal (f y)+ENNReal.ofReal |f y-g y|
    rw [←ENNReal.ofReal_add (hfn _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (f y-g y)])
  have HF: R136.posMax α F x≤ R136.posMax α G x+R136.posMax α D x:=
    (posMax_pointwise_mono h1 _ _).trans (posMax_subadd hg.ennreal_ofReal α x)
  have HG: R136.posMax α G x≤ R136.posMax α F x+R136.posMax α D x:=
    (posMax_pointwise_mono h2 _ _).trans (posMax_subadd hf.ennreal_ofReal α x)
  have hF':maxReal α f x≤ maxReal α g x+maxReal α (fun y=>|f y-g y|) x:=by
    have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG,hD⟩) HF
    rwa [ENNReal.toReal_add hG hD] at HH
  have hG':maxReal α g x≤ maxReal α f x+maxReal α (fun y=>|f y-g y|) x:=by
    have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF,hD⟩) HG
    rwa [ENNReal.toReal_add hF hD] at HH
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma qMoment_triangle {p:ℝ}(hp:0<p){f g:X d→ℝ}(hf:Measurable f):
    qMoment p (fun x=>f x+g x)≤ ENNReal.ofReal (2:ℝ)^p*(qMoment p f+qMoment p g):=by
  unfold qMoment
  rw [←lintegral_add_left (hf.abs.pow_const _).ennreal_ofReal,←lintegral_const_mul' _ _
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne]
  apply lintegral_mono
  intro x
  have hB:|f x+g x|≤2*max |f x| |g x|:=(abs_add_le _ _).trans (by linarith [le_max_left |f x| |g x|,le_max_right |f x| |g x|])
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hB hp.le)).trans ?_
  rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) (le_trans (abs_nonneg _) (le_max_left _ _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le]
  apply mul_le_mul_right
  rcases le_total |f x| |g x| with h|h
  · rw [max_eq_right h];exact le_add_left (le_refl _)
  · rw [max_eq_left h];exact le_self_add

/-- First conclusion of the original joint theorem: strong q moment
convergence, for arbitrary variable positive apertures, provided the
absolute input data converge in q moment. The actual weak/strong
maximal bounds and aperture comparison supply the entire argument. -/
theorem joint_max_value_qMoment {p:ℝ}(hp:1<p){a A α:ℝ}(ha:0<a)(haα:a≤α)(hαA:α≤ A)
    (αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (g:X d→ℝ)(gs:ℕ→X d→ℝ)
    (hg:Measurable g)(hgi:Integrable g volume)(hgn:∀x,0≤ g x)
    (hgs:∀n,Measurable (gs n))(hgsi:∀n,Integrable (gs n) volume)(hgsn:∀n x,0≤ gs n x)
    (hgQ:qMoment p g<⊤)
    (hQ:Tendsto (fun n=>qMoment p (fun x=>gs n x-g x)) atTop (𝓝 0)):
    Tendsto (fun n=>qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)) atTop (𝓝 0):=by
  have hA0:0≤ A:=ha.le.trans (haα.trans hαA)
  have hα0:0<α:=ha.trans_le haα
  have hαs0(n:ℕ):0<αs n:=ha.trans_le (hαs n).1
  have hM:=fun (u:X d→ℝ) (hu:Integrable u volume) (hN:∀x,0≤ u x)=>
    R136.posMax_nonnegative_ae_finite hA0 hu hN
  let U:=maxReal A g
  let E:=fun n x=>maxReal A (fun y=>|gs n y-g y|) x
  let C:=ENNReal.ofReal ((2*((1+A)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))
  have hU:qMoment p U<⊤:=by
    unfold qMoment U
    simp_rw [abs_of_nonneg (show 0≤ maxReal A g _ from ENNReal.toReal_nonneg)]
    have H:=actual_maximal_strong_rpow hg hgi hgn hA0 hp
    have hh:(∫⁻x,ENNReal.ofReal (g x^p) ∂volume)=qMoment p g:=by unfold qMoment;simp_rw [abs_of_nonneg (hgn _)]
    rw [hh] at H
    exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgQ)
  have hE(n:ℕ):qMoment p (E n)≤ C*qMoment p (fun x=>gs n x-g x):=by
    unfold qMoment E
    simp_rw [abs_of_nonneg (show 0≤ maxReal A (fun y=>|gs n y-g y|) _ from ENNReal.toReal_nonneg)]
    exact actual_maximal_strong_rpow ((hgs n).sub hg).abs ((hgsi n).sub hgi).abs (fun _=>abs_nonneg _) hA0 hp
  let ρ:=fun n=>(max (αs n/α) (α/αs n))^d-1
  have hρ(n:ℕ):0≤ρ n:=by
    apply sub_nonneg.mpr
    apply one_le_pow₀
    rcases le_total α (αs n) with h|h
    · exact ((one_le_div hα0).mpr h).trans (le_max_left _ _)
    · exact ((one_le_div (hαs0 n)).mpr h).trans (le_max_right _ _)
  have hρT:Tendsto ρ atTop (𝓝 0):=by
    have ht: Tendsto (fun n=>max (αs n/α) (α/αs n)) atTop (𝓝 1):=by
      have H:=(hαT.div tendsto_const_nhds hα0.ne').max
        (tendsto_const_nhds.div hαT hα0.ne' : Tendsto (fun n=>α/αs n) atTop (𝓝 (α/α)))
      simpa [hα0.ne'] using H
    simpa using (ht.pow d).sub_const 1
  have hρT':Tendsto (fun n=>ENNReal.ofReal (ρ n)^p) atTop (𝓝 0):=by
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hρT))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)] using H
  have hOut(n:ℕ):qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)≤
      ENNReal.ofReal (2:ℝ)^p*(C*qMoment p (fun x=>gs n x-g x)+ENNReal.ofReal (ρ n)^p*qMoment p U):=by
    have hpt:∀ᵐ x∂volume,|maxReal (αs n) (gs n) x-maxReal α g x|≤ E n x+ρ n*U x:=by
      filter_upwards [hM g hgi hgn,hM (gs n) (hgsi n) (hgsn n),
        hM (fun y=>|gs n y-g y|) ((hgsi n).sub hgi).abs (fun _=>abs_nonneg _)] with x hx1 hx2 hx3
      have hf1:=ne_top_of_le_ne_top hx2 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have hf2:=ne_top_of_le_ne_top hx1 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have hf3:=ne_top_of_le_ne_top hx3 (R136.posMax_mono_alpha (hαs n).2 _ x)
      have H1:=maxReal_input_difference (hgs n) hg (hgsn n) hgn (α:=αs n) x hf1 hf2 hf3
      have H2:=maxReal_aperture_difference hα0 (hαs0 n) hαA (hαs n).2 g x hx1
      have HH:=abs_sub_le (maxReal (αs n) (gs n) x) (maxReal (αs n) g x) (maxReal α g x)
      exact HH.trans (add_le_add (H1.trans (ENNReal.toReal_mono hx3 (R136.posMax_mono_alpha (hαs n).2 _ x))) H2)
    have hE0(x:X d):0≤ E n x:=ENNReal.toReal_nonneg
    have hU0(x:X d):0≤ U x:=ENNReal.toReal_nonneg
    have hQ1:qMoment p (fun x=>maxReal (αs n) (gs n) x-maxReal α g x)≤ qMoment p (fun x=>E n x+ρ n*U x):=by
      apply lintegral_mono_ae
      filter_upwards [hpt] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (add_nonneg (hE0 x) (mul_nonneg (hρ n) (hU0 x)))]
      exact Real.rpow_le_rpow (abs_nonneg _) hx (zero_lt_one.trans hp).le
    have hQ2:qMoment p (fun x=>ρ n*U x)=ENNReal.ofReal (ρ n)^p*qMoment p U:=by
      unfold qMoment
      simp_rw [abs_mul,abs_of_nonneg (hρ n),Real.mul_rpow (hρ n) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hρ n) _),ENNReal.ofReal_rpow_of_nonneg (hρ n) (zero_lt_one.trans hp).le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hmE:Measurable (E n):=(R136.posMax_measurable hA0 _).ennreal_toReal
    refine hQ1.trans ((qMoment_triangle (zero_lt_one.trans hp) hmE).trans ?_)
    rw [hQ2]
    exact mul_le_mul_right (add_le_add_left (hE n) _) _
  have hCT:Tendsto (fun n=>C*qMoment p (fun x=>gs n x-g x)) atTop (𝓝 0):=by
    have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hCtop).continuousAt.tendsto.comp hQ
  have hUT:Tendsto (fun n=>ENNReal.ofReal (ρ n)^p*qMoment p U) atTop (𝓝 0):=by
    simpa only [Function.comp_def,zero_mul] using (ENNReal.continuous_mul_const hU.ne).continuousAt.tendsto.comp hρT'
  have hTot:Tendsto (fun n=>ENNReal.ofReal (2:ℝ)^p*(C*qMoment p (fun x=>gs n x-g x)+
      ENNReal.ofReal (ρ n)^p*qMoment p U)) atTop (𝓝 0):=by
    have hTwo:ENNReal.ofReal (2:ℝ)^p≠⊤:=(ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le ENNReal.ofReal_ne_top).ne
    simpa only [mul_zero,add_zero,Function.comp_def] using (ENNReal.continuous_const_mul hTwo).continuousAt.tendsto.comp (hCT.add hUT)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTot (fun _=>zero_le) hOut

end
end R17

end

/-! ## R17.JointSobolevMoment -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]
theorem actual_BV_sobolev_moment_budget (hd:2≤ d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u) {η:ℝ}(hη:0<η):
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d) ∂volume)≤ R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η))^(R136.bvSobolevExponent d):=by
  let p:=R136.bvSobolevExponent d
  have hp:0<p:=(zero_lt_one.trans (bvSobolevExponent_gt_one hd))
  let ε:=fun j:ℕ=>min η (1/((j:ℝ)+1))
  have hε(j:ℕ):0<ε j:=lt_min hη (by positivity)
  have hε1(j:ℕ):ε j≤η:=min_le_left _ _
  have hεT:Tendsto ε atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun j=>(hε j).le) (fun _=>min_le_right _ _)
  choose f hfs hfK hfN hfE hfD using (fun j=>actual_BV_smooth_compact_approx hu hN G (hε j))
  have hfi(j:ℕ):Integrable (f j) volume:=(hfs j).continuous.integrable_of_hasCompactSupport (hfK j)
  have hSN:Tendsto (fun j=>eLpNorm (f j-u) 1 volume) atTop (𝓝 0):=by
    have HT:Tendsto (fun j=>ENNReal.ofReal (ε j)) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto ε atTop (𝓝 (0:ℝ)) from hεT)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le)
    intro j
    have hI:Integrable (fun x=>|f j x-u x|) volume:=((hfi j).sub hu).abs
    change eLpNorm (f j-u) 1 volume≤ ENNReal.ofReal (ε j)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hfi j).sub hu).aestronglyMeasurable]
    simp_rw [←ofReal_norm,Real.norm_eq_abs,Pi.sub_apply]
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfE j).le
  have hMeasure:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (one_ne_zero: (1:ℝ≥0∞)≠0) hSN
  obtain ⟨ns,hns,hAe⟩:=hMeasure.exists_seq_tendsto_ae
  have hpC:Real.HolderConjugate (Module.finrank ℝ (X d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1<d by omega))
  let F:=fun j x=>ENNReal.ofReal (f (ns j) x)^p
  let K:=R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η))^p
  have hK:K<⊤:=ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hMeas(j:ℕ):Measurable (F j):=(hfs (ns j)).continuous.measurable.ennreal_ofReal.pow_const p
  have hF(j:ℕ):(∫⁻x,F j x ∂volume)≤ K:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (X d)) (hfs (ns j)) (hfK (ns j)) hpC
    simp_rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hfN (ns j) _)] at H
    have hDi:Integrable (fun x=>‖fderiv ℝ (f (ns j)) x‖) volume:=
      lipschitz_compact_derivative_norm_integrable
        (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (hfK (ns j)) (hfs (ns j)) (by norm_num))) (hfK (ns j))
    have hD: (∫⁻x,ENNReal.ofReal ‖fderiv ℝ (f (ns j)) x‖ ∂volume)≤
        ENNReal.ofReal ((G.mass univ).toReal+η):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall fun _=>norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have HH:=hfD (ns j)
      simp_rw [gradient_norm_eq] at HH
      linarith [hε1 (ns j)]
    change (∫⁻x,F j x)≤ K
    refine H.trans ?_
    exact mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow hD hp.le) (zero_le) (zero_le)
  have hLim:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal (u x ^ p):=by
    filter_upwards [hAe] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
    exact H.liminf_eq.trans (ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le)
  calc
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d))=∫⁻x,liminf (fun j=>F j x) atTop:=
      lintegral_congr_ae (hLim.mono fun _ hx=>hx.symm)
    _≤ liminf (fun j=>∫⁻x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤ K:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hF j))
    _=_:=rfl


/-- Exact endpoint Sobolev moment bound, with no additive error. -/
theorem actual_BV_sobolev_moment_exact (hd:2≤ d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u):
    qMoment (R136.bvSobolevExponent d) u≤ R136.bvSobolevConstant d*
      (G.mass univ)^(R136.bvSobolevExponent d):=by
  let p:=R136.bvSobolevExponent d
  have hp:0<p:=zero_lt_one.trans (bvSobolevExponent_gt_one hd)
  let η:=fun n:ℕ=>1/((n:ℝ)+1)
  have hη(n:ℕ):0<η n:=by unfold η;positivity
  have hT:Tendsto (fun n=>R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η n))^p)
      atTop (𝓝 (R136.bvSobolevConstant d*(G.mass univ)^p)):=by
    have h:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add
      (show Tendsto η atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [add_zero,ENNReal.ofReal_toReal G.finite.ne] at h1
    exact (ENNReal.continuous_const_mul (R136.bvSobolevConstant_finite d)).continuousAt.tendsto.comp
      ((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h1)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hT
  intro n
  unfold qMoment
  simp_rw [abs_of_nonneg (hN _)]
  exact actual_BV_sobolev_moment_budget hd hu hN G (hη n)
end
end R17

end

/-! ## R17.JointValueBV -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Strong endpoint values for signed data under actual BV-norm
convergence. This strictly covers W11 data once the true weak-gradient
difference is used as the polar derivative. -/
theorem joint_value_BV (hd:2≤ d) {a A α:ℝ}(ha:0<a)(haα:a≤α)(hαA:α≤ A)
    (αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤ A)(hαT:Tendsto αs atTop (𝓝 α))
    (u:X d→ℝ)(us:ℕ→X d→ℝ)
    (hu:Integrable u volume)(G:R136.PolarGradient univ u)
    (hus:∀n,Integrable (us n) volume)
    (D:∀n,R136.PolarGradient univ (fun x=>us n x-u x))
    (hD:Tendsto (fun n=>(D n).mass univ) atTop (𝓝 0)):
    Tendsto (fun n=>qMoment (R136.bvSobolevExponent d) (fun x=>
      maxReal (αs n) (fun y=>|us n y|) x-maxReal α (fun y=>|u y|) x)) atTop (𝓝 0):=by
  let p:=R136.bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  let u':=hu.1.mk u
  let us':=fun n=>(hus n).1.mk (us n)
  have hm:Measurable u':=hu.1.stronglyMeasurable_mk.measurable
  have hms(n:ℕ):Measurable (us' n):=(hus n).1.stronglyMeasurable_mk.measurable
  have he:u=ᵐ[(volume:Measure (X d))]u':=hu.1.ae_eq_mk
  have hes(n:ℕ):us n=ᵐ[(volume:Measure (X d))]us' n:=(hus n).1.ae_eq_mk
  have hi:Integrable u' volume:=hu.congr he
  have his(n:ℕ):Integrable (us' n) volume:=(hus n).congr (hes n)
  let G':=R136.polarGradient_ae_congr G he
  let D':=fun n=>R136.polarGradient_ae_congr (D n) ((hes n).sub he)
  have hD':Tendsto (fun n=>(D' n).mass univ) atTop (𝓝 0):=hD
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hi.locallyIntegrable G'
  have hgQ:qMoment p (fun x=>|u' x|)<⊤:=
    (actual_BV_sobolev_moment_exact hd hi.abs (fun _=>abs_nonneg _) Gabs).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
        (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le Gabs.finite.ne))
  choose DD hDD using (fun n=>R136.actualBV_absolute_polar_budget ((his n).sub hi).locallyIntegrable (D' n))
  have hQ(n:ℕ):qMoment p (fun x=>|us' n x|-|u' x|)≤
      R136.bvSobolevConstant d*(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p:=by
    have H:qMoment p (fun x=>|us' n x|-|u' x|)≤ qMoment p (fun x=>|us' n x-u' x|):=by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) (zero_lt_one.trans hp).le
    refine H.trans ((actual_BV_sobolev_moment_exact hd ((his n).sub hi).abs (fun _=>abs_nonneg _) (DD n)).trans ?_)
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hDD n) (zero_lt_one.trans hp).le) _
  have hQlim:Tendsto (fun n=>qMoment p (fun x=>|us' n x|-|u' x|)) atTop (𝓝 0):=by
    have h1:Tendsto (fun n=>ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ) atTop (𝓝 0):=by
      have hCtop : ENNReal.ofReal (6*(d:ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
      simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hCtop).continuousAt.tendsto.comp hD'
    have h2:Tendsto (fun n=>(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)] using
        (ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h1
    have h3:Tendsto (fun n=>R136.bvSobolevConstant d*(ENNReal.ofReal (6*(d:ℝ))*(D' n).mass univ)^p)
        atTop (𝓝 0):=by
      simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul (R136.bvSobolevConstant_finite d)).continuousAt.tendsto.comp h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _=>zero_le) hQ
  have H:=joint_max_value_qMoment hp ha haα hαA αs hαs hαT (fun x=>|u' x|) (fun n x=>|us' n x|)
    hm.abs hi.abs (fun _=>abs_nonneg _) (fun n=>(hms n).abs) (fun n=>(his n).abs) (fun _ _=>abs_nonneg _) hgQ hQlim
  have heM:∀n,maxReal (αs n) (fun y=>|us n y|)=maxReal (αs n) (fun y=>|us' n y|):=by
    intro n
    unfold maxReal
    funext x
    have H:=R136.posMax_ae_congr_all ((hes n).fun_comp (fun z=>ENNReal.ofReal |z|)) (αs n)
    exact congrArg ENNReal.toReal (congrFun H x)
  have heM':maxReal α (fun y=>|u y|)=maxReal α (fun y=>|u' y|):=by
    unfold maxReal
    funext x
    have H:=R136.posMax_ae_congr_all (he.fun_comp (fun z=>ENNReal.ofReal |z|)) α
    exact congrArg ENNReal.toReal (congrFun H x)
  simpa only [heM,heM'] using H
end
end R17

end

/-! ## R17.L1TranslationContinuity -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- L1 continuity of genuine translations for compact continuous
vector-valued inputs. A fixed compact majorant controls the whole
neighborhood of zero, independent of the translation parameter. -/
lemma compact_translation_L1_tends {f:X d→E} (hf:Continuous f)(hS:HasCompactSupport f):
    Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0) (𝓝 0):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hf
  have hB0:0≤ B:=(norm_nonneg _).trans (hB 0)
  let T:=closedBall (0:X d) (R+1)
  have hDom:Integrable (T.indicator (fun _=>(2*B:ℝ))) volume:=integrable_indicator_iff measurableSet_closedBall |>.mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hI:∀v:X d,Integrable (fun x=>‖f (x-v)-f x‖) volume:=fun v=>
    (((hf.integrable_of_hasCompactSupport hS).comp_sub_right v).sub
      (hf.integrable_of_hasCompactSupport hS)).norm
  have H:Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0)
      (𝓝 (∫x:X d,(0:ℝ) ∂volume)):=by
    apply tendsto_integral_filter_of_dominated_convergence (T.indicator (fun _=>2*B))
    · exact Eventually.of_forall fun v=>(hI v).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0:X d) one_pos] with v hv
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx:x∈T
      · rw [indicator_of_mem hx]
        exact (norm_sub_le _ _).trans (by linarith [hB (x-v),hB x])
      · rw [indicator_of_notMem hx]
        have hx':R+1<‖x‖:=by simpa [T] using hx
        have hv':‖v‖<1:=by simpa using hv
        have hzero:f x=0:=by
          by_contra hn
          have hh:‖x‖≤ R:=by simpa using hR (subset_tsupport _ hn)
          linarith
        have hzero':f (x-v)=0:=by
          by_contra hn
          have hh:‖x-v‖≤ R:=by simpa using hR (subset_tsupport _ hn)
          have H:=norm_sub_le x v
          have H':‖x‖≤‖x-v‖+‖v‖:=by simpa using norm_add_le (x-v) v
          linarith
        simp [hzero,hzero']
    · exact hDom
    · exact Eventually.of_forall fun x=>by
        have hC:Continuous (fun v:X d=>‖f (x-v)-f x‖):=((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
        simpa using (hC.continuousAt (x:=(0:X d))).tendsto
  simpa using H

/-- Arbitrary actual integrable vector field: translations tend to the
identity in L1. The proof uses Mathlib's true compact-continuous density
theorem, not a smoothness or BV assumption on the vector field. -/
theorem translation_L1_tends {f:X d→E} (hf:Integrable f volume):
    Tendsto (fun v:X d=>∫x,‖f (x-v)-f x‖ ∂volume) (𝓝 0) (𝓝 0):=by
  rw [tendsto_order]
  refine ⟨fun b hb=>Eventually.of_forall fun _=>hb.trans_le (integral_nonneg fun _=>norm_nonneg _),?_⟩
  intro ε hε
  obtain ⟨g,hgS,herr,hgc,hgi⟩:=hf.exists_hasCompactSupport_integral_sub_le (show 0<ε/4 by positivity)
  filter_upwards [(compact_translation_L1_tends hgc hgS).eventually (Iio_mem_nhds (show 0<ε/4 by positivity))] with v hv
  have hft:Integrable (fun x=>f (x-v)) volume:=hf.comp_sub_right v
  have hgt:Integrable (fun x=>g (x-v)) volume:=hgi.comp_sub_right v
  have hA:Integrable (fun x=>‖f (x-v)-g (x-v)‖) volume:=(hft.sub hgt).norm
  have hM:Integrable (fun x=>‖g (x-v)-g x‖) volume:=(hgt.sub hgi).norm
  have hB:Integrable (fun x=>‖g x-f x‖) volume:=(hgi.sub hf).norm
  have hErr: (∫x,‖f (x-v)-g (x-v)‖ ∂volume)=∫x,‖f x-g x‖ ∂volume:=by
    exact integral_sub_right_eq_self (fun x=>‖f x-g x‖) v
  have hErr':(∫x,‖g x-f x‖ ∂volume)=∫x,‖f x-g x‖ ∂volume:=by simp_rw [norm_sub_rev (g _)]
  have H:(∫x,‖f (x-v)-f x‖ ∂volume)≤
      (∫x,‖f (x-v)-g (x-v)‖ ∂volume)+(∫x,‖g (x-v)-g x‖ ∂volume)+(∫x,‖g x-f x‖ ∂volume):=by
    have hI:Integrable (fun x=>‖f (x-v)-g (x-v)‖+‖g (x-v)-g x‖) volume:=hA.add hM
    rw [←integral_add hA hM,←integral_add hI hB]
    apply integral_mono (hft.sub hf).norm ((hA.add hM).add hB)
    intro x
    change ‖f (x-v)-f x‖≤‖f (x-v)-g (x-v)‖+‖g (x-v)-g x‖+‖g x-f x‖
    have H1:=norm_add_le (f (x-v)-g (x-v)) (g (x-v)-f x)
    rw [sub_add_sub_cancel] at H1
    have H2:=norm_add_le (g (x-v)-g x) (g x-f x)
    rw [sub_add_sub_cancel] at H2
    linarith
  rw [hErr,hErr'] at H
  linarith

end
end R17

end

/-! ## R17.VectorMollification -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Real probability mollifier acting on an arbitrary vector field. -/
def vectorMollification (F:X d→E) (n:ℕ) (x:X d):E:=
  ∫y,(shrinkingBump d n).normed volume y • F (x-y) ∂volume

lemma vectorMollification_integrable {F:X d→E} (hF:Integrable F volume) (n:ℕ):
    Integrable (vectorMollification F n) volume:=by
  let k:=(shrinkingBump d n).normed (volume:Measure (X d))
  have hkI:Integrable k volume:=(shrinkingBump d n).continuous_normed.integrable_of_hasCompactSupport
    (shrinkingBump d n).hasCompactSupport_normed
  exact hkI.integrable_convolution (lsmul ℝ ℝ (E:=E)) hF

lemma vector_mollification_error {F:X d→E} (hF:Integrable F volume)
    (n:ℕ) (x:X d):
    ENNReal.ofReal ‖vectorMollification F n x-F x‖≤
      ∫⁻y,ENNReal.ofReal ((shrinkingBump d n).normed volume y)*ENNReal.ofReal ‖F (x-y)-F x‖ ∂volume:=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>k y • F (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ (E:=E)) hkC hF.locallyIntegrable x
  have hI':Integrable (fun y=>k y • F x) volume:=hkI.smul_const _
  have hE:Integrable (fun y=>k y • (F (x-y)-F x)) volume:=by
    have H := hI.sub hI'
    change Integrable (fun y => k y • F (x-y) - k y • F x) volume at H
    simpa only [smul_sub] using H
  have heq:vectorMollification F n x-F x=∫y,k y • (F (x-y)-F x) ∂volume:=by
    simp_rw [smul_sub]
    rw [integral_sub hI hI',integral_smul_const,φ.integral_normed,one_smul]
    rfl
  rw [heq]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) y),
    ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) y)]

/-- L1 convergence of the true vector mollification, for every
integrable vector field (no BV assumption on F). -/
theorem vectorMollification_L1_tends {F:X d→E} (hF:Integrable F volume):
    Tendsto (fun n=>∫x,‖vectorMollification F n x-F x‖ ∂volume) atTop (𝓝 0):=by
  rw [tendsto_order]
  refine ⟨fun b hb=>Eventually.of_forall fun _=>hb.trans_le (integral_nonneg fun _=>norm_nonneg _),?_⟩
  intro ε hε
  have hT:=translation_L1_tends hF
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (hT.eventually (Iio_mem_nhds (show 0<ε/2 by positivity)))
  filter_upwards [((shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hr))] with n hn
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:X d×X d=>z.1-z.2)
      ((volume:Measure (X d)).prod volume) (volume:Measure (X d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:X d×X d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal ‖F (z.1-z.2)-F z.1‖) (volume.prod volume):=
    (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hF.aestronglyMeasurable.comp_quasiMeasurePreserving hsub).sub
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).norm.aemeasurable.ennreal_ofReal
  have H:(∫⁻x,ENNReal.ofReal ‖vectorMollification F n x-F x‖ ∂volume)≤ ENNReal.ofReal (ε/2):=by
    calc
      _≤∫⁻x,∫⁻y,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖ :=
        lintegral_mono fun x=>vector_mollification_error hF n x
      _=∫⁻y,∫⁻x,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖ :=lintegral_lintegral_swap hprod
      _≤∫⁻y,ENNReal.ofReal (k y)*ENNReal.ofReal (ε/2):=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈Function.support k
        · have hny:‖y‖<φ.rOut:=by
            change y∈Function.support (φ.normed volume) at hy
            rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
            exact hy
          have hy':y∈ball (0:X d) r:=by simpa using hny.trans hn
          have hI:Integrable (fun x=>‖F (x-y)-F x‖) volume:=((hF.comp_sub_right y).sub hF).norm
          have H:(∫x,‖F (x-y)-F x‖ ∂volume)<ε/2:=hR hy'
          change (∫⁻x,ENNReal.ofReal (k y)*ENNReal.ofReal ‖F (x-y)-F x‖)≤ ENNReal.ofReal (k y)*ENNReal.ofReal (ε/2)
          rw [lintegral_const_mul'' _ hI.aemeasurable.ennreal_ofReal,
            ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal H.le) _
        · have hz:k y=0:=not_not.mp hy
          simp [hz]
      _=_:=by
        rw [lintegral_mul_const _ hm.ennreal_ofReal,
          ←ofReal_integral_eq_lintegral_ofReal hkI (Eventually.of_forall (φ.nonneg_normed (μ:=volume)))]
        change ENNReal.ofReal (∫y,φ.normed volume y)*ENNReal.ofReal (ε/2)=_
        rw [φ.integral_normed,ENNReal.ofReal_one,one_mul]
  have hi:Integrable (fun x=>‖vectorMollification F n x-F x‖) volume:=
    ((vectorMollification_integrable hF n).sub hF).norm
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _)] at H
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity:0≤ε/2)).mp H).trans_lt (by linarith)
end
end R17

end

/-! ## R17.ActualWeakGradient -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual distributional W11 gradient on locally integrable functions;
global integrability of the datum is always stated separately where
used. No pointwise differentiability field is assumed. -/
def WeakGradient (u:X d→ℝ) (F:X d→X d):Prop:=
  Integrable F volume ∧ ∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
    ∀v:X d,-(∫x,u x*fderiv ℝ φ x v ∂volume)=∫x,φ x*@inner ℝ _ _ (F x) v ∂volume

lemma weakGradient_densityPolar {u:X d→ℝ} {F:X d→X d} (hW:WeakGradient u F)
    (hm:Measurable F):
    ∃ G:PolarGradient univ u,G.mass=vectorDensity volume F:=by
  exact ⟨densityPolar volume F hm hW.1 hW.2,rfl⟩

/-- The exact vector gradient of the smooth scalar mollification is
the actual mollified weak gradient. The smooth test in the defining
IBP identity is the literal shifted normalized bump. -/
theorem weakGradient_mollification {u:X d→ℝ} {F:X d→X d}
    (hu:LocallyIntegrable u volume) (hW:WeakGradient u F) (n:ℕ) (x:X d):
    gradient (mollification u n) x=vectorMollification F n x:=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hk:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) k:=φ.contDiff_normed
  have hk1:ContDiff ℝ 1 k:=hk.of_le (by norm_num)
  have hD:=hkS.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hk1 x
  have H(v:X d):fderiv ℝ (mollification u n) x v=∫y,k (x-y)*@inner ℝ _ _ (F y) v ∂volume:=by
    change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] k) x v=_
    rw [hD.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hkS.fderiv ℝ) (hk1.continuous_fderiv (by norm_num)) x v]
    let ψ:X d→ℝ:=fun y=>k (x-y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hk.comp (by fun_prop)
    have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
      isClosed_closure (shifted_bump_support φ x)
    have hd(y:X d):fderiv ℝ ψ y v= -(fderiv ℝ k (x-y) v):=by
      have H:=((hk1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
      change fderiv ℝ (k ∘ fun z=>x-z) y v=-(fderiv ℝ k (x-y) v)
      rw [H.fderiv]
      simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.zero_apply,
        ContinuousLinearMap.id_apply, _root_.neg_apply,zero_sub,map_neg]
    have HI:=hW.2 ψ hψ hψs v
    simp_rw [hd,mul_neg,integral_neg,neg_neg] at HI
    exact HI
  have hJ:Integrable (fun y=>k y • F (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ (E:=X d)) hkC hW.1.locallyIntegrable x
  have hV(v:X d):@inner ℝ _ _ (vectorMollification F n x) v=
      ∫y,k (x-y)*@inner ℝ _ _ (F y) v ∂volume:=by
    let L: X d→L[ℝ]ℝ:=innerSL ℝ v
    have HI:=L.integral_comp_comm hJ
    unfold vectorMollification
    rw [real_inner_comm]
    change L (∫y,k y • F (x-y) ∂volume)=_
    rw [←HI]
    have he:(fun y:X d=>L (k y • F (x-y)))=fun y=>k y*@inner ℝ _ _ (F (x-y)) v:=by
      funext y
      rw [map_smul,smul_eq_mul]
      change k y*@inner ℝ _ _ v (F (x-y))=_
      rw [real_inner_comm v]
    rw [he]
    have H:=integral_sub_left_eq_self (fun y:X d=>k (x-y)*@inner ℝ _ _ (F y) v) volume x
    simpa [sub_sub_cancel] using H
  have hGrad:∀v:X d,@inner ℝ _ _ (gradient (mollification u n) x-vectorMollification F n x) v=0:=by
    intro v
    rw [inner_sub_left]
    have hh:@inner ℝ _ _ (gradient (mollification u n) x) v=fderiv ℝ (mollification u n) x v:=by
      rw [←InnerProductSpace.toDual_apply_apply,gradient,LinearIsometryEquiv.apply_symm_apply]
    rw [hh,H v,hV v,sub_self]
  have hn:=hGrad (gradient (mollification u n) x-vectorMollification F n x)
  rw [real_inner_self_eq_norm_sq] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (gradient (mollification u n) x-vectorMollification F n x)]))

lemma scalar_mollification_eq (u:X d→ℝ)(n:ℕ):mollification u n=vectorMollification u n:=by
  unfold mollification
  have hL:(lsmul ℝ ℝ (E:=ℝ)).flip=lsmul ℝ ℝ:=by ext a b;simp [lsmul_apply,mul_comm]
  rw [←convolution_flip,hL]
  rfl

theorem actual_W11_smooth_L1_approx {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hW:WeakGradient u F):
    (∀n,ContDiff ℝ 1 (mollification u n)) ∧
    (∀n,Integrable (mollification u n) volume) ∧
    (∀n,Integrable (gradient (mollification u n)) volume) ∧
    Tendsto (fun n=>∫x,|mollification u n x-u x| ∂volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫x,‖gradient (mollification u n) x-F x‖ ∂volume) atTop (𝓝 0):=by
  have hGrad(n:ℕ):gradient (mollification u n)=vectorMollification F n:=funext
    (weakGradient_mollification hu.locallyIntegrable hW n)
  refine ⟨fun n=>(mollification_contDiff hu.locallyIntegrable n).of_le (by norm_num),
    fun n=>(scalar_mollification_eq u n) ▸ vectorMollification_integrable hu n,
    fun n=>(hGrad n) ▸ vectorMollification_integrable hW.1 n,?_,?_⟩
  · simpa only [scalar_mollification_eq,Real.norm_eq_abs] using vectorMollification_L1_tends hu
  · simpa only [hGrad] using vectorMollification_L1_tends hW.1

end
end R17

end
