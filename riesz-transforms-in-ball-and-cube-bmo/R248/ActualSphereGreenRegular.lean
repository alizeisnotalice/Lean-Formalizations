module

public import R248.Lacunary
public import R248.ActualCubeFiber
public import R248.ActualCubeLowerLaw
public import R248.ActualFullNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic
public import R248.ActualShellInput
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! ## R248.ActualLacunaryReceiver -/

@[expose] public section

/-! Exact one-dimensional averaging receiver for the source's frozen
lacunary coefficients, with an arbitrary complex BMO centering constant.
This avoids assuming global oddness of the Riesz output. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset intervalIntegral
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def frozenLacunary (K:ℕ) (c:ℕ→ℝ) (z:ℝ):ℝ:=R248.Lacunary.lacunarySinSum K c z

theorem frozenLacunary_continuous (K:ℕ) (c:ℕ→ℝ):Continuous (frozenLacunary K c):=by
  unfold frozenLacunary R248.Lacunary.lacunarySinSum
  fun_prop

theorem frozenLacunary_odd (K:ℕ) (c:ℕ→ℝ) (z:ℝ):frozenLacunary K c (-z)= -frozenLacunary K c z:=by
  unfold frozenLacunary R248.Lacunary.lacunarySinSum
  simp only [mul_neg,Real.sin_neg,←Finset.sum_neg_distrib]

theorem paired_odd_integral {a:ℝ} (ha:0< a) {F:ℝ→ℝ} (hF:Continuous F)
    (hOdd:∀ t,F (-t)= -F t) (m:ℂ):
    ∫ t in Icc (-a) a,|F t|≤∫ t in Icc (-a) a,‖(F t:ℂ)-m‖:=by
  let J:=fun t:ℝ=>‖(F t:ℂ)-m‖
  let H:=fun t:ℝ=>|F t|
  have hJ:Continuous J:=((Complex.continuous_ofReal.comp hF).sub continuous_const).norm
  have hH:Continuous H:=hF.abs
  have hA:(-a:ℝ)≤ a:=by linarith
  have hE:(∫ t in Icc (-a) a,J (-t))=(∫ t in Icc (-a) a,J t):=by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hA,←intervalIntegral.integral_of_le hA]
    have he:=intervalIntegral.integral_comp_mul_left (a:=-a) (b:=a) (c:=-1) J (by norm_num)
    simp only [neg_one_mul,inv_neg,inv_one,neg_neg,one_smul,neg_smul] at he
    have hSym:(∫ t in a..(-a),J t)= -(∫ t in (-a)..a,J t):=intervalIntegral.integral_symm (-a) a
    rw [hSym,neg_neg] at he
    exact he
  have hPair:∀ t,2*H t≤ J t+J (-t):=by
    intro t
    unfold H J
    rw [hOdd]
    have Heq:((F t:ℂ)-m)-(((-F t:ℝ):ℂ)-m)=(2:ℝ) • (F t:ℂ):=by
      push_cast
      simp [Complex.real_smul]
      ring
    have H:=norm_sub_le ((F t:ℂ)-m) (((-F t:ℝ):ℂ)-m)
    rw [Heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  have hS:IsCompact (Icc (-a) a):=isCompact_Icc
  have hI:IntegrableOn J (Icc (-a) a):=hJ.continuousOn.integrableOn_compact hS
  have hI':IntegrableOn (fun t=>J (-t)) (Icc (-a) a):=(hJ.comp continuous_neg).continuousOn.integrableOn_compact hS
  have hIH:IntegrableOn H (Icc (-a) a):=hH.continuousOn.integrableOn_compact hS
  have hIntCmp:=integral_mono (hIH.const_mul 2) (hI.add hI') hPair
  rw [MeasureTheory.integral_const_mul] at hIntCmp
  have hAdd:=MeasureTheory.integral_add hI hI'
  change (∫ t in Icc (-a) a,(J+fun t=>J (-t)) t)=(∫ t in Icc (-a) a,J t)+(∫ t in Icc (-a) a,J (-t)) at hAdd
  rw [hAdd,hE] at hIntCmp
  change (∫ t in Icc (-a) a,H t)≤∫ t in Icc (-a) a,J t
  linarith

theorem lacunary_interval_scale {a:ℝ} (ha:0< a) (K:ℕ) (c:ℕ→ℝ):
    ∫ t in Icc (-a) a,|frozenLacunary K c (Real.pi/a*t)|=
      (2*a)*R248.Lacunary.normAvg (fun z=>|frozenLacunary K c z|):=by
  have hR:0< Real.pi/a:=div_pos Real.pi_pos ha
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -a≤ a)]
  have H:=intervalIntegral.integral_comp_mul_left (a:=-a) (b:=a) (c:=Real.pi/a)
    (fun z=>|frozenLacunary K c z|) hR.ne'
  rw [H,smul_eq_mul,show (Real.pi/a)*(-a)= -Real.pi by field_simp [ha.ne'] <;> ring,
    show (Real.pi/a)*a=Real.pi by field_simp [ha.ne']]
  unfold R248.Lacunary.normAvg
  field_simp [ha.ne',Real.pi_pos.ne'] <;> ring

theorem intervalProb_lacunary_lower {a:ℝ} (ha:0< a) (ha1:a≤1)
    (K:ℕ) (c:ℕ→ℝ) {c₀ C₀ E:ℝ} (hc₀:0< c₀) (hC₀:0< C₀) (hE:0≤ E)
    (hlo:∀ k∈range K,c₀≤ c k) (hhi:∀ k∈range K,c k≤ C₀)
    (G:ℝ→ℂ) (m:ℂ) (hI:Integrable G intervalProb)
    (hApprox:∀ᵐ t ∂intervalProb,|t|≤ a→‖G t-(frozenLacunary K c (Real.pi/a*t):ℂ)‖≤ E):
    a*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E)≤∫ t,‖G t-m‖ ∂intervalProb:=by
  let S:=Icc (-a) a
  let H:=fun t:ℝ=>frozenLacunary K c (Real.pi/a*t)
  let J:=fun t:ℝ=>‖G t-m‖
  have hJ:Integrable J intervalProb:=(hI.sub (integrable_const _)).norm
  have hS:MeasurableSet S:=measurableSet_Icc
  have hSub:S⊆intervalI:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hH:Continuous H:=(frozenLacunary_continuous K c).comp (continuous_const.mul continuous_id)
  have hOdd:∀ t,H (-t)= -H t:=by intro t;unfold H;rw [mul_neg,frozenLacunary_odd]
  have hH1:IntegrableOn (fun t=>‖(H t:ℂ)-m‖) S:=((Complex.continuous_ofReal.comp hH).sub continuous_const).norm.continuousOn.integrableOn_compact isCompact_Icc
  have hJR:IntegrableOn J intervalI:=by
    rw [intervalProb_eq] at hJ
    exact (integrable_smul_measure (by norm_num : (1/2:ℝ≥0∞)≠0) (by norm_num)).mp hJ
  have hAE:∀ᵐ t ∂volume.restrict S,‖(H t:ℂ)-m‖≤ J t+E:=by
    have Hmeas:volume.restrict S≤ volume.restrict intervalI:=Measure.restrict_mono hSub le_rfl
    have hAr:∀ᵐ t ∂volume.restrict intervalI,|t|≤ a→‖G t-(H t:ℂ)‖≤ E:=by
      rw [intervalProb_eq] at hApprox
      exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2:ℝ≥0∞)≠0)).mp hApprox
    filter_upwards [ae_mono Hmeas hAr,ae_restrict_mem hS] with t ht hts
    have hT:=ht (abs_le.mpr hts)
    have Heq:(H t:ℂ)-m=(G t-m)- (G t-(H t:ℂ)):=by ring
    rw [Heq]
    exact (norm_sub_le _ _).trans (add_le_add_right hT _)
  have Hcmp:∫ t in S,‖(H t:ℂ)-m‖≤∫ t in S,J t+E:=
    integral_mono_ae hH1 ((hJR.mono_set hSub).add (integrable_const E)) hAE
  have Hbase:=paired_odd_integral ha hH hOdd m
  have Hscale:=lacunary_interval_scale ha K c
  have Hlac:=R248.Lacunary.lacunary_L1_lower hc₀ hC₀ hlo hhi
  have Hlow: (2*a)*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K)≤∫ t in S,|H t|:=by
    have HH:=mul_le_mul_of_nonneg_left Hlac (by positivity : 0≤2*a)
    change _≤(2*a)*R248.Lacunary.normAvg (fun z=>|frozenLacunary K c z|) at HH
    simpa only [←Hscale] using HH
  have Hv:∫ t in S,J t+E=(∫ t in S,J t)+(2*a)*E:=by
    rw [MeasureTheory.integral_add (hJR.mono_set hSub) (integrable_const _),MeasureTheory.integral_const,Measure.real,Measure.restrict_apply_univ]
    unfold S
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    ring
  rw [Hv] at Hcmp
  have HB:∫ t in S,J t≤∫ t in intervalI,J t:=
    integral_mono_measure (Measure.restrict_mono hSub le_rfl) (Eventually.of_forall fun _=>norm_nonneg _) hJR
  rw [intervalProb_integral_eq]
  change _≤(1/2:ℝ)*∫ t in intervalI,J t
  linarith [(Hlow.trans Hbase).trans Hcmp,HB]

end
end R248.Actual

end

/-! ## R248.ActualCubeLowerReceiver -/

@[expose] public section

/-! True cube averaging, with the angular response supplied as a proved
pointwise receiver. All geometric measures, sections and local centers
are actual. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def transverseHalfWidth {n:ℕ} (v:R245.HeatSpace n):ℝ:=Real.sqrt (transverseSquare v)/Real.sqrt 3

theorem transverseHalfWidth_bounds {n:ℕ} (hd:256≤ n+1) {v:R245.HeatSpace n} (hv:v∈transverseGood n):
    1/3≤ transverseHalfWidth v ∧ transverseHalfWidth v≤1:=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  let s₀:=Real.sqrt (transverseSquare v)
  have hD:256≤ d:=by unfold d;exact_mod_cast hd
  have hS:16≤ Real.sqrt d:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hI:4/Real.sqrt d≤1/4:=by apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).mpr;linarith
  have H:=transverseGood_sqrt_deviation hv
  change |s₀-1|<4/Real.sqrt d at H
  have hI':|s₀-1|≤1/4:=H.le.trans hI
  have hL:3/4≤ s₀:=by linarith [(abs_le.mp hI').1]
  have hU:s₀≤5/4:=by linarith [(abs_le.mp hI').2]
  have h3:0< Real.sqrt 3:=by positivity
  have h3L:(5/4:ℝ)≤ Real.sqrt 3:=(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h3U:Real.sqrt 3≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold transverseHalfWidth
  change 1/3≤ s₀/Real.sqrt 3 ∧ s₀/Real.sqrt 3≤1
  exact ⟨(le_div_iff₀ h3).mpr (by linarith),(div_le_iff₀ h3).mpr (by linarith)⟩

theorem cube_actual_lacunary_receiver {n:ℕ} (hD:256≤ n+1)
    (f:L2Space (n+1)) (hf:f∈boundedL2Inputs (n+1))
    {B:ℝ} (hfSupp:∀ᵐ x∂volume,B<‖x‖→f x=0)
    (K:ℕ) (a:R245.HeatSpace n→ℕ→ℝ) {c₀ C₀ E:ℝ}
    (hc₀:0< c₀) (hC₀:0< C₀) (hE:0≤ E)
    (hCoeff:∀ v∈transverseGood n,∀ k∈range K,c₀≤ a v k ∧ a v k≤ C₀)
    (hroom:0≤(c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E)
    (hApprox:∀ᵐ v∂cubeProb n,v∈transverseGood n→∀ᵐ t∂intervalProb,
      |t|≤ transverseHalfWidth v→
      ‖riesz (0:Fin (n+1)) f (cubePoint n (t,v))-
          (frozenLacunary K (a v) (Real.pi/transverseHalfWidth v*t):ℂ)‖≤ E)
    (p:OscExponent):
    ENNReal.ofReal ((5/16:ℝ)*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E))≤
       fullRieszNorm (d:=n+1) (by omega) .cube p 0:=by
  let d:=n+1
  let S:=geometricRegion .cube (0:Space d) 1
  let g:=riesz (0:Fin d) f
  let m:=localMean S g
  let F:=fun q:ℝ×R245.HeatSpace n=>g (cubePoint n q)
  let J:=fun q:ℝ×R245.HeatSpace n=>‖F q-m‖
  let D:ℝ:=(c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E
  have hI:Integrable F (intervalProb.prod (cubeProb n)):=
    ((cubePoint_preserving n).integrable_comp_emb (cubePoint n).measurableEmbedding).mpr (euclideanCubeProb_integrable g)
  have hJ:Integrable J (intervalProb.prod (cubeProb n)):=(hI.sub (integrable_const _)).norm
  let H:=fun v:R245.HeatSpace n=>∫ t,J (t,v) ∂intervalProb
  have hHI:Integrable H (cubeProb n):=hJ.integral_prod_right
  have hSec:∀ᵐ v∂cubeProb n,Integrable (fun t:ℝ=>F (t,v)) intervalProb:=hI.prod_left_ae
  have hLower:∀ᵐ v∂cubeProb n,(transverseGood n).indicator (fun _=>D/3) v≤ H v:=by
    filter_upwards [hSec,hApprox] with v hvI hvA
    by_cases hv:v∈transverseGood n
    · rw [indicator_of_mem hv]
      have hBounds:=transverseHalfWidth_bounds hD hv
      have H' := intervalProb_lacunary_lower (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/3) hBounds.1)
        hBounds.2 K (a v) hc₀ hC₀ hE (fun k hk=>(hCoeff v hv k hk).1) (fun k hk=>(hCoeff v hv k hk).2)
        (fun t=>F (t,v)) m hvI (hvA hv)
      have HH:=mul_le_mul_of_nonneg_right hBounds.1 hroom
      change (1/3:ℝ)*D≤ transverseHalfWidth v*D at HH
      have Hdiv:D/3≤ transverseHalfWidth v*D:=(show D/3=(1/3:ℝ)*D by ring).trans_le HH
      exact Hdiv.trans H'
    · rw [indicator_of_notMem hv]
      exact integral_nonneg fun t=>norm_nonneg _
  have HInt:Integrable ((transverseGood n).indicator (fun _=>D/3)) (cubeProb n):=
    (integrable_const _).indicator (transverseGood_measurable n)
  have hAvg:=integral_mono_ae HInt hHI hLower
  rw [integral_indicator (transverseGood_measurable n),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul] at hAvg
  have hM:15/16≤(cubeProb n).real (transverseGood n):=transverseGood_probability n
  have Hlow:(5/16:ℝ)*D≤∫ v,H v ∂cubeProb n:=by
    have hh:=mul_le_mul_of_nonneg_right hM (show 0≤ D/3 from div_nonneg hroom (by norm_num))
    change (cubeProb n).real (transverseGood n)*(D/3)≤_ at hAvg
    exact (show (5/16:ℝ)*D=(15/16:ℝ)*(D/3) by ring).trans_le (hh.trans hAvg)
  have Hglobal:localOscillation .one S (fun _:Fin 1=>g)=∫ v,H v ∂cubeProb n:=by
    rw [cube_scalar_osc_expectation]
    have hh:∫ x,‖g x-m‖ ∂euclideanCubeProb d=∫ q,J q ∂(intervalProb.prod (cubeProb n)):=
      ((cubePoint_preserving n).integral_comp (cubePoint n).measurableEmbedding _).symm
    rw [hh,integral_prod_symm _ hJ]
  rw [←Hglobal] at Hlow
  let r:{r:ℝ // 0< r}:=⟨1,zero_lt_one⟩
  have hOsc:localOscillation .one S (fun _:Fin 1=>g)≤ localOscillation p S (fun _:Fin 1=>g):=by
    cases p
    · exact le_rfl
    · exact finite_local_osc_one_le_two S (region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one).1
        (region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one).2 _
  exact (ENNReal.ofReal_le_ofReal (Hlow.trans hOsc)).trans
    (supported_L2_actual_extension (d:=d) (by omega) .cube p (0:Fin d) 0 r f hf hfSupp)

end
end R248.Actual

end

/-! ## R248.ActualSphereMeasure -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
noncomputable section

abbrev UnitSphere (d:ℕ) := sphere (0:Space d) 1
def sphereSurface (d:ℕ) : Measure (UnitSphere d) := (volume : Measure (Space d)).toSphere
def sphereArea (d:ℕ) : ℝ := (sphereSurface d).real univ
def sphereProb (d:ℕ) : Measure (UnitSphere d) :=
  ((sphereSurface d) univ)⁻¹ • sphereSurface d

instance (d:ℕ) : IsFiniteMeasure (sphereSurface d) := by unfold sphereSurface; infer_instance
lemma sphereArea_eq (d:ℕ) :
    sphereArea d = (d:ℝ)*volume.real (ball (0:Space d) 1) := by
  unfold sphereArea sphereSurface
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_eq (d:ℕ) :
    sphereSurface d univ = (d:ℝ≥0∞)*volume (ball (0:Space d) 1) := by
  unfold sphereSurface
  rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_pos {d:ℕ} (hd:0< d) : 0< sphereSurface d univ := by
  rw [sphereMass_eq]
  exact ENNReal.mul_pos (by exact_mod_cast hd.ne') (measure_ball_pos volume (0:Space d) one_pos).ne'
lemma sphereMass_ne_top (d:ℕ) : sphereSurface d univ ≠ ∞ := (measure_lt_top _ _).ne
lemma sphereArea_pos {d:ℕ} (hd:0< d) : 0< sphereArea d := by
  unfold sphereArea Measure.real
  exact ENNReal.toReal_pos (sphereMass_pos hd).ne' (sphereMass_ne_top d)

lemma sphereProb_univ {d:ℕ} (hd:0< d) : sphereProb d univ = 1 := by
  unfold sphereProb
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (sphereMass_pos hd).ne' (sphereMass_ne_top d)]
lemma sphereProb_probability {d:ℕ} (hd:0< d) : IsProbabilityMeasure (sphereProb d) :=
  ⟨sphereProb_univ hd⟩

lemma sphereSurface_integral_eq {d:ℕ} (hd:0< d) (f:UnitSphere d→ℝ) :
    (∫ u,f u ∂sphereSurface d) = sphereArea d * ∫ u,f u ∂sphereProb d := by
  unfold sphereProb
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (∫ u,f u ∂sphereSurface d) = sphereArea d * ((sphereArea d)⁻¹ * ∫ u,f u ∂sphereSurface d)
  rw [←mul_assoc,mul_inv_cancel₀ (sphereArea_pos hd).ne',one_mul]

lemma sphere_unit_norm {d:ℕ} (u:UnitSphere d) : ‖(u:Space d)‖=1 :=
  mem_sphere_zero_iff_norm.mp u.property

lemma sphere_polar_integral {d:ℕ} (hd:0< d) {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f:Space d→F} (hf:Integrable f volume) :
    (∫ x,f x) =
      ∫ u,∫ r:Ioi (0:ℝ),f (r.1 • (u:Space d)) ∂Measure.volumeIoiPow (d-1) ∂sphereSurface d := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→F := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = _ := integral_prod _ hG

lemma sphere_volume_gamma {d:ℕ} (hd:0< d) :
    volume.real (ball (0:Space d) 1) =
      (Real.sqrt Real.pi)^d / Real.Gamma ((d:ℝ)/2+1) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.real,EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le

lemma sphereArea_gamma {d:ℕ} (hd:0< d):
    sphereArea d=2*(Real.sqrt Real.pi)^d/Real.Gamma ((d:ℝ)/2) := by
  rw [sphereArea_eq,sphere_volume_gamma hd,Real.Gamma_add_one (by positivity)]
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hG := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  field_simp [hdR.ne',hG.ne']
  try ring

def sphereRieszConstant (d:ℕ) : ℝ := sphereArea d*rieszConstant d/((d:ℝ)-1)
lemma sphereRieszConstant_gamma {d:ℕ} (hd:2≤ d):
    sphereRieszConstant d =
      Real.Gamma (((d:ℝ)-1)/2)/(Real.sqrt Real.pi*Real.Gamma ((d:ℝ)/2)) := by
  have hdR : (2:ℝ)≤ d := by exact_mod_cast hd
  have h1 : 0<((d:ℝ)-1)/2 := by linarith
  have h2 : 0<(d:ℝ)/2 := by linarith
  rw [sphereRieszConstant,sphereArea_gamma (by omega),rieszConstant,
    show ((d:ℝ)+1)/2=((d:ℝ)-1)/2+1 by ring,Real.Gamma_add_one h1.ne']
  have hp : Real.pi^(((d:ℝ)-1)/2+1) = (Real.sqrt Real.pi)^d * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le,← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [hp]
  have hg := Real.Gamma_pos_of_pos h2
  have hp' := Real.sqrt_pos_of_pos Real.pi_pos
  field_simp [hg.ne',hp'.ne',show (d:ℝ)-1≠0 by linarith]
  try ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePolarRadial -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

/-- Genuine polar-coordinate integral in the radial-first order, with
the actual Haar surface measure and radial density. -/
theorem sphere_polar_integral_radial_first {d:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:Integrable f volume) :
    (∫ x,f x) = ∫ r in Ioi (0:ℝ), r^(d-1)*(∫ u,f (r • (u:Space d)) ∂sphereSurface d) := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→ℝ := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = ∫ r:Ioi (0:ℝ), ∫ u:UnitSphere d,f (r.1 • u.1) ∂μ.toSphere ∂Measure.volumeIoiPow (d-1) :=
      integral_prod_symm _ hG
    _ = _ := by
      unfold Measure.volumeIoiPow
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
      simp only [smul_eq_mul]
      have heq : (fun x:Ioi (0:ℝ)=> (ENNReal.ofReal (x.1^(d-1))).toReal *
        ∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere) =
        fun x:Ioi (0:ℝ)=> x.1^(d-1)*∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere := by
        funext x
        rw [ENNReal.toReal_ofReal (pow_nonneg x.2.out.le _)]
      rw [heq]
      exact integral_subtype_comap measurableSet_Ioi (fun r:ℝ=>r^(d-1)*∫ u:UnitSphere d,f (r • u.1) ∂μ.toSphere)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereBetaAlgebra -/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace R248.SphereBetaAlgebra

/-! ### Section 2: Spherical potentials and the beta mixture change of variables -/

/-- The denominator `D_ρ(t) = 1 - 2 ρ t + ρ²` appearing in the spherical Poisson
and potential kernels. -/
noncomputable def D_rho (ρ t : ℝ) : ℝ := 1 - 2 * ρ * t + ρ ^ 2

/-- The beta-integral substitution `z(v) = (1 - v)(1 - ρ² v) / v`. -/
noncomputable def z_sub (ρ v : ℝ) : ℝ := (1 - v) * (1 - ρ ^ 2 * v) / v

/-- Expanded form of `z_sub`: `z(v) = v⁻¹ - (1 + ρ²) + ρ² v`. -/
lemma z_sub_eq_expanded {ρ v : ℝ} (hv : v ≠ 0) :
    z_sub ρ v = v⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * v := by
  unfold z_sub
  field_simp [hv]
  ring

/-- Key algebraic identity in Eq. (2.1): `D_ρ(t) + z(v) = D_{ρ v}(t) / v`. -/
theorem D_rho_add_z_sub {ρ t v : ℝ} (hv : v ≠ 0) :
    D_rho ρ t + z_sub ρ v = D_rho (ρ * v) t / v := by
  unfold D_rho z_sub
  field_simp [hv]
  ring

/-- Derivative of the substitution `z(v)`: `dz/dv = -(1 - ρ² v²) / v²`. -/
theorem hasDerivAt_z_sub {ρ v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (z_sub ρ) (-(1 - ρ ^ 2 * v ^ 2) / v ^ 2) v := by
  have heq : z_sub ρ =ᶠ[nhds v] fun x => x⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with x hx
    exact z_sub_eq_expanded hx
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv
  have h2 : HasDerivAt (fun _ : ℝ => (1 + ρ ^ 2 : ℝ)) 0 v := hasDerivAt_const v _
  have h3 : HasDerivAt (fun x : ℝ => ρ ^ 2 * x) (ρ ^ 2 * 1) v :=
    (hasDerivAt_id v).const_mul (ρ ^ 2)
  have h := (h1.sub h2).add h3
  have hval : -(v ^ 2)⁻¹ - 0 + ρ ^ 2 * 1 = -(1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    field_simp [hv]
    ring
  rw [hval] at h
  exact h.congr_of_eventuallyEq heq

/-- Positivity of `z(v)` for `0 ≤ ρ < 1` and `0 < v < 1`. -/
lemma z_sub_pos {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < z_sub ρ v := by
  unfold z_sub
  have h1 : 0 < 1 - v := sub_pos.mpr hv1
  have h2 : ρ ^ 2 * v < 1 := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith
  have h3 : 0 < 1 - ρ ^ 2 * v := sub_pos.mpr h2
  positivity

/-- Positivity of `D_ρ(t)` for `0 ≤ ρ < 1` and `-1 ≤ t ≤ 1`. -/
lemma D_rho_pos {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : |t| ≤ 1) :
    0 < D_rho ρ t := by
  unfold D_rho
  have ht1 : t ≤ 1 := (abs_le.mp ht).2
  have h : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by nlinarith
  have hpos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  linarith

/-- Exact integrand factorization for the beta mixture identity (Eq. 2.1):
`z^(-1/2) * |dz/dv| / (D_ρ + z)^(d/2)`
`= v^((d-3)/2) * (1 - v)^(-1/2) / √(1 - ρ² v) * ((1 - (ρ v)²) / D_{ρ v}^(d/2))`. -/
theorem mixture_integrand_factorization {ρ t v d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) (ht : |t| ≤ 1) :
    (z_sub ρ v) ^ (-(1 / 2 : ℝ)) * |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| /
        (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      v ^ ((d - 3) / 2) * (1 - v) ^ (-(1 / 2 : ℝ)) / Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - (ρ * v) ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
  have hvne : v ≠ 0 := ne_of_gt hv0
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have h1mrv : 0 < 1 - ρ ^ 2 * v := by nlinarith
  have h1mrv2 : 0 < 1 - ρ ^ 2 * v ^ 2 := by
    have hv2 : v ^ 2 < 1 := by nlinarith
    nlinarith
  have hρv0 : 0 ≤ ρ * v := mul_nonneg hρ0 (le_of_lt hv0)
  have hρv1 : ρ * v < 1 := by nlinarith
  have hDpv : 0 < D_rho (ρ * v) t := D_rho_pos hρv0 hρv1 ht
  -- Rewrite |dz/dv|
  have habs : |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| = (1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos h1mrv2, abs_of_pos (sq_pos_of_pos hv0)]
  -- Rewrite z^(-1/2)
  have hz_rpow : (z_sub ρ v) ^ (-(1 / 2 : ℝ)) =
      (1 - v) ^ (-(1 / 2 : ℝ)) * (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) * v ^ (1 / 2 : ℝ) := by
    unfold z_sub
    rw [Real.div_rpow (mul_nonneg (le_of_lt h1mv) (le_of_lt h1mrv)) (le_of_lt hv0),
        Real.mul_rpow (le_of_lt h1mv) (le_of_lt h1mrv),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hv0)]
    norm_num
  -- Rewrite (D_ρ + z)^(d/2)
  have hD_add_rpow : (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      (D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2) := by
    rw [D_rho_add_z_sub hvne, Real.div_rpow (le_of_lt hDpv) (le_of_lt hv0)]
  -- Rewrite 1 / sqrt(1 - ρ² v)
  have hsqrt : (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h1mrv)]
  -- Combine powers of v: v^(1/2) * v^(-2) * v^(d/2) = v^((d-3)/2)
  have hv_pow : v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2) = v ^ ((d - 3) / 2) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_sub hv0, ← Real.rpow_add hv0]
    congr 1
    push_cast
    ring
  rw [habs, hz_rpow, hD_add_rpow, hsqrt]
  have hmul_sq : (ρ * v) ^ 2 = ρ ^ 2 * v ^ 2 := by ring
  rw [hmul_sq]
  have h1 : (1 - v) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ * v ^ (1 / 2 : ℝ) *
      ((1 - ρ ^ 2 * v ^ 2) / v ^ 2) / ((D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2)) =
      (v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2)) * (1 - v) ^ (-(1 / 2 : ℝ)) /
        Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - ρ ^ 2 * v ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr h1mrv), ne_of_gt (Real.rpow_pos_of_pos hDpv _),
                ne_of_gt (Real.rpow_pos_of_pos hv0 _), hvne]
    try ring
  rw [h1, hv_pow]


end R248.SphereBetaAlgebra

end

/-! ## R248.ActualShellPolar -/

@[expose] public section

/-! Direct shell integration of the genuine classical kernel. The angular
receiver in the source is separated from its physical radial integration.
No Fourier multiplier is replaced by the polar model. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric Complex
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def realRieszKernel {d:ℕ} (i:Fin d) (x:Space d):ℝ:=rieszConstant d*x i/‖x‖^(d+1)

theorem classicalKernel_eq_realRiesz {d:ℕ} (i:Fin d) (x:Space d):
    classicalKernel i x=(realRieszKernel i x:ℂ):=rfl

theorem realRieszKernel_measurable {d:ℕ} (i:Fin d):Measurable (realRieszKernel i):=by
  unfold realRieszKernel
  exact (measurable_const.mul (EuclideanSpace.proj i).continuous.measurable).div (continuous_norm.measurable.pow_const _)

theorem realRieszKernel_far {d:ℕ} (i:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (hx:δ≤‖x‖):
    |realRieszKernel i x|≤ rieszConstant d/δ^d:=by
  rw [←Real.norm_eq_abs,←Complex.norm_real,←classicalKernel_eq_realRiesz]
  exact classicalKernel_far_norm i x hδ hx

def shellRealBand {n:ℕ} (wfreq r₀:ℝ) (x:Space (n+1)):ℝ:=
  (shellInterval wfreq).indicator (fun _=>Real.cos (wfreq*Real.sqrt (n+1:ℕ)*x 0/‖x‖)) (‖x‖/r₀)

theorem shellTest_eq_band {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    shellTest b r₀ K x=((∑ k∈range K,shellRealBand (shellFrequency b k) r₀ x):ℝ):=by
  unfold shellTest
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold shellRealBand
  by_cases h:‖x‖/r₀∈shellInterval (shellFrequency b k) <;> simp [h]

theorem shellRealBand_measurable {n:ℕ} (wfreq r₀:ℝ):Measurable (shellRealBand (n:=n) wfreq r₀):=by
  unfold shellRealBand
  have hP:Measurable (fun x:Space (n+1)=>Real.cos (wfreq*Real.sqrt (n+1:ℕ)*x 0/‖x‖)):=
    Real.continuous_cos.measurable.comp ((measurable_const.mul (EuclideanSpace.proj (0:Fin (n+1))).continuous.measurable).div continuous_norm.measurable)
  have hR:Measurable (fun x:Space (n+1)=>‖x‖/r₀):=continuous_norm.measurable.div_const _
  have hS:MeasurableSet ((fun x:Space (n+1)=>‖x‖/r₀)⁻¹' shellInterval wfreq):=hR (show MeasurableSet (shellInterval _) from measurableSet_Icc)
  exact hP.indicator hS

theorem shellRealBand_bound {n:ℕ} (wfreq r₀:ℝ) (x:Space (n+1)):|shellRealBand wfreq r₀ x|≤1:=by
  unfold shellRealBand
  by_cases h:‖x‖/r₀∈shellInterval wfreq
  · rw [indicator_of_mem h];exact Real.abs_cos_le_one _
  · rw [indicator_of_notMem h];norm_num

theorem shellRealBand_integrable {n:ℕ} {wfreq r₀:ℝ} (hwfreq:1≤ wfreq) (hr:0< r₀):
    Integrable (shellRealBand (n:=n) wfreq r₀):=by
  let S:=cutoffRegion (d:=n+1) (2*r₀)
  have hM:=shellRealBand_measurable (n:=n) wfreq r₀
  have hB:=shellRealBand_bound (n:=n) wfreq r₀
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space (n+1))):=⟨by rw [Measure.restrict_apply_univ];exact cutoffRegion_finite _⟩
  have H:Integrable (shellRealBand (n:=n) wfreq r₀) (volume.restrict S):=
    (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hB x)
  apply ((integrable_indicator_iff (cutoffRegion_measurable _)).mpr H).congr
  exact Eventually.of_forall fun x=>by
    by_cases hx:x∈S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      unfold shellRealBand
      symm
      apply indicator_of_notMem
      intro h
      have hU: (2/1000:ℝ)/wfreq^2≤2/1000:=div_le_self (by norm_num) (one_le_pow₀ hwfreq)
      have hX:2<‖x‖/r₀:=(lt_div_iff₀ hr).mpr (lt_of_not_ge hx)
      linarith [h.2]

theorem shellRealBand_nonzero_radius {n:ℕ} {wfreq r₀:ℝ} (hr:0< r₀) {x:Space (n+1)}
    (hx:shellRealBand wfreq r₀ x≠0):
    1+(1/1000:ℝ)/wfreq^2≤‖x‖/r₀:=by
  have h:‖x‖/r₀∈shellInterval wfreq:=Classical.byContradiction (fun hh=>hx (indicator_of_notMem hh _))
  exact h.1

theorem shellBand_kernel_integrable {n:ℕ} {wfreq r₀ s:ℝ} (hwfreq:1≤ wfreq) (hr:0< r₀)
    (hs:0≤ s) (hsep:s<1+(1/1000:ℝ)/wfreq^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    Integrable (fun y=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y):=by
  have hI:=shellRealBand_integrable (n:=n) hwfreq hr
  let δ:=r₀*(1+(1/1000:ℝ)/wfreq^2-s)
  have hδ:0<δ:=mul_pos hr (sub_pos.mpr hsep)
  have hM:Measurable (fun y=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y):=
    ((realRieszKernel_measurable i).comp (measurable_const.sub measurable_id)).mul (shellRealBand_measurable _ _)
  apply (hI.abs.const_mul (rieszConstant (n+1)/δ^(n+1))).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    by_cases hy:shellRealBand wfreq r₀ y=0
    · rw [hy,mul_zero,norm_zero,abs_zero,mul_zero]
    · have hY:=shellRealBand_nonzero_radius hr hy
      have H:=norm_sub_norm_le y ((r₀*s) • v.1)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hs),sphere_unit_norm,mul_one,norm_sub_rev] at H
      have hsY:δ≤‖(r₀*s) • v.1-y‖:=by unfold δ;have HH:=(le_div_iff₀ hr).mp hY;linarith
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (realRieszKernel_far i _ hδ hsY) (abs_nonneg _)

theorem realRieszKernel_polar {d:ℕ} (hd:0< d) (i:Fin d) {s r:ℝ} (hs:0≤ s) (hr:0< r) (hsr:s< r)
    (v u:UnitSphere d):
    r^(d-1)*realRieszKernel i (s • v.1-r • u.1)=
      (rieszConstant d/r)*((s/r)*v.1 i-u.1 i)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2)):=by
  let ρ:=s/r
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hNorm:‖ρ • v.1-u.1‖^2=D:=by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hr.le),sphere_unit_norm,sphere_unit_norm,inner_smul_left]
    unfold D D_rho
    rw [real_inner_comm v.1 u.1]
    simp only [starRingEnd_apply,star_trivial]
    unfold ρ
    ring
  have hP:0< D:=by
    rw [←hNorm]
    apply sq_pos_of_pos
    have H:=norm_sub_norm_le u.1 (ρ • v.1)
    rw [sphere_unit_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hr.le),sphere_unit_norm,mul_one,norm_sub_rev] at H
    have hρ:ρ<1:=(div_lt_one hr).mpr hsr
    linarith
  have hN:‖s • v.1-r • u.1‖=r*Real.sqrt D:=by
    have H:s • v.1-r • u.1=r • (ρ • v.1-u.1):=by
      rw [smul_sub,smul_smul,show r*ρ=s by unfold ρ;field_simp [hr.ne']]
    rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    congr 1
    rw [←hNorm,Real.sqrt_sq (norm_nonneg _)]
  have hD:D^(-(((d:ℝ)+1)/2))=((Real.sqrt D)^(d+1))⁻¹:=by
    rw [Real.rpow_neg hP.le,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 1
    push_cast
    ring
  change _=(rieszConstant d/r)*(ρ*v.1 i-u.1 i)*D^(-(((d:ℝ)+1)/2))
  rw [hD]
  unfold realRieszKernel
  rw [PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,hN,mul_pow]
  have hdP:d+1=(d-1)+2:=by omega
  rw [hdP,pow_add r,pow_add (Real.sqrt D)]
  unfold ρ
  field_simp [hr.ne',(Real.sqrt_pos.2 hP).ne'] <;> ring

theorem normalized_shell_band_polar {n:ℕ} {wfreq s:ℝ} (hwfreq:1≤ wfreq) (hs:0≤ s)
    (hsep:s<1+(1/1000:ℝ)/wfreq^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ∫ y,realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y=
      (rieszConstant (n+1)*sphereArea (n+1))*∫ r in shellInterval wfreq,
        (1/r)*∫ u:UnitSphere (n+1),((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((((n+1:ℕ):ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt (n+1:ℕ)*u.1 0) ∂sphereProb (n+1):=by
  let d:=n+1
  let F:=fun y:Space d=>realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y
  have hI:Integrable F:=by simpa only [one_mul] using shellBand_kernel_integrable hwfreq (r₀:=1) zero_lt_one hs hsep v i
  rw [sphere_polar_integral_radial_first (by omega : 0< d) hI]
  let G:=fun r:ℝ=>(1/r)*∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d
  change (∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)=
     (rieszConstant d*sphereArea d)*∫ r in shellInterval wfreq,G r
  have hIncl:shellInterval wfreq⊆Ioi (0:ℝ):=by
    intro r hr
    change 0< r
    have H:1+(1/1000:ℝ)/wfreq^2≤ r:=hr.1
    linarith [div_nonneg (by norm_num : (0:ℝ)≤1/1000) (sq_nonneg wfreq)]
  have hSm:MeasurableSet (shellInterval wfreq):=measurableSet_Icc
  have hInt:∀ r:ℝ,0< r → r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d=
      (shellInterval wfreq).indicator (fun r=>(rieszConstant d*sphereArea d)*G r) r:=by
    intro r hr
    have hNorm:∀ u:UnitSphere d,‖r • u.1‖=r:=by intro u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one]
    by_cases h:r∈shellInterval wfreq
    · rw [indicator_of_mem h,sphereSurface_integral_eq (by omega : 0< d)]
      have hsr:s< r:=hsep.trans_le h.1
      have hF:∀ u:UnitSphere d,F (r • u.1)=realRieszKernel i (s • v.1-r • u.1)*Real.cos (wfreq*Real.sqrt d*u.1 0):=by
        intro u
        unfold F shellRealBand
        rw [hNorm,div_one,indicator_of_mem h,PiLp.smul_apply,smul_eq_mul]
        congr 2
        field_simp [hr.ne']
        simp only [d,Nat.cast_succ,add_comm]
        ring
      simp_rw [hF]
      rw [←mul_assoc,mul_comm (r^(d-1)) (sphereArea d),mul_assoc,←integral_const_mul]
      have hK:∀ u:UnitSphere d,r^(d-1)*(realRieszKernel i (s • v.1-r • u.1)*Real.cos (wfreq*Real.sqrt d*u.1 0))=
          (rieszConstant d/r)*(((s/r)*v.1 i-u.1 i)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0)):=by
        intro u
        rw [←mul_assoc,realRieszKernel_polar (by omega) i hs hr hsr v u]
        ring
      simp_rw [hK,integral_const_mul]
      unfold G
      ring
    · rw [indicator_of_notMem h]
      have hf:∀ u:UnitSphere d,F (r • u.1)=0:=by
        intro u
        unfold F shellRealBand
        rw [hNorm,div_one,indicator_of_notMem h,mul_zero]
      simp [hf]
  have hA:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),(shellInterval wfreq).indicator (fun r=>(rieszConstant d*sphereArea d)*G r) r:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hInt r hr
  rw [hA,integral_indicator hSm,Measure.restrict_restrict hSm,inter_eq_left.mpr hIncl,integral_const_mul]


theorem shellRealBand_scale {n:ℕ} (wfreq:ℝ) {r₀:ℝ} (hr:0< r₀) (x:Space (n+1)):
    shellRealBand wfreq r₀ (r₀ • x)=shellRealBand wfreq 1 x:=by
  unfold shellRealBand
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_left₀ _ hr.ne',div_one,PiLp.smul_apply,smul_eq_mul]
  by_cases h:x=0
  · subst x;simp
  · congr 1
    funext t
    congr 1
    field_simp [hr.ne',show ‖x‖≠0 from norm_ne_zero_iff.mpr h] <;> ring

theorem shellRealKernel_scale {d:ℕ} (i:Fin d) {r₀:ℝ} (hr:0< r₀) (x:Space d):
    realRieszKernel i (r₀ • x)=(r₀^d)⁻¹*realRieszKernel i x:=by
  have H:=classicalKernel_smul i hr x
  rw [classicalKernel_eq_realRiesz,classicalKernel_eq_realRiesz,Complex.real_smul,←Complex.ofReal_mul,Complex.ofReal_inj] at H
  exact H

theorem shellRealBand_integral_scale {n:ℕ} (wfreq s:ℝ) {r₀:ℝ} (hr:0< r₀)
    (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ∫ y,realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y=
      ∫ y,realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y:=by
  let d:=n+1
  let F:=fun y:Space d=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y
  let G:=fun y:Space d=>realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y
  have H:=affine_integral F (0:Space d) hr
  simp only [zero_add,smul_eq_mul] at H
  have hEq:∀ y:Space d,F (r₀ • y)=(r₀^d)⁻¹*G y:=by
    intro y
    unfold F G
    rw [←smul_smul,←smul_sub,shellRealKernel_scale i hr,shellRealBand_scale wfreq hr]
    ring
  simp_rw [hEq,integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) H).symm

def normalizedShellAngular {n:ℕ} (wfreq s:ℝ) (v:UnitSphere (n+1)) (i:Fin (n+1)) (r:ℝ):ℝ:=
  (1/r)*∫ u:UnitSphere (n+1),((s/r)*v.1 i-u.1 i)*
       (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((((n+1:ℕ):ℝ)+1)/2))*
       Real.cos (wfreq*Real.sqrt (n+1:ℕ)*u.1 0) ∂sphereProb (n+1)

theorem actual_shell_convolution_polar {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0< r₀) (hs:0≤ s) (hL:0< L) (hfreq:∀ k∈range K,shellFrequency b k≤ L)
    (hsep:s<1+(1/1000:ℝ)/L^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    convolution (classicalKernel i) (shellTest b r₀ K) ((r₀*s) • v.1)=
      ((rieszConstant (n+1)*sphereArea (n+1))*∑ k∈range K,
        ∫ r in shellInterval (shellFrequency b k),normalizedShellAngular (shellFrequency b k) s v i r:ℝ):=by
  let d:=n+1
  let x:Space d:=(r₀*s) • v.1
  have hsepK:∀ k∈range K,s<1+(1/1000:ℝ)/(shellFrequency b k)^2:=by
    intro k hk
    have H: (1/1000:ℝ)/L^2≤(1/1000:ℝ)/(shellFrequency b k)^2:=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (shellFrequency_pos b k) 2) (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2)
    linarith
  have hI:∀ k∈range K,Integrable (fun y:Space d=>realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y):=
    fun k hk=>shellBand_kernel_integrable (shellFrequency_ge_one b k) hr hs (hsepK k hk) v i
  rw [convolution_commute_source]
  have hE:∀ y:Space d,classicalKernel i (x-y)*shellTest b r₀ K y=
      ((∑ k∈range K,realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y):ℝ):=by
    intro y
    rw [classicalKernel_eq_realRiesz,shellTest_eq_band,←Complex.ofReal_mul,Finset.mul_sum]
  change (∫ y,classicalKernel i (x-y)*shellTest b r₀ K y)=_
  simp_rw [hE]
  rw [integral_complex_ofReal,integral_finsetSum _ hI]
  have hP:∀ k∈range K,
      (∫ y,realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y)=
        (rieszConstant d*sphereArea d)*∫ r in shellInterval (shellFrequency b k),normalizedShellAngular (shellFrequency b k) s v i r:=by
    intro k hk
    unfold x
    rw [shellRealBand_integral_scale _ _ hr]
    exact normalized_shell_band_polar (shellFrequency_ge_one b k) hs (hsepK k hk) v i
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl hP

end
end R248.Actual

end

/-! ## R248.ActualSphereDifferential -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset
open scoped RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereAxis {d:ℕ} (i:Fin d) : Space d := EuclideanSpace.single i 1
def spherePartial {d:ℕ} (f:Space d→ℝ) (i:Fin d) (x:Space d) :=
  fderiv ℝ f x (sphereAxis i)
def sphereGradient {d:ℕ} (f:Space d→ℝ) (x:Space d) : Space d :=
  (WithLp.equiv 2 (Fin d→ℝ)).symm (fun i=>spherePartial f i x)
def sphereLaplacian {d:ℕ} (f:Space d→ℝ) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (spherePartial f i) i x
def sphereDivergence {d:ℕ} (F:Space d→Space d) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (fun y=>F y i) i x

lemma sphereAxis_apply {d:ℕ} (i j:Fin d): sphereAxis i j=if j=i then 1 else 0 := by
  simp [sphereAxis,PiLp.single_apply]
lemma sphereAxis_norm {d:ℕ} (i:Fin d): ‖sphereAxis i‖=1 := by simp [sphereAxis]
lemma sphereGradient_apply {d:ℕ} (f:Space d→ℝ) (x:Space d) (i:Fin d):
    sphereGradient f x i=spherePartial f i x := rfl
lemma sphere_fderiv_sum {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v=∑ i:Fin d,v i*spherePartial f i x := by
  have he: v=∑ i:Fin d,v i • sphereAxis i := by
    simpa [sphereAxis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [he]
  rw [map_sum]
  simp [spherePartial,map_smul,smul_eq_mul]
lemma sphere_fderiv_inner {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v = ⟪sphereGradient f x, v⟫_ℝ := by
  rw [sphere_fderiv_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sphereGradient_apply,real_inner_comm,RCLike.inner_apply]
  simp [mul_comm]

lemma spherePartial_mul {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y*g y) i x=spherePartial f i x*g x+f x*spherePartial g i x := by
  have h:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold spherePartial
  change fderiv ℝ (f*g) x (sphereAxis i)=_
  rw [h]
  simp [mul_comm,add_comm]
lemma spherePartial_add {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y+g y) i x=spherePartial f i x+spherePartial g i x := by
  unfold spherePartial
  change fderiv ℝ (f+g) x (sphereAxis i)=_
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_sub {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y-g y) i x=spherePartial f i x-spherePartial g i x := by
  unfold spherePartial
  change fderiv ℝ (f-g) x (sphereAxis i)=_
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_const_mul {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (c:ℝ) (i:Fin d):spherePartial (fun y=>c*f y) i x=c*spherePartial f i x := by
  unfold spherePartial
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma spherePartial_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f) (i:Fin d):
    ContDiff ℝ ⊤ (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma sphereLaplacian_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f):
    ContDiff ℝ ⊤ (sphereLaplacian f) := by
  unfold sphereLaplacian
  exact ContDiff.sum (fun i hi=>(spherePartial_contDiff (spherePartial_contDiff hf i) i))

lemma sphere_coord_proj_differentiable {d:ℕ} (i:Fin d):
    Differentiable ℝ (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).differentiable
lemma sphere_coord_proj_contDiff {d:ℕ} (i:Fin d) {n:WithTop ℕ∞} :
    ContDiff ℝ n (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff
lemma spherePartial_coord {d:ℕ} (i j:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>x j) i x=if j=i then 1 else 0 := by
  unfold spherePartial
  rw [show fderiv ℝ (fun x:Space d=>x j) x=EuclideanSpace.proj (𝕜:=ℝ) j from
    (EuclideanSpace.proj (𝕜:=ℝ) j).fderiv]
  exact sphereAxis_apply i j

/-- Genuine whole-space directional derivative integrates to zero for C¹
compactly supported scalar functions. Use the actual Lipschitz integration
by parts lemma with the constant-one test, not a boundary axiom. -/
theorem sphere_integral_partial_zero {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f)
    (hcomp:HasCompactSupport f) (i:Fin d):
    (∫ x,spherePartial f i x)=0 := by
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hcomp hf (by norm_num)
  have hconst : LipschitzWith 0 (fun _:Space d=>(1:ℝ)):=LipschitzWith.const _
  have H:=LipschitzWith.integral_lineDeriv_mul_eq (μ:=volume) hconst hC hcomp (-sphereAxis i)
  have hzero (x:Space d):lineDeriv ℝ (fun _:Space d=>(1:ℝ)) x (-sphereAxis i)=0 := by
    rw [(differentiableAt_const (c:=(1:ℝ))).lineDeriv_eq_fderiv]
    simp
  simp_rw [hzero,zero_mul,integral_zero,neg_neg,mul_one] at H
  suffices (∫ x,lineDeriv ℝ f x (sphereAxis i))=∫ x,spherePartial f i x by rw [←this];exact H.symm
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=> (hf.differentiable (by norm_num) x).lineDeriv_eq_fderiv)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereCutoff -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereCutArg {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := (R^2+ε-‖x‖^2)/ε
def sphereCut {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := Real.smoothTransition (sphereCutArg R ε x)
def sphereCutSlope {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ :=
  (2/ε)*deriv Real.smoothTransition (sphereCutArg R ε x)

lemma sphereCut_contDiff {d:ℕ} (R ε:ℝ) {n:ℕ∞} :
    ContDiff ℝ n (sphereCut (d:=d) R ε) := by
  unfold sphereCut sphereCutArg
  have hn : ContDiff ℝ n (fun x:Space d=>‖x‖^2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff (n:=n)).comp ((contDiff_const.sub hn).div_const ε)

lemma sphereCut_range {d:ℕ} (R ε:ℝ) (x:Space d):
    0 ≤ sphereCut R ε x ∧ sphereCut R ε x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma sphereCut_one {d:ℕ} {R ε:ℝ} (hR:0< R) (he:0<ε) (x:Space d) (hx:‖x‖≤ R) :
    sphereCut R ε x=1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold sphereCutArg
  rw [le_div_iff₀ he,one_mul]
  nlinarith [sq_le_sq₀ (norm_nonneg x) hR.le |>.mpr hx]
lemma sphereCut_zero {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε≤‖x‖^2):
    sphereCut R ε x=0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le)

lemma smoothTransition_deriv_zero_of_lt {t:ℝ} (ht:t<0) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos hx.le
  exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_zero_of_gt {t:ℝ} (ht:1< t) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>1 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl

lemma sphereCutSlope_cont {d:ℕ} (R ε:ℝ) : Continuous (sphereCutSlope (d:=d) R ε) := by
  unfold sphereCutSlope sphereCutArg
  exact continuous_const.mul (smoothTransition_deriv_cont.comp
    ((continuous_const.sub (continuous_norm.pow _)).div_const _))
lemma sphereCutSlope_zero_outer {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε<‖x‖^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hx) he),mul_zero]
lemma sphereCutSlope_zero_inner {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:‖x‖^2< R^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_gt (by rw [lt_div_iff₀ he]; linarith),mul_zero]

lemma sphereCut_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCut (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCut_zero he x hs.le)

lemma sphereCutSlope_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCutSlope (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCutSlope_zero_outer he x hs)

lemma spherePartial_line {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x) (i:Fin d):
    HasDerivAt (fun t:ℝ=>f (x+t • sphereAxis i)) (spherePartial f i x) 0 := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  convert h using 1 <;> simp [spherePartial,Function.comp_def,Pi.add_apply]
lemma sphereAxis_inner {d:ℕ} (x:Space d) (i:Fin d): ⟪x,sphereAxis i⟫_ℝ=x i := by
  rw [PiLp.inner_apply]
  simp [sphereAxis_apply,RCLike.inner_apply,Finset.sum_ite_eq',mul_comm]

lemma sphereCut_partial {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (i:Fin d):
    spherePartial (sphereCut R ε) i x= -sphereCutSlope R ε x * x i := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have hs := hline.norm_sq
  have harg := ((hasDerivAt_const (0:ℝ) (R^2+ε)).sub hs).div_const ε
  simp only [zero_smul,add_zero,sphereAxis_inner,zero_sub] at harg
  have h := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
    (sphereCutArg R ε x)).hasDerivAt.comp_of_eq 0 harg (by simp [sphereCutArg])
  have hf := (sphereCut_contDiff R ε (n:=1)).differentiable (by norm_num) x
  have hh:=spherePartial_line hf i
  unfold sphereCut sphereCutArg at hh
  have H := hh.unique (by simpa [sphereCutArg,Function.comp_def] using h)
  unfold sphereCut sphereCutArg
  rw [H]
  unfold sphereCutSlope sphereCutArg
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereRadialPower -/

@[expose] public section
namespace R248.Actual
open Filter Set Finset
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereRadialPower {d:ℕ} (a:Space d) (p:ℝ) (x:Space d) : ℝ := (‖x-a‖^2)^(p/2)

lemma sphereRadialPower_contDiffAt {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereRadialPower a p) x := by
  unfold sphereRadialPower
  have hs : ContDiff ℝ n (fun t:Space d=>‖t-a‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact hs.contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

lemma spherePartial_normSq_shift {d:ℕ} (a x:Space d) (i:Fin d):
    spherePartial (fun y=>‖y-a‖^2) i x=2*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq
  unfold spherePartial
  rw [h.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply_apply]
  rw [sphereAxis_inner,PiLp.sub_apply,two_smul]
  ring

lemma spherePartial_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (sphereRadialPower a p) i x =
      p*(‖x-a‖^2) ^ (p/2-1)*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq.rpow_const (p:=p/2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  unfold spherePartial sphereRadialPower
  rw [h.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply_apply]
  rw [sphereAxis_inner,PiLp.sub_apply]
  ring

lemma sphereGradient_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereGradient (sphereRadialPower a p) x =
      (p*(‖x-a‖^2)^(p/2-1)) • (x-a) := by
  apply PiLp.ext
  intro i
  rw [sphereGradient_apply,spherePartial_radialPower hx p i]
  rfl

lemma spherePartial_eventually_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i x=spherePartial g i x := by
  unfold spherePartial
  rw [h.fderiv_eq]

lemma sphereRadialPower_second {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (spherePartial (sphereRadialPower a p) i) i x =
      p*(‖x-a‖^2)^(p/2-1)+p*(p-2)*(‖x-a‖^2)^(p/2-2)*(x i-a i)^2 := by
  have hEq : spherePartial (sphereRadialPower a p) i =ᶠ[𝓝 x]
      fun y=>p*sphereRadialPower a (p-2) y*(y i-a i) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [spherePartial_radialPower hy]
    unfold sphereRadialPower
    congr 2
    ring
  rw [spherePartial_eventually_eq hEq i]
  have hp : DifferentiableAt ℝ (sphereRadialPower a (p-2)) x :=
    (sphereRadialPower_contDiffAt hx (p-2) 1).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun y:Space d=>y i) x := (sphere_coord_proj_differentiable i).differentiableAt
  rw [spherePartial_mul (hp.const_mul p) (hc.sub_const (a i)),
    spherePartial_const_mul hp, spherePartial_radialPower hx (p-2) i]
  have hconst : spherePartial (fun y=>y i-a i) i x=1 := by
    rw [spherePartial_sub hc (differentiableAt_const _),spherePartial_coord]
    unfold spherePartial
    simp
  rw [hconst,mul_one]
  unfold sphereRadialPower
  rw [show (p-2)/2-1=p/2-2 by ring,show (p-2)/2=p/2-1 by ring]
  ring

lemma sphere_normSq_coords {d:ℕ} (x:Space d):
    ‖x‖^2=∑ i:Fin d,(x i)^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) x

theorem sphereRadialPower_laplacian {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereLaplacian (sphereRadialPower a p) x =
      p*(p+(d:ℝ)-2)*(‖x-a‖^2)^(p/2-1) := by
  unfold sphereLaplacian
  simp_rw [sphereRadialPower_second hx p,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  have hsq : (∑ i:Fin d,(x i-a i)^2)=‖x-a‖^2 := by
    rw [sphere_normSq_coords]
    rfl
  rw [hsq]
  have hb:0<‖x-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hpr : (‖x-a‖^2)^(p/2-2)*‖x-a‖^2 = (‖x-a‖^2)^(p/2-1) := by
    calc
      _ = (‖x-a‖^2)^(p/2-2)*(‖x-a‖^2)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hb];congr 1;ring
  rw [mul_assoc (p*(p-2)),hpr]
  ring

theorem sphereFundamental_harmonic_off_pole {d:ℕ} {a x:Space d} (hx:x≠a):
    sphereLaplacian (sphereRadialPower a (2-(d:ℝ))) x=0 := by
  rw [sphereRadialPower_laplacian hx]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereRegularization -/

@[expose] public section
namespace R248.Actual
open Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereRegPower {d:ℕ} (a:Space d) (p r:ℝ) (x:Space d):ℝ :=
  (1-sphereCut (r/4) (r^2/16) (x-a))*sphereRadialPower a p x

lemma sphereRegPower_eq {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0< r)
    (hx:r/2<‖x-a‖): sphereRegPower a p r x=sphereRadialPower a p x := by
  unfold sphereRegPower
  have hpow:(r/4)^2+r^2/16≤‖x-a‖^2 := by
    have hh:=(sq_lt_sq₀ (by positivity:0≤ r/2) (norm_nonneg (x-a))).mpr hx
    nlinarith [sq_nonneg r]
  rw [sphereCut_zero (by positivity) _ hpow,sub_zero,one_mul]

lemma sphereRegPower_eq_nhds {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0< r)
    (hx:r/2<‖x-a‖):
    sphereRegPower a p r =ᶠ[𝓝 x] sphereRadialPower a p := by
  have hOp : IsOpen {y:Space d|r/2<‖y-a‖}:=isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [hOp.mem_nhds hx] with y hy
  exact sphereRegPower_eq p hr hy

lemma sphereRegPower_contDiff {d:ℕ} (a:Space d) (p:ℝ) {r:ℝ} (hr:0< r) (n:ℕ∞):
    ContDiff ℝ n (sphereRegPower a p r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=a
  · subst x
    have hEq:sphereRegPower a p r =ᶠ[𝓝 a] (fun _=>0) := by
      filter_upwards [Metric.ball_mem_nhds a (show 0< r/4 by positivity)] with y hy
      unfold sphereRegPower
      have hnorm:‖y-a‖≤ r/4:=(by simpa [mem_ball,dist_eq_norm] using hy : ‖y-a‖< r/4).le
      rw [sphereCut_one (by positivity) (by positivity) _ hnorm,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · unfold sphereRegPower
    have hc : ContDiff ℝ n (fun y:Space d=>sphereCut (r/4) (r^2/16) (y-a)) :=
      (sphereCut_contDiff _ _).comp (contDiff_id.sub contDiff_const)
    exact (contDiffAt_const.sub hc.contDiffAt).mul (sphereRadialPower_contDiffAt hx p _)

lemma spherePartial_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i =ᶠ[𝓝 x] spherePartial g i := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact spherePartial_eventually_eq hy i
lemma sphereLaplacian_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g):
    sphereLaplacian f x=sphereLaplacian g x := by
  unfold sphereLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_eventually_eq (spherePartial_nhds_eq h i) i

lemma sphereRegPower_gradient {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0< r)
    (hx:r/2<‖x-a‖):
    sphereGradient (sphereRegPower a p r) x=sphereGradient (sphereRadialPower a p) x := by
  apply PiLp.ext
  intro i
  exact spherePartial_eventually_eq (sphereRegPower_eq_nhds p hr hx) i
lemma sphereRegFundamental_harmonic {d:ℕ} {a x:Space d} {r:ℝ} (hr:0< r)
    (hx:r/2<‖x-a‖):
    sphereLaplacian (sphereRegPower a (2-(d:ℝ)) r) x=0 := by
  rw [sphereLaplacian_nhds_eq (sphereRegPower_eq_nhds _ hr hx)]
  apply sphereFundamental_harmonic_off_pole
  intro he
  rw [he,sub_self,norm_zero] at hx
  linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereBeta -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Real intervalIntegral
open R248.SphereBetaAlgebra
noncomputable section

def betaSphereDensity (d:ℕ) (v:ℝ) : ℝ := v^(((d:ℝ)-3)/2)*(1-v)^(-(1/2:ℝ))
def betaSphereMass (d:ℕ) : ℝ := ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v

lemma betaSphereDensity_pos {d:ℕ} {v:ℝ} (hv:v∈Ioo 0 1): 0< betaSphereDensity d v := by
  unfold betaSphereDensity
  exact mul_pos (Real.rpow_pos_of_pos hv.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _)

lemma betaSphereDensity_integrable {d:ℕ} (hd:2≤ d) :
    IntegrableOn (betaSphereDensity d) (Ioo 0 1) := by
  -- Use the actual complex Euler beta integral on its convergence domain.
  let a:ℝ:=(d:ℝ)-1
  have ha:0< a:=by
    unfold a
    have h:(2:ℝ)≤ d:=by exact_mod_cast hd
    linarith
  have hb := Complex.betaIntegral_convergent (u:=((a/2:ℝ):ℂ)) (v:=(1/2:ℂ))
    (by simpa using half_pos ha) (by norm_num)
  have hi : IntegrableOn (fun x:ℝ=>(x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))
      (Ioo 0 1) := hb.1.mono_set Ioo_subset_Ioc_self
  have hreal : IntegrableOn (fun x:ℝ=>Complex.reCLM ((x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))) (Ioo 0 1) := Complex.reCLM.integrable_comp hi
  apply hreal.congr_fun _ measurableSet_Ioo
  intro v hv
  have h1 : 0≤ v:=hv.1.le
  have h2 : 0≤1-v:=by linarith [hv.2]
  change ((v:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(v:ℂ))^((1/2:ℂ)-1)).re=betaSphereDensity d v
  rw [show ((a/2:ℝ):ℂ)-1=((a/2-1:ℝ):ℂ) by push_cast;ring,
    show (1/2:ℂ)-1=((-(1/2):ℝ):ℂ) by norm_num,
    show (1-(v:ℂ))=((1-v:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_cpow h1,← Complex.ofReal_cpow h2,← Complex.ofReal_mul,Complex.ofReal_re]
  unfold betaSphereDensity a
  congr 2
  ring

lemma betaSphereMass_pos {d:ℕ} (hd:2≤ d) : 0< betaSphereMass d := by
  unfold betaSphereMass
  have hnon : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] betaSphereDensity d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using (betaSphereDensity_pos hv).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnon (betaSphereDensity_integrable hd)]
  have hsub:Ioo (0:ℝ) 1 ⊆ Function.support (betaSphereDensity d) :=
    fun v hv=>(betaSphereDensity_pos hv).ne'
  have h : 0 < (volume.restrict (Ioo (0:ℝ) 1)) (Ioo 0 1) := by
    simp [Measure.restrict_apply,measurableSet_Ioo,Real.volume_Ioo]
  exact h.trans_le (measure_mono hsub)

lemma betaSub_strictAnti {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1) :
    StrictAntiOn (z_sub ρ) (Ioo 0 1) := by
  intro v hv w hw h
  rw [z_sub_eq_expanded hv.1.ne',z_sub_eq_expanded hw.1.ne']
  have hρsq:ρ^2<1:=by nlinarith
  have hp:0< v*w:=mul_pos hv.1 hw.1
  have hlt:v*w<1:=by nlinarith [mul_lt_mul_of_pos_left hw.2 hv.1]
  have hprod:ρ^2*(v*w)<1:=by
    exact (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg ρ)).trans_lt (by simpa using hρsq)
  have hdif : (v⁻¹-(1+ρ^2)+ρ^2*v)-(w⁻¹-(1+ρ^2)+ρ^2*w) =
      (w-v)*(1-ρ^2*v*w)/(v*w) := by field_simp [hv.1.ne',hw.1.ne'];ring
  have hpos:0<(w-v)*(1-ρ^2*v*w)/(v*w) := by
    have h1:0<1-ρ^2*v*w:=by rw [mul_assoc]; exact sub_pos.mpr hprod
    exact div_pos (mul_pos (sub_pos.mpr h) h1) hp
  linarith

lemma betaSub_image {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1):
    z_sub ρ '' Ioo (0:ℝ) 1=Ioi (0:ℝ) := by
  apply Subset.antisymm
  · rintro y ⟨v,hv,rfl⟩
    exact z_sub_pos hρ0 hρ1 hv.1 hv.2
  · intro z hz
    change 0< z at hz
    let v:=1/(z+3)
    let w:=1-min (1/4:ℝ) (z/4)
    have hv0:0< v:=by unfold v;positivity
    have hv1:v<1/2:=by unfold v;rw [div_lt_iff₀ (by linarith:0< z+3)];linarith [hz]
    have hw0:1/2< w:=by unfold w;linarith [min_le_left (1/4:ℝ) (z/4)]
    have hw1:w<1:=by unfold w; have h:0 < min (1/4:ℝ) (z/4):=lt_min (by norm_num) (by positivity);linarith
    have hvw:v≤ w:=hv1.le.trans hw0.le
    have hzv:z< z_sub ρ v:=by
      rw [z_sub_eq_expanded hv0.ne']
      have hvi:v⁻¹=z+3:=by unfold v;field_simp
      rw [hvi]
      nlinarith [mul_nonneg (sq_nonneg ρ) hv0.le,show ρ^2<1 by nlinarith]
    have hzw:z_sub ρ w< z:=by
      unfold z_sub
      have hwpos:0< w:=(by norm_num : (0:ℝ)<1/2).trans hw0
      rw [div_lt_iff₀ hwpos]
      have h1:(1-w)*(1-ρ^2*w)≤1-w:=by
        have hh:0≤ρ^2*w:=mul_nonneg (sq_nonneg _) hwpos.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hw1.le) hh]
      have h2:1-w≤ z/4:=by unfold w;linarith [min_le_right (1/4:ℝ) (z/4)]
      have hzHalf : z/4< z*(1/2) := by linarith
      exact h1.trans_lt (h2.trans_lt (hzHalf.trans (mul_lt_mul_of_pos_left hw0 hz)))
    have hcont : ContinuousOn (z_sub ρ) (Icc v w) := by
      unfold z_sub
      exact (by fun_prop : ContinuousOn (fun x:ℝ=>(1-x)*(1-ρ^2*x)) (Icc v w)).div continuousOn_id
        (fun x hx=>ne_of_gt (hv0.trans_le hx.1))
    have hzrange : z∈Icc (z_sub ρ w) (z_sub ρ v) := ⟨hzw.le,hzv.le⟩
    obtain ⟨u,hu,huz⟩:=(intermediate_value_Icc' hvw hcont) hzrange
    exact ⟨u,⟨hv0.trans_le hu.1,hu.2.trans_lt hw1⟩,huz⟩

def betaKernel (d:ℕ) (D z:ℝ) : ℝ := z^(-(1/2:ℝ))/(D+z)^((d:ℝ)/2)
def spherePoissonScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (1-ρ^2)/(D_rho ρ t)^((d:ℝ)/2)
def spherePotentialScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (D_rho ρ t)^(-((d:ℝ)-1)/2)

lemma betaKernel_zero_scale (d:ℕ):
    (∫ z in Ioi (0:ℝ),betaKernel d 1 z)=betaSphereMass d := by
  rw [←betaSub_image (ρ:=0) (by norm_num) (by norm_num),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=0) hv.1.ne').hasDerivWithinAt)
      ((betaSub_strictAnti (ρ:=0) (by norm_num) (by norm_num)).injOn)]
  unfold betaSphereMass
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have h:=mixture_integrand_factorization (d:=(d:ℝ)) (ρ:=0) (t:=0) (by norm_num) (by norm_num) hv.1 hv.2 (by norm_num)
  unfold betaKernel betaSphereDensity
  simp [D_rho] at h
  simp only [smul_eq_mul]
  convert h using 1 <;> ring

lemma betaKernel_scale (d:ℕ) {D:ℝ} (hD:0< D):
    (∫ z in Ioi (0:ℝ),betaKernel d D z) =
      D^(-((d:ℝ)-1)/2)*betaSphereMass d := by
  have himg : (fun y:ℝ=>D*y) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩;exact mul_pos hD hy
    · intro hz;exact ⟨z/D,div_pos hz hD,by field_simp⟩
  have hinj:InjOn (fun y:ℝ=>D*y) (Ioi 0) := fun x hx y hy h=>mul_left_cancel₀ hD.ne' h
  have hderiv (y:ℝ):HasDerivAt (fun x:ℝ=>D*x) D y := by simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul D
  rw [←himg,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy=>(hderiv y).hasDerivWithinAt) hinj,←betaKernel_zero_scale d]
  rw [←MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0:0< y:=hy
  simp only [abs_of_pos hD,smul_eq_mul,betaKernel]
  rw [show D+D*y=D*(1+y) by ring,Real.mul_rpow hD.le hy0.le,Real.mul_rpow hD.le (by linarith)]
  have hpow:D*D^(-(1/2:ℝ))/D^((d:ℝ)/2)=D^(-((d:ℝ)-1)/2):=by
    calc
      _ = D^(1:ℝ)*D^(-(1/2:ℝ))/D^((d:ℝ)/2) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hD,←Real.rpow_sub hD]; congr 1;ring
  rw [←hpow]
  ring

theorem actual_beta_mixture_scalar {d:ℕ} (hd:2≤ d) {ρ t:ℝ}
    (hρ0:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    spherePotentialScalar d ρ t =
      (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*
        (1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t)/betaSphereMass d := by
  have hD:=D_rho_pos hρ0 hρ1 ht
  have h:=betaKernel_scale d hD
  rw [←betaSub_image hρ0 hρ1,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=ρ) hv.1.ne').hasDerivWithinAt)
      (betaSub_strictAnti hρ0 hρ1).injOn] at h
  have hEq : (∫ v in Ioo (0:ℝ) 1,|( -(1-ρ^2*v^2)/v^2 )| • betaKernel d (D_rho ρ t) (z_sub ρ v)) =
      ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*(1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hV:0<1-ρ^2*v:=by nlinarith [show ρ^2<1 by nlinarith,show v<1 from hv.2, mul_nonneg (sq_nonneg ρ) hv.1.le]
    have hf:=mixture_integrand_factorization (d:=(d:ℝ)) hρ0 hρ1 hv.1 hv.2 ht
    simp only [betaKernel,betaSphereDensity,spherePoissonScalar,smul_eq_mul]
    rw [Real.rpow_neg hV.le,←Real.sqrt_eq_rpow]
    convert hf using 1 <;> ring
  rw [hEq] at h
  unfold spherePotentialScalar
  exact (eq_div_iff (betaSphereMass_pos hd).ne').mpr h.symm

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereKelvin -/

@[expose] public section
namespace R248.Actual
open Set Filter
open R248.SphereBetaAlgebra
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def spherePole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ • v.1
def sphereKelvinPole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ⁻¹ • v.1
def sphereKelvinGreen {d:ℕ} (ρ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRadialPower (spherePole ρ v) (2-(d:ℝ)) x-
    ρ^(2-(d:ℝ))*sphereRadialPower (sphereKelvinPole ρ v) (2-(d:ℝ)) x

lemma spherePole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖spherePole ρ v‖=ρ := by simp [spherePole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma sphereKelvinPole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖sphereKelvinPole ρ v‖=ρ⁻¹ := by simp [sphereKelvinPole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma spherePole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠spherePole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,spherePole_norm hρ] at hh
  linarith
lemma sphereKelvinPole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠sphereKelvinPole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,sphereKelvinPole_norm hρ] at hh
  have hlt : 1<ρ⁻¹ := (one_lt_inv₀ hρ).mpr hρ1
  linarith
lemma spherePole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-spherePole ρ v‖^2=D_rho ρ ⟪u.1,v.1⟫_ℝ := by
  rw [norm_sub_sq_real,sphere_unit_norm u,spherePole_norm hρ]
  unfold spherePole D_rho
  rw [real_inner_smul_right]
  ring
lemma sphereKelvinPole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-sphereKelvinPole ρ v‖^2 = D_rho ρ ⟪u.1,v.1⟫_ℝ/ρ^2 := by
  rw [norm_sub_sq_real,sphere_unit_norm u,sphereKelvinPole_norm hρ]
  unfold sphereKelvinPole D_rho
  rw [real_inner_smul_right]
  field_simp [hρ.ne']
  ring
lemma sphereInner_abs_le {d:ℕ} (u v:UnitSphere d):
    |⟪u.1,v.1⟫_ℝ|≤1 := by
  simpa [sphere_unit_norm u,sphere_unit_norm v] using abs_real_inner_le_norm u.1 v.1

lemma sphereKelvin_power_cancel {ρ D p:ℝ} (hρ:0<ρ) (hD:0< D):
    ρ^p*(D/ρ^2)^(p/2)=D^(p/2) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2)=p by ring]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne']
lemma sphereKelvin_derivative_power {ρ D p:ℝ} (hρ:0<ρ) (hD:0< D):
    ρ^p*(D/ρ^2)^(p/2-1)=ρ^2*D^(p/2-1) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2-1)=p-2 by ring,Real.rpow_sub hρ]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne',hρ.ne']
  try ring

lemma sphereKelvinGreen_contDiffAt {d:ℕ} {ρ:ℝ} (v:UnitSphere d) (x:Space d)
    (ha:x≠spherePole ρ v) (hb:x≠sphereKelvinPole ρ v) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereKelvinGreen ρ v) x :=
  (sphereRadialPower_contDiffAt ha _ n).sub (contDiffAt_const.mul (sphereRadialPower_contDiffAt hb _ n))

lemma sphereKelvinGreen_boundary_zero {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    sphereKelvinGreen ρ v u.1=0 := by
  unfold sphereKelvinGreen sphereRadialPower
  rw [spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  rw [sphereKelvin_power_cancel hρ (D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)),sub_self]

lemma sphereRadialPower_partial_inner {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (v:Space d):
    fderiv ℝ (sphereRadialPower a p) x v =
      p*(‖x-a‖^2)^(p/2-1)*⟪x-a,v⟫_ℝ := by
  rw [sphere_fderiv_inner,sphereGradient_radialPower hx,real_inner_smul_left]

lemma sphereKelvinGreen_normal_deriv {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    fderiv ℝ (sphereKelvinGreen ρ v) u.1 u.1 =
      (2-(d:ℝ))*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  unfold sphereKelvinGreen
  have ha:=spherePole_ne hρ hρ1 u v
  have hb:=sphereKelvinPole_ne hρ hρ1 u v
  have h1 := (sphereRadialPower_contDiffAt ha (2-(d:ℝ)) 1).differentiableAt (by norm_num)
  have h2 := (sphereRadialPower_contDiffAt hb (2-(d:ℝ)) 1).differentiableAt (by norm_num)
  change fderiv ℝ (sphereRadialPower (spherePole ρ v) (2-(d:ℝ)) -
    (fun y=>ρ^(2-(d:ℝ))*sphereRadialPower (sphereKelvinPole ρ v) (2-(d:ℝ)) y)) u.1 u.1 = _
  rw [(h1.hasFDerivAt.sub (h2.hasFDerivAt.const_mul (ρ^(2-(d:ℝ))))).fderiv]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner ha,sphereRadialPower_partial_inner hb,
    spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hD:0< D:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
  have hpow:=sphereKelvin_derivative_power (p:=2-(d:ℝ)) hρ hD
  have hA : ⟪u.1-spherePole ρ v,u.1⟫_ℝ=1-ρ*⟪u.1,v.1⟫_ℝ := by
    unfold spherePole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  have hB : ⟪u.1-sphereKelvinPole ρ v,u.1⟫_ℝ=1-ρ⁻¹*⟪u.1,v.1⟫_ℝ := by
    unfold sphereKelvinPole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  rw [hA,hB]
  change (2-(d:ℝ))*D^((2-(d:ℝ))/2-1)*(1-ρ*⟪u.1,v.1⟫_ℝ)-
    ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ)) =
    (2-(d:ℝ))*((1-ρ^2)/D^((d:ℝ)/2))
  rw [show ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ))=
    ((2-(d:ℝ))*(ρ^(2-(d:ℝ))*(D/ρ^2 )^((2-(d:ℝ))/2-1)))*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ) by ring,hpow,
    show (2-(d:ℝ))/2-1= -((d:ℝ)/2) by ring,Real.rpow_neg hD.le]
  field_simp [hρ.ne',(Real.rpow_pos_of_pos hD ((d:ℝ)/2)).ne']
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereFluxIdentity -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

lemma sphereDivergence_cont {d:ℕ} {F:Space d→Space d} (hF:ContDiff ℝ 1 F):
    Continuous (sphereDivergence F) := by
  unfold sphereDivergence
  apply continuous_finsetSum
  intro i hi
  have hc : ContDiff ℝ 1 (fun x=>F x i):= (sphere_coord_proj_contDiff i).comp hF
  unfold spherePartial
  exact (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
lemma spherePartial_contDiff_one {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f) (i:Fin d):
    Continuous (spherePartial f i) := by
  unfold spherePartial
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

def sphereFluxTerm {d:ℕ} (R ε:ℝ) (F:Space d→Space d) (x:Space d):ℝ :=
  sphereCutSlope R ε x * ⟪x,F x⟫_ℝ

lemma sphereFluxTerm_cont {d:ℕ} (R ε:ℝ) {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxTerm R ε F) :=
  (sphereCutSlope_cont R ε).mul (continuous_id.inner hF)

lemma sphereFluxTerm_integrable {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d} (hF:Continuous F):
    Integrable (sphereFluxTerm R ε F) volume :=
  (sphereFluxTerm_cont R ε hF).integrable_of_hasCompactSupport
    (sphereCutSlope_hasCompactSupport R he).mul_right

/-- Actual whole-space smooth cutoff flux identity, proved by differentiating
true coordinate products and applying the verified whole-space derivative integral. -/
theorem sphere_cut_flux_identity {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x,sphereCut R ε x*sphereDivergence F x)= ∫ x,sphereFluxTerm R ε F x := by
  let G (i:Fin d) (x:Space d):ℝ:=sphereCut R ε x*F x i
  have hGc (i:Fin d):ContDiff ℝ 1 (G i) :=
    (sphereCut_contDiff R ε).mul ((sphere_coord_proj_contDiff i).comp hF)
  have hGs (i:Fin d):HasCompactSupport (G i) := (sphereCut_hasCompactSupport R he).mul_right
  have hGi (i:Fin d):Integrable (spherePartial (G i) i) volume :=
    (spherePartial_contDiff_one (hGc i) i).integrable_of_hasCompactSupport ((hGs i).fderiv_apply ℝ (sphereAxis i))
  have hz : (∫ x,∑ i:Fin d,spherePartial (G i) i x)=0 := by
    rw [integral_finsetSum _ (fun i hi=>hGi i)]
    simp_rw [sphere_integral_partial_zero (hGc _) (hGs _)]
    simp
  have hpoint (x:Space d):
      (∑ i:Fin d,spherePartial (G i) i x)=sphereCut R ε x*sphereDivergence F x-sphereFluxTerm R ε F x := by
    unfold G sphereDivergence sphereFluxTerm
    have hp (i:Fin d) : DifferentiableAt ℝ (fun y=>F y i) x:=
      ((sphere_coord_proj_contDiff i).comp hF).differentiable (by norm_num) x
    simp_rw [spherePartial_mul ((sphereCut_contDiff R ε (n:=1)).differentiable (by norm_num) x) (hp _),
      sphereCut_partial he,Finset.sum_add_distrib]
    rw [←Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,PiLp.inner_apply]
    have heq : (∑ i:Fin d,x i*F x i) = ∑ i:Fin d,⟪x i,F x i⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply]
      simp [mul_comm]
    rw [heq]
    ring

  simp_rw [hpoint] at hz
  have hi : Integrable (fun x:Space d=>sphereCut R ε x*sphereDivergence F x) := by
    have heq : (fun x:Space d=>sphereCut R ε x*sphereDivergence F x)=
        ((sphereCut (d:=d) R ε : Space d→ℝ) * sphereDivergence F) := by
      funext x
      exact (Pi.mul_apply _ _ _).symm
    rw [heq]
    exact ((sphereCut_contDiff R ε (n:=1)).continuous.mul (sphereDivergence_cont hF) |>.integrable_of_hasCompactSupport
        (sphereCut_hasCompactSupport R he).mul_right)
  rw [integral_sub hi (sphereFluxTerm_integrable R he hF.continuous)] at hz
  exact sub_eq_zero.mp hz

def sphereFluxAngular {d:ℕ} (F:Space d→Space d) (r:ℝ):ℝ:=
  ∫ u:UnitSphere d,⟪(u:Space d),F (r • (u:Space d))⟫_ℝ ∂sphereSurface d

lemma sphereFluxAngular_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxAngular F) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let G : ℝ×UnitSphere d→ℝ := fun y=>⟪y.2.1,F (y.1 • y.2.1)⟫_ℝ
  have hG:Continuous G := by
    unfold G
    exact (continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1< r) (by linarith : r< r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_flux_polar {d:ℕ} (hd:0< d) (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:Continuous F):
    (∫ x,sphereFluxTerm R ε F x) =
      ∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε) *
        (r^(d-1)*sphereFluxAngular F r) := by
  rw [sphere_polar_integral_radial_first hd (sphereFluxTerm_integrable R he hF)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0:0< r:=hr
  simp only [sphereFluxTerm,sphereCutSlope,sphereCutArg,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,
    sphere_unit_norm,mul_one,real_inner_smul_left]
  simp_rw [←mul_assoc,integral_const_mul]
  unfold sphereFluxAngular
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereFluxLimit -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

def fluxEps (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma fluxEps_pos (n:ℕ):0< fluxEps n:=by unfold fluxEps;positivity
lemma fluxEps_le_one (n:ℕ):fluxEps n≤1:=by
  unfold fluxEps
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma fluxEps_tendsto : Tendsto fluxEps atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have he : fluxEps = (fun n : ℕ => (1:ℝ) / (n+1:ℕ)) := by
    funext n
    simp [fluxEps,Nat.cast_add]
  rw [he]
  exact h

/-- Actual cutoff volume integral converges to the genuine closed-ball integral,
with an integrable compact radial majorant. -/
lemma sphere_cut_volume_limit {d:ℕ} {R:ℝ} (hR:0< R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    Tendsto (fun n:ℕ=>∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) atTop
      (𝓝 (∫ x in closedBall (0:Space d) R,sphereDivergence F x)) := by
  let G:=sphereDivergence F
  let K:=closedBall (0:Space d) (Real.sqrt (R^2+1))
  have hGc:Continuous G:=sphereDivergence_cont hF
  rw [←integral_indicator measurableSet_closedBall]
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator (fun x=>‖G x‖))
  · exact Eventually.of_forall (fun n=>
      ((sphereCut_contDiff R (fluxEps n) (n:=1)).continuous.mul hGc).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈K
    · rw [indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (sphereCut_range R _ x).1]
      exact (mul_le_mul_of_nonneg_right (sphereCut_range R _ x).2 (norm_nonneg _)).trans_eq (one_mul _)
    · have hn : ¬‖x‖≤ Real.sqrt (R^2+1):=fun h=>hx (by simpa [K,mem_closedBall,dist_zero_right] using h)
      have hnorm:Real.sqrt (R^2+1)<‖x‖:=lt_of_not_ge hn
      have hs : R^2+fluxEps n≤‖x‖^2 := by
        have hh:=(sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr hnorm
        rw [Real.sq_sqrt (by positivity)] at hh
        linarith [fluxEps_le_one n]
      rw [sphereCut_zero (fluxEps_pos n) x hs,zero_mul,norm_zero,indicator_of_notMem hx]
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact hGc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · apply Eventually.of_forall
    intro x
    by_cases hx:‖x‖≤ R
    · have h: x∈closedBall (0:Space d) R:=by simpa [mem_closedBall,dist_zero_right]
      rw [indicator_of_mem h]
      simp_rw [sphereCut_one hR (fluxEps_pos _) x hx,one_mul]
      exact tendsto_const_nhds
    · have h:x∉closedBall (0:Space d) R:=by
        intro hm
        exact hx (by simpa [mem_closedBall,dist_zero_right] using hm)
      rw [indicator_of_notMem h]
      have hgap:0<‖x‖^2-R^2:=by
        exact sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg x)).mpr (lt_of_not_ge (show ¬‖x‖≤ R from hx)))
      apply tendsto_const_nhds.congr'
      filter_upwards [fluxEps_tendsto.eventually_lt_const hgap] with n hn
      rw [sphereCut_zero (fluxEps_pos n) x (by linarith),zero_mul]

def fluxRadius (R ε t:ℝ):ℝ := Real.sqrt (R^2+ε*(1-t))
lemma fluxRadius_pos {R ε t:ℝ} (hR:0< R) (he:0<ε) (ht:t∈Icc 0 1):
    0< fluxRadius R ε t := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_sq {R ε t:ℝ} (hR:0< R) (he:0<ε) (ht:t∈Icc 0 1):
    fluxRadius R ε t^2=R^2+ε*(1-t) := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_image {R ε:ℝ} (hR:0< R) (he:0<ε):
    fluxRadius R ε '' Icc (0:ℝ) 1 = Icc R (Real.sqrt (R^2+ε)) := by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hs:=fluxRadius_sq hR he ht
    have hp:=fluxRadius_pos hR he ht
    have hε:=mul_nonneg he.le (sub_nonneg.mpr ht.2)
    have hε' := mul_nonneg he.le ht.1
    constructor
    · exact (sq_le_sq₀ hR.le hp.le).mp (by linarith)
    · apply (sq_le_sq₀ hp.le (Real.sqrt_nonneg _)).mp
      rw [hs,Real.sq_sqrt (by positivity)]
      linarith
  · intro hr
    let t:ℝ:=(R^2+ε-r^2)/ε
    have hr0:=hR.trans_le hr.1
    have hs := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg _)).mpr hr.2
    rw [Real.sq_sqrt (by positivity)] at hs
    have hs2: R^2≤ r^2 := (sq_le_sq₀ hR.le hr0.le).mpr hr.1
    have ht : t∈Icc 0 1 := ⟨div_nonneg (by linarith) he.le,(div_le_one he).mpr (by linarith)⟩
    refine ⟨t,ht,?_⟩
    apply (sq_eq_sq₀ (fluxRadius_pos hR he ht).le hr0.le).mp
    rw [fluxRadius_sq hR he ht]
    unfold t
    field_simp
    ring
lemma fluxRadius_inj {R ε:ℝ} (hR:0< R) (he:0<ε):
    InjOn (fluxRadius R ε) (Icc 0 1) := by
  intro t ht s hs h
  have h1:=fluxRadius_sq hR he ht
  have h2:=fluxRadius_sq hR he hs
  rw [h] at h1
  have heq : ε*(s-t)=0:=by linarith
  exact sub_eq_zero.mp (eq_zero_or_eq_zero_of_mul_eq_zero heq |>.resolve_left he.ne') |>.symm
lemma fluxRadius_deriv {R ε:ℝ} (hR:0< R) (he:0<ε) {t:ℝ} (ht:t∈Icc 0 1):
    HasDerivAt (fluxRadius R ε) (-ε/(2*fluxRadius R ε t)) t := by
  unfold fluxRadius
  have harg := (hasDerivAt_const t (R^2)).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul ε)
  simp only [id_eq,zero_sub,mul_neg,mul_one,zero_add] at harg
  have harg' : HasDerivAt (fun s:ℝ=>R^2+ε*(1-s)) (-ε) t := by
    convert harg using 1
    funext s
    rfl
  convert harg'.sqrt (ne_of_gt (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr ht.2)] : 0< R^2+ε*(1-t))) using 1 <;> ring

lemma sphere_flux_radius_substitution {d:ℕ} {R ε:ℝ} (hR:0< R) (he:0<ε) (F:Space d→Space d):
    (∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)) =
      ∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*
        (fluxRadius R ε t^(d-1)*sphereFluxAngular F (fluxRadius R ε t)) := by
  let f:ℝ→ℝ:=fun r=>(2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)
  have hrest : (∫ r in Ioi (0:ℝ),f r)=∫ r in Icc R (Real.sqrt (R^2+ε)),f r := by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr:r∈Icc R (Real.sqrt (R^2+ε))
    · rw [indicator_of_mem hr,indicator_of_mem (show r∈Ioi 0 from hR.trans_le hr.1)]
    · rw [indicator_of_notMem hr]
      by_cases hr0:0< r
      · rw [indicator_of_mem (show r∈Ioi 0 from hr0)]
        have hn : r< R ∨ Real.sqrt (R^2+ε)< r := by
          simpa only [mem_Icc,not_and_or,not_le] using hr
        rcases hn with h1|h2
        · unfold f
          rw [smoothTransition_deriv_zero_of_gt (by
            rw [lt_div_iff₀ he,one_mul]
            have h: r^2< R^2 := (sq_lt_sq₀ hr0.le hR.le).mpr h1
            linarith),mul_zero,zero_mul]
        · unfold f
          rw [smoothTransition_deriv_zero_of_lt (by
            apply div_neg_of_neg_of_pos _ he
            have h: Real.sqrt (R^2+ε)^2< r^2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hr0.le).mpr h2
            rw [Real.sq_sqrt (by positivity)] at h
            linarith),mul_zero,zero_mul]
      · exact indicator_of_notMem (show r∉Ioi 0 from hr0) _
  change (∫ r in Ioi (0:ℝ),f r)=_
  rw [hrest,←fluxRadius_image hR he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun t ht=>(fluxRadius_deriv hR he ht).hasDerivWithinAt) (fluxRadius_inj hR he)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hr:=fluxRadius_pos hR he ht
  unfold f
  simp only [smul_eq_mul,abs_div,abs_neg,abs_of_pos he,abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hr)]
  rw [fluxRadius_sq hR he ht,show (R^2+ε-(R^2+ε*(1-t)))/ε=t by field_simp;ring]
  field_simp [he.ne',hr.ne'] <;> ring

lemma sphere_flux_angular_limit {d:ℕ} {R:ℝ} (hR:0< R) {F:Space d→Space d}
    (hF:Continuous F) :
    Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
      (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t))) atTop
      (𝓝 (R^(d-1)*sphereFluxAngular F R)) := by
  let G : ℝ→ℝ := fun r=>r^(d-1)*sphereFluxAngular F r
  have hGc:Continuous G:= (continuous_id.pow _).mul (sphereFluxAngular_cont hF)
  have htarget : (∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*G R)=G R := by
    rw [integral_mul_const,setIntegral_congr_set Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) t).hasDerivAt)
      (smoothTransition_deriv_cont.intervalIntegrable 0 1)
    rw [h,Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero,one_mul]
  change Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*G (fluxRadius R (fluxEps n) t)) _ (𝓝 (G R))
  rw [←htarget]
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=R) (b:=Real.sqrt (R^2+1))).exists_bound_of_continuousOn hGc.continuousOn
  have hRmem:R∈Icc R (Real.sqrt (R^2+1)):=⟨le_rfl,by
    apply (sq_le_sq₀ hR.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)];linarith⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖deriv Real.smoothTransition t‖*M)
  · exact Eventually.of_forall (fun n=> (smoothTransition_deriv_cont.mul
      (hGc.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))))).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr := fluxRadius_pos hR (fluxEps_pos n) ht
    have hrSq := fluxRadius_sq hR (fluxEps_pos n) ht
    have hmem:fluxRadius R (fluxEps n) t∈Icc R (Real.sqrt (R^2+1)) := by
      constructor
      · apply (sq_le_sq₀ hR.le hr.le).mp
        rw [hrSq]
        exact le_add_of_nonneg_right (mul_nonneg (fluxEps_pos n).le (sub_nonneg.mpr ht.2))
      · apply (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp
        rw [hrSq,Real.sq_sqrt (by positivity)]
        have h1 : fluxEps n*(1-t)≤1:=mul_le_one₀ (fluxEps_le_one n) (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hmem) (norm_nonneg _)
  · exact (smoothTransition_deriv_cont.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr : Tendsto (fun n:ℕ=>fluxRadius R (fluxEps n) t) atTop (𝓝 R) := by
      unfold fluxRadius
      have hh : Tendsto (fun n:ℕ=>R^2+fluxEps n*(1-t)) atTop (𝓝 (R^2)) := by
        simpa using (tendsto_const_nhds (x:=R^2)).add (fluxEps_tendsto.mul_const (1-t))
      have h := (Real.continuous_sqrt.continuousAt (x:=R^2)).tendsto.comp hh
      simpa [Real.sqrt_sq hR.le,Function.comp_def] using h
    exact tendsto_const_nhds.mul (hGc.continuousAt.tendsto.comp hr)

/-- Actual divergence theorem on a true Euclidean ball, proved from global
compact-support IBP and polar cutoffs. No assumed spherical integration formula. -/
theorem sphere_ball_flux {d:ℕ} (hd:0< d) {R:ℝ} (hR:0< R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x in ball (0:Space d) R,sphereDivergence F x) =
      R^(d-1)*sphereFluxAngular F R := by
  have h1:=sphere_cut_volume_limit hR hF
  have h2:=sphere_flux_angular_limit hR hF.continuous
  have heq (n:ℕ) :
      (∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) =
      ∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
        (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t)) := by
    rw [sphere_cut_flux_identity R (fluxEps_pos n) hF,
      sphere_flux_polar hd R (fluxEps_pos n) hF.continuous,
      sphere_flux_radius_substitution hR (fluxEps_pos n)]
  simp_rw [heq] at h1
  have he:=tendsto_nhds_unique h1 h2
  rw [←he]
  apply setIntegral_congr_set
  letI : Nontrivial (Space d) := by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall (Measure.addHaar_closedBall_eq_addHaar_ball volume _ _).le measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top.ne)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereFluxCenter -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

lemma spherePartial_translate {d:ℕ} {f:Space d→ℝ} {a x:Space d}
    (hf:DifferentiableAt ℝ f (a+x)) (i:Fin d):
    spherePartial (fun y=>f (a+y)) i x=spherePartial f i (a+x) := by
  have h:=hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add a)
  have hh:HasFDerivAt (fun y=>f (a+y)) ((fderiv ℝ f (a+x)).comp (ContinuousLinearMap.id ℝ (Space d))) x:=h
  unfold spherePartial
  rw [hh.fderiv]
  simp

lemma sphereDivergence_translate {d:ℕ} {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a x:Space d):
    sphereDivergence (fun y=>F (a+y)) x=sphereDivergence F (a+x) := by
  unfold sphereDivergence
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_translate (((sphere_coord_proj_contDiff i).comp hF).differentiable (by norm_num) (a+x)) i

lemma sphere_ball_integral_translate {d:ℕ} (a:Space d) (R:ℝ) (f:Space d→ℝ):
    (∫ x in ball (0:Space d) R,f (a+x))= ∫ x in ball a R,f x := by
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  rw [←integral_add_left_eq_self (fun x=> (ball a R).indicator f x) a]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx:a+x∈ball a R ↔ x∈ball (0:Space d) R := by simp [mem_ball,dist_eq_norm]
  change (ball (0:Space d) R).indicator (fun x=>f (a+x)) x=(ball a R).indicator f (a+x)
  by_cases hh:x∈ball (0:Space d) R
  · rw [indicator_of_mem hh,indicator_of_mem (hx.mpr hh)]
  · rw [indicator_of_notMem hh,indicator_of_notMem (fun h=>hh (hx.mp h))]

theorem sphere_ball_flux_center {d:ℕ} (hd:0< d) {R:ℝ} (hR:0< R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a:Space d):
    (∫ x in ball a R,sphereDivergence F x)=
      R^(d-1)*(∫ u:UnitSphere d, ⟪(u:Space d),F (a+R • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_integral_translate a R (sphereDivergence F)]
  have hc : ContDiff ℝ 1 (fun y:Space d=>F (a+y)) := hF.comp (contDiff_const.add contDiff_id)
  have h:=sphere_ball_flux hd hR hc
  simp_rw [sphereDivergence_translate hF a] at h
  exact h

/-- Surface fluxes across two genuine nested balls agree whenever divergence
vanishes in their difference. No geometric integration premise is assumed. -/
theorem sphere_nested_flux {d:ℕ} (hd:0< d) {R δ:ℝ} (hR:0< R) (hδ:0<δ)
    {F:Space d→Space d} (hF:ContDiff ℝ 1 F) (a:Space d)
    (hsub:ball a δ⊆ball (0:Space d) R)
    (hzero:∀ x∈ball (0:Space d) R \ ball a δ,sphereDivergence F x=0) :
    R^(d-1)*sphereFluxAngular F R =
      δ^(d-1)*(∫ u:UnitSphere d,⟪(u:Space d),F (a+δ • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_flux hd hR hF,←sphere_ball_flux_center hd hδ hF a]
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hb:x∈ball a δ
  · rw [indicator_of_mem (hsub hb),indicator_of_mem hb]
  · rw [indicator_of_notMem hb]
    by_cases hB:x∈ball (0:Space d) R
    · rw [indicator_of_mem hB,hzero x ⟨hB,hb⟩]
    · exact indicator_of_notMem hB _

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereGreenField -/

@[expose] public section
namespace R248.Actual
open Finset Filter Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenField {d:ℕ} (h g:Space d→ℝ) (x:Space d):Space d :=
  h x • sphereGradient g x-g x • sphereGradient h x

lemma spherePartial_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤ n) (i:Fin d):ContDiffAt ℝ m (spherePartial f i) x := by
  unfold spherePartial
  exact (hf.fderiv_right hm).clm_apply contDiffAt_const

lemma sphereGradient_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤ n):
    ContDiffAt ℝ m (sphereGradient f) x := by
  unfold sphereGradient
  have hcoords : ContDiffAt ℝ m (fun y:Space d=>fun i:Fin d=>spherePartial f i y) x :=
    contDiffAt_pi.mpr (fun i=>spherePartial_contDiffAt hf hm i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin d=>ℝ)).symm.contDiff.contDiffAt.comp x hcoords

lemma sphereGreenField_contDiffAt {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    ContDiffAt ℝ 1 (sphereGreenField h g) x := by
  unfold sphereGreenField
  exact ((hh.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hg (by norm_num))).sub
    ((hg.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hh (by norm_num)))

theorem sphereGreenField_divergence {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    sphereDivergence (sphereGreenField h g) x =
      h x*sphereLaplacian g x-g x*sphereLaplacian h x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh0:=hh.differentiableAt (by norm_num)
  have hg0:=hg.differentiableAt (by norm_num)
  have hhp: DifferentiableAt ℝ (spherePartial h i) x :=
    (spherePartial_contDiffAt hh (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt (by norm_num)
  have hgp: DifferentiableAt ℝ (spherePartial g i) x :=
    (spherePartial_contDiffAt hg (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt (by norm_num)
  have he:(fun y=>sphereGreenField h g y i)=fun y=>h y*spherePartial g i y-g y*spherePartial h i y := by
    funext y
    rfl
  rw [he]
  have hsub:=spherePartial_sub (f:=fun y=>h y*spherePartial g i y)
    (g:=fun y=>g y*spherePartial h i y) (hh0.mul hgp) (hg0.mul hhp) i
  rw [hsub,spherePartial_mul hh0 hgp,spherePartial_mul hg0 hhp]
  ring

lemma sphereGreenField_flux {d:ℕ} (h g:Space d→ℝ) (x v:Space d):
    ⟪v,sphereGreenField h g x⟫_ℝ=
      h x*fderiv ℝ g x v-g x*fderiv ℝ h x v := by
  unfold sphereGreenField
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    sphere_fderiv_inner,sphere_fderiv_inner]
  rw [real_inner_comm (sphereGradient g x) v,real_inner_comm (sphereGradient h x) v]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereLaplacianLinear -/

@[expose] public section
namespace R248.Actual
open Finset
noncomputable section

lemma spherePartial_contDiff_of_two {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (i:Fin d):
    ContDiff ℝ 1 (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞))).clm_apply contDiff_const
lemma sphereLaplacian_sub {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y-g y) x=sphereLaplacian f x-sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y-g y) i=fun y=>spherePartial f i y-spherePartial g i y :=
    funext (fun y=>spherePartial_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_sub ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x)]
lemma sphereLaplacian_add {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y+g y) x=sphereLaplacian f x+sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y+g y) i=fun y=>spherePartial f i y+spherePartial g i y :=
    funext (fun y=>spherePartial_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_add ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x)]
lemma sphereLaplacian_const_mul {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (c:ℝ) (x:Space d):
    sphereLaplacian (fun y=>c*f y) x=c*sphereLaplacian f x := by
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>c*f y) i=fun y=>c*spherePartial f i y :=
    funext (fun y=>spherePartial_const_mul (hf.differentiable (by norm_num) y) c i)
  rw [he,spherePartial_const_mul ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)]

end
end R248.Actual

end

/-! ## R248.ActualSphereGreenRegular -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenReg {d:ℕ} (ρ δ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRegPower (spherePole ρ v) (2-(d:ℝ)) δ x-
    ρ^(2-(d:ℝ))*sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1) x

lemma sphereGreenReg_contDiff {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d):ContDiff ℝ 2 (sphereGreenReg ρ δ v) := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  exact (sphereRegPower_contDiff _ _ hδ 2).sub
    (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2))

lemma sphereGreenReg_div_free {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d) {x:Space d} (hx:‖x‖<1) (ha:δ≤‖x-spherePole ρ v‖) :
    sphereLaplacian (sphereGreenReg ρ δ v) x=0 := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have hb: (ρ⁻¹-1)/2 < ‖x-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) x
    rw [norm_sub_rev,sphereKelvinPole_norm hρ] at ht
    linarith
  unfold sphereGreenReg
  rw [sphereLaplacian_sub (sphereRegPower_contDiff _ _ hδ 2)
      (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2)),
    sphereLaplacian_const_mul (sphereRegPower_contDiff _ _ hgap 2),
    sphereRegFundamental_harmonic hδ (by linarith),sphereRegFundamental_harmonic hgap hb]
  ring

lemma sphereGreenReg_outer_eq {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d):
    sphereGreenReg ρ δ v =ᶠ[𝓝 u.1] sphereKelvinGreen ρ v := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have ha : δ/2<‖u.1-spherePole ρ v‖ := by
    have ht:=norm_sub_norm_le u.1 (spherePole ρ v)
    rw [sphere_unit_norm u,spherePole_norm hρ] at ht
    linarith
  have hb : (ρ⁻¹-1)/2<‖u.1-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) u.1
    rw [norm_sub_rev,sphere_unit_norm u,sphereKelvinPole_norm hρ] at ht
    linarith
  filter_upwards [sphereRegPower_eq_nhds (2-(d:ℝ)) hδ ha,
    sphereRegPower_eq_nhds (2-(d:ℝ)) hgap hb] with x h1 h2
  simp [sphereGreenReg,sphereKelvinGreen,h1,h2]

lemma sphereGreenReg_outer_flux {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d) (H:Space d→ℝ):
    ⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) u.1⟫_ℝ =
    (2-(d:ℝ))*H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  have he:=sphereGreenReg_outer_eq hρ hρ1 hδ hδ1 u v
  rw [sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq,
    sphereKelvinGreen_boundary_zero hρ hρ1,sphereKelvinGreen_normal_deriv hρ hρ1]
  ring

lemma sphereGreenReg_nested_flux {d:ℕ} (hd:0< d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (hδ1:δ<1-ρ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (2-(d:ℝ))*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v)
        (spherePole ρ v+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  have hG:=sphereGreenReg_contDiff hρ hρ1 hδ v
  have hF:ContDiff ℝ 1 (sphereGreenField H (sphereGreenReg ρ δ v)) :=
    contDiff_iff_contDiffAt.mpr (fun _=>sphereGreenField_contDiffAt hH.contDiffAt hG.contDiffAt)
  have hsub:ball (spherePole ρ v) δ⊆ball (0:Space d) 1 := by
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    rw [mem_ball,dist_zero_right]
    have ht:=norm_add_le (x-spherePole ρ v) (spherePole ρ v)
    rw [sub_add_cancel,spherePole_norm hρ] at ht
    linarith
  have hzero:∀ x∈ball (0:Space d) 1 \ ball (spherePole ρ v) δ,
      sphereDivergence (sphereGreenField H (sphereGreenReg ρ δ v)) x=0 := by
    intro x hx
    rw [sphereGreenField_divergence hH.contDiffAt hG.contDiffAt,hHL x]
    rw [sphereGreenReg_div_free hρ hρ1 hδ v
      (by simpa [mem_ball,dist_zero_right] using hx.1)
      (le_of_not_gt (by simpa [mem_ball,dist_eq_norm] using hx.2))]
    ring
  have h:=sphere_nested_flux hd zero_lt_one hδ hF (spherePole ρ v) hsub hzero
  rw [one_pow,one_mul] at h
  rw [←h]
  unfold sphereFluxAngular
  simp_rw [one_smul,sphereGreenReg_outer_flux hρ hρ1 hδ hδ1]
  simp_rw [mul_assoc,integral_const_mul]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end
