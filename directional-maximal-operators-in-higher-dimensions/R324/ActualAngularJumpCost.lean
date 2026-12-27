module

public import R324.ActualAngularAtomCosts
public import R324.ActualFrameOrlicz
public import R324.FiniteDisjointPath
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! ## R324.ActualWeightedJumpAverage -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma finiteJumpCount_smul (a:Time N→E){c:ℝ}(hc:0<c)(u:ℝ):
    finiteJumpCount (fun i=>c•a i) u=finiteJumpCount a (u/c):=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold FiniteJumpFamily
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  constructor
  · intro h
    exact ⟨h.1,fun p hp=>(div_lt_iff₀ hc).2 (by simpa [mul_comm] using h.2 p hp)⟩
  · intro h
    exact ⟨h.1,fun p hp=>by simpa [mul_comm] using (div_lt_iff₀ hc).1 (h.2 p hp)⟩

/-- Actual varying frame jump budgets are averaged with no loss depending
on the number of frames. The measure is explicitly tilted by its positive
budget and the path scaled reciprocally; the physical average is identical. -/
theorem actual_weighted_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    {r s lam:ℝ}(hr:1≤ r)(hr2:r<2)(hs:0<s)(hrs:1≤ r*s)(hlam:0<lam)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w y/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((H/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1; rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→Time N→E:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hscale:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν':=by
    intro x i
    apply (integrable_withDensity_iff_integrable_smul' hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
    simpa only [hscale] using hi x i
  have hbInt:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hscale]
  have hbJ:∀ᵐ y ∂ν',∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (b (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((H/u)^(2*min 1 s)):=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hJump] with y hj
    intro u hu
    change positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>(H/w y)•a (y,x) i) u:ℝ≥0∞))≤_
    simp_rw [finiteJumpCount_smul _ (div_pos hH (hwpos y))]
    have hh:=hj (u/(H/w y)) (div_pos hu (div_pos hH (hwpos y)))
    have he:w y/(u/(H/w y))=H/u:=by field_simp [(hwpos y).ne',hH.ne',hu.ne'] <;> ring
    simpa only [he] using hh
  have h:=actual_normalized_finite_jump_average μ ν' b hb hbi hr hr2 hs hrs hlam hH hbJ
  simpa only [hbInt] using h
end
end R324

end

/-! ## R324.ActualFramePath -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n N:ℕ}

lemma frameKernel_joint_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω):
    Measurable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_measurable hm).sub
  have h:Measurable (fun p:(O (n+2)×Circle)×Circle=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))):=
    (frame_angular_measurable hm).comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=angleLaw n)).measurable

lemma frameKernel_joint_integrable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n)):
    Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_integrable hΩ).sub
  let F:(O (n+2)×Circle)×Circle→ℂ:=fun p=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))
  have hf:Measurable F:=(frame_angular_measurable hm).comp
    ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  have hMP(w:Circle):MeasurePreserving (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹))
      ((orthoHaar (n+2)).prod circleProb) ((orthoHaar (n+2)).prod circleProb):=
    (MeasurePreserving.id _).prod (⟨measurable_id.mul_const _,map_mul_right_eq_self _ _⟩:
      MeasurePreserving (fun z:Circle=>z*w⁻¹) circleProb circleProb)
  have hI(w:Circle):Integrable (fun p:O (n+2)×Circle=>F (p,w)) ((orthoHaar (n+2)).prod circleProb):=
    ((hMP w).integrable_comp (frame_angular_integrable hΩ).aestronglyMeasurable).mpr (frame_angular_integrable hΩ)
  have hInt:Integrable F (((orthoHaar (n+2)).prod circleProb).prod (angleLaw n)):=by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hI,?_⟩
    have he:∀w:Circle,(∫p:O (n+2)×Circle,‖F (p,w)‖ ∂(orthoHaar (n+2)).prod circleProb)=
        ∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂(orthoHaar (n+2)).prod circleProb:=by
      intro w
      calc
        _=∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂Measure.map (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹)) ((orthoHaar (n+2)).prod circleProb):=
          (integral_map (hMP w).measurable.aemeasurable (frame_angular_measurable hm).norm.aestronglyMeasurable).symm
        _=_:=by rw [(hMP w).map_eq]
    simp_rw [he]
    exact integrable_const _
  exact hInt.integral_prod_left

lemma radialResponse_joint_measurable {f:Vec (n+2)→ℂ}(hm:Measurable f)(ε R:ℝ):
    Measurable (fun p:Vec (n+2)×Vec (n+2)=>radialResponse f p.1 ε R p.2):=by
  have h:Measurable (fun p:(Vec (n+2)×Vec (n+2))×ℝ=>p.2⁻¹ • f (p.1.1-p.2 • p.1.2)):=
    measurable_snd.inv.smul (hm.comp ((measurable_fst.fst).sub (measurable_snd.smul measurable_fst.snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc ε R))).measurable

lemma planarTruncation_joint_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (ε R:ℝ):Measurable (fun p:O (n+2)×Vec (n+2)=>planarTruncation Ω f p.1 ε R p.2):=by
  have hA:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>frameKernelComplex Ω p.1.1 p.2):=
    (frameKernel_joint_measurable hmΩ).comp ((measurable_fst.fst).prodMk measurable_snd)
  have hB:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>radialResponse f p.1.2 ε R (frameDir n p.1.1 p.2)):=
    (radialResponse_joint_measurable hmf ε R).comp ((measurable_fst.snd).prodMk
      (frameDir_measurable.comp ((measurable_fst.fst).prodMk measurable_snd)))
  exact ((hA.mul hB).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma planarTruncation_integrable_frame {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Vec (n+2)){ε R:ℝ}(hε:0<ε)(hR:ε<R):
    Integrable (fun Q=>planarTruncation Ω f Q ε R x) (orthoHaar (n+2)):=by
  let B:O (n+2)×Circle→ℂ:=fun p=>radialResponse f x ε R (frameDir n p.1 p.2)
  have hb:Measurable B:=(radialResponse_measurable hmf x ε R).comp frameDir_measurable
  have hI:Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2*B p)
      ((orthoHaar (n+2)).prod circleProb):=by
    simpa only [mul_comm] using (frameKernel_joint_integrable hmΩ hΩ).bdd_mul_uniform hb.aestronglyMeasurable
      ⟨ε⁻¹*M*(R-ε),fun p=>radialResponse_bound hmf x hε hR hM _⟩
  exact hI.integral_prod_left

def planeAnnulus (K:Circle→ℂ)(g:Vec 2→ℂ)(ε R:ℝ)(x:Vec 2):ℂ:=
  ∫z,K z*radialResponse g x ε R (circleVec 0 z) ∂circleProb

lemma actual_slice_planarTruncation (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(x:Vec 2)(y:Vec n)(ε R:ℝ):
    planarTruncation Ω f Q ε R (frameChart Q (x,y))=
      planeAnnulus (frameKernelComplex Ω Q) (sliceFunction Q f y) ε R x:=by
  unfold planarTruncation planeAnnulus
  simp_rw [actual_slice_radialResponse]

lemma angularTruncation_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(ε R:ℝ):
    Measurable (angularTruncation Ω f ε R):=by
  unfold angularTruncation
  exact (((hmΩ.comp measurable_snd).mul (radialResponse_joint_measurable hmf ε R)).stronglyMeasurable.integral_prod_right' (ν:=sphereLaw n)).measurable

lemma planeAnnulus_measurable {K:Circle→ℂ}{g:Vec 2→ℂ}(hmK:Measurable K)(hmg:Measurable g)(ε R:ℝ):
    Measurable (planeAnnulus K g ε R):=by
  unfold planeAnnulus
  have hb:Measurable (fun p:Vec 2×Circle=>radialResponse g p.1 ε R (circleVec 0 p.2)):=
    (radialResponse_joint_measurable hmg ε R).comp
      (measurable_fst.prodMk ((circleVec_measurable (n:=0)).comp measurable_snd))
  exact (((hmK.comp measurable_snd).mul hb).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable
end
end R324

end

/-! ## R324.ActualScaledRadialInterval -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators Interval
noncomputable section
set_option maxHeartbeats 1700000

/-- Real dilation of the actual signed complex radial Haar integral. -/
theorem weightedRadialIntegral_scale (a:ℝ→ℂ){R u v:ℝ}(hR:0<R)(huv:u≤ v):
    weightedRadialIntegral (fun t=>a (R*t)) u v=weightedRadialIntegral a (R*u) (R*v):=by
  let b:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*a r
  have hB:=intervalIntegral.smul_integral_comp_mul_left b R (a:=u) (b:=v)
  rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left huv hR.le)] at hB
  unfold weightedRadialIntegral
  change (∫t in Ioc u v,(t:ℂ)⁻¹*a (R*t))=∫r in Ioc (R*u) (R*v),b r
  rw [←hB,←integral_smul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro t
  unfold b
  rw [Complex.real_smul,Complex.ofReal_mul,mul_inv_rev]
  have hr:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  symm
  calc
    _=((R:ℂ)*(R:ℂ)⁻¹)*((t:ℂ)⁻¹*a (R*t)):=by ring
    _=_:=by rw [mul_inv_cancel₀ hr,one_mul]

lemma euclideanCircle_to_pi (z:Circle):(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)=circleVec 0 z:=by
  unfold euclideanCircle circleVec e0 e1
  ext i
  fin_cases i <;> simp [Pi.single_apply]

def euclideanPlaneAnnulus (K:Circle→ℂ)(f:Plane→ℂ)(u v:ℝ)(x:Plane):ℂ:=
  weightedRadialIntegral (fun r=>circularConvolution K r f x) u v

/-- Exact source planar annulus, with raw-coordinate versus Euclidean
WithLp representation identified. The radial order of integration is
proved by genuine Bochner Fubini. -/
theorem actual_euclideanPlaneAnnulus_eq {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f)
    {M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u)(huv:u≤ v)(x:Plane):
    euclideanPlaneAnnulus K f u v x=planeAnnulus K (fun y=>f ((WithLp.equiv 2 (Fin 2→ℝ)).symm y))
      u v ((WithLp.equiv 2 (Fin 2→ℝ)) x):=by
  let η:Measure ℝ:=volume.restrict (Ioc u v)
  let F:Circle×ℝ→ℂ:=fun p=>K p.1*((p.2:ℂ)⁻¹*f (x-circularShift p.2 p.1))
  have hmF:Measurable F:=(hmK.comp measurable_fst).mul
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv.mul
      (hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))))
  have hInv:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) η:=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖ ≤ u⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  have hI:Integrable F (circleProb.prod η):=by
    have hP:Integrable (fun p:Circle×ℝ=>K p.1*(p.2:ℂ)⁻¹) (circleProb.prod η):=hK.mul_prod hInv
    have hB:Measurable (fun p:Circle×ℝ=>f (x-circularShift p.2 p.1)):=
      hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact (hP.bdd_mul_uniform hB.aestronglyMeasurable ⟨M,fun p=>hM _⟩).congr (Eventually.of_forall fun p=>by simp [F,mul_assoc,mul_comm,mul_left_comm])
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution planeAnnulus radialResponse
  have hL:(∫r in Ioc u v,(r:ℂ)⁻¹*(∫z,K z*f (x-circularShift r z) ∂circleProb))=∫p,F p ∂circleProb.prod η:=by
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae (Eventually.of_forall _)
    intro r
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    unfold F
    ring
  rw [hL,integral_prod _ hI]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  have hE:((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=x-circularShift r z:=by
    apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
    change (WithLp.equiv 2 (Fin 2→ℝ)) ((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=
      (WithLp.equiv 2 (Fin 2→ℝ)) (x-r•euclideanCircle z)
    rw [Equiv.apply_symm_apply]
    change (WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z=
      (WithLp.equiv 2 (Fin 2→ℝ)) x-r•(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)
    rw [euclideanCircle_to_pi]
  change F (z,r)=K z*(r⁻¹•f ((WithLp.equiv 2 (Fin 2→ℝ)).symm ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z)))
  rw [hE]
  unfold F
  rw [Complex.real_smul,Complex.ofReal_inv]
end
end R324

end

/-! ## R324.ActualLlogLShortVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Arbitrary pointwise finite disjoint real intervals within a true
dyadic shell. The kernel and shift are exactly the source planar
annular operator in Euclidean coordinates. -/
theorem actual_short_euclidean_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,1≤ u i)(hV:∀i∈S,v i≤2)(hUV:∀i∈S,u i≤ v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u i) (((2:ℝ)^j)*v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  let a:ℝ→ℂ:=fun t=>circularConvolution K (R*t) f x
  have hP:Measurable (fun t:ℝ=>(R*t,x)):=(measurable_const.mul measurable_id).prodMk measurable_const
  have ha:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp hP
  have h:=actual_short_radial_disjoint_sum ha S u v hU hV hUV hDis
  have he:∀i∈S,weightedRadialIntegral a (u i) (v i)=euclideanPlaneAnnulus K f (R*u i) (R*v i) x:=fun i hi=>
    weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) (by unfold R;positivity) (hUV i hi)
  have hE:∑i∈S,ENNReal.ofReal (‖weightedRadialIntegral a (u i) (v i)‖^2)=
      ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*u i) (R*v i) x‖^2):=
    Finset.sum_congr rfl (fun i hi=>by rw [he i hi])
  rw [hE] at h
  exact h

/-- All pointwise choices of finite short intervals can be arbitrary
functions of space. No data-dependent interval selection is frozen
before integration; nonnegative extended integrals preserve the bound. -/
theorem actual_LlogL_unit_short_disjoint_variation {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ){I:Type*}(T:Plane→ℤ→Finset I)(u v:Plane→ℤ→I→ℝ)
    (hU:∀x j i,i∈T x j→1≤ u x j i)(hV:∀x j i,i∈T x j→v x j i≤2)
    (hUV:∀x j i,i∈T x j→u x j i≤ v x j i)
    (hDis:∀x j,Set.PairwiseDisjoint (↑(T x j):Set I) (fun i=>Ioc (u x j i) (v x j i))):
    (∫⁻x,∑j∈S,∑i∈T x j,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u x j i) (((2:ℝ)^j)*v x j i) x‖^2))≤
      shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  refine (lintegral_mono fun x=>Finset.sum_le_sum (fun j _=>actual_short_euclidean_shell_bound hmK
    f.continuous.measurable j x (T x j) (u x j) (v x j) (hU x j) (hV x j) (hUV x j) (hDis x j))).trans ?_
  exact actual_LlogL_unit_short_energy hmK hZero hMod S f
end
end R324

end

/-! ## R324.ActualFourierFunctionClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuine Fourier-integrable test-function class. Every field is
checked by actual integrability/continuity, not a theorem premise. -/
structure FourierFunctionClass (f:Plane→ℂ):Prop where
  integrable:Integrable f
  continuous:Continuous f
  bounded:∃M:ℝ,∀x,‖f x‖≤ M
  fourier:Integrable (𝓕 f)

lemma fourierFunction_schwartz (f:SchwartzMap Plane ℂ):FourierFunctionClass f:=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  exact ⟨f.integrable,f.continuous,⟨M,fun x=>by simpa using hM x⟩,schwartz_fourier_integrable f⟩

lemma actual_fourier_add {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x+g x) ξ=𝓕 f ξ+𝓕 g ξ:=by
  simp only [Real.fourier_eq,smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sub {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x-g x) ξ=𝓕 f ξ-𝓕 g ξ:=by
  simp only [Real.fourier_eq,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i∈S,Integrable (f i))(ξ:Plane):
    𝓕 (fun x=>∑i∈S,f i x) ξ=∑i∈S,𝓕 (f i) ξ:=by
  simp only [Real.fourier_eq,smul_sum]
  exact integral_finsetSum S (fun i hi=>(Real.fourierIntegral_convergent_iff ξ).2 (hf i hi))

lemma FourierFunctionClass.sub {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g):
    FourierFunctionClass (fun x=>f x-g x):=by
  obtain ⟨M,hM⟩:=hf.bounded
  obtain ⟨L,hL⟩:=hg.bounded
  refine ⟨hf.integrable.sub hg.integrable,hf.continuous.sub hg.continuous,
    ⟨M+L,fun x=>(norm_sub_le _ _).trans (add_le_add (hM x) (hL x))⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (fun x=>f x-g x) ξ)
  simp_rw [actual_fourier_sub hf.integrable hg.integrable]
  exact hf.fourier.sub hg.fourier

lemma FourierFunctionClass.sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(h:∀i∈S,FourierFunctionClass (f i)):
    FourierFunctionClass (fun x=>∑i∈S,f i x):=by
  let b:I→ℝ:=fun i=>if hi:i∈S then Classical.choose (h i hi).bounded else 0
  have hB:∀i∈S,∀x,‖f i x‖≤ b i:=by intro i hi x;simpa [b,hi] using (Classical.choose_spec (h i hi).bounded x)
  refine ⟨integrable_finsetSum S (fun i hi=>(h i hi).integrable),
    continuous_finsetSum S (fun i hi=>(h i hi).continuous),⟨∑i∈S,b i,fun x=>?_⟩,?_⟩
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi=>hB i hi x))
  · change Integrable (fun ξ=>𝓕 (fun x=>∑i∈S,f i x) ξ)
    simp_rw [actual_fourier_sum S f (fun i hi=>(h i hi).integrable)]
    exact integrable_finsetSum S (fun i hi=>(h i hi).fourier)

lemma FourierFunctionClass.shift {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (shiftConvolution ν w z f):=by
  obtain ⟨M,hM⟩:=hf.bounded
  refine ⟨shiftConvolution_integrable ν hmw hw hmz hf.continuous.measurable hf.integrable,
    shiftConvolution_continuous ν hw hmz hf.continuous hM,
    ⟨_,shiftConvolution_bound ν w z f hw hmz hf.continuous.measurable hM⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (shiftConvolution ν w z f) ξ)
  simp_rw [actual_shiftConvolution_fourier ν hmw hw hmz hf.continuous.measurable hf.integrable]
  exact hf.fourier.bdd_mul_uniform (shiftMultiplier_measurable ν hmw hmz).aestronglyMeasurable ⟨_,shiftMultiplier_bound ν⟩
lemma FourierFunctionClass.heat (v:ℝ≥0){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact hf.shift (planeGaussian v) measurable_const (integrable_const _) measurable_id

local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma FourierFunctionClass.annulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (dyadicAnnulusOperator K j f):=
  hf.shift annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK) (annulusShift_measurable _)

lemma fourierFunction_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖f x‖^2):=by
  obtain ⟨M,hM⟩:=hf.bounded
  simpa only [pow_two] using hf.integrable.norm.bdd_mul_uniform hf.integrable.norm.aestronglyMeasurable
    ⟨M,fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM x⟩
lemma fourierFunction_fourier_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖𝓕 f x‖^2):=by
  simpa only [pow_two] using hf.fourier.norm.bdd_mul_uniform hf.fourier.norm.aestronglyMeasurable
    ⟨∫x,‖f x‖,fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
lemma fourierFunction_parseval {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2))=∫⁻ξ,ENNReal.ofReal (‖𝓕 f ξ‖^2):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (fourierFunction_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal (fourierFunction_fourier_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _)]
  exact congrArg ENNReal.ofReal (actual_fourier_parseval_L2 hf.integrable hf.fourier hf.continuous hf.bounded).symm

end
end R324

end

/-! ## R324.ActualGaussianDyadicSymbol -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def heatScale (j:ℤ):ℝ≥0:=((2:ℝ≥0)^j)^2
lemma heatScale_pos (j:ℤ):0<heatScale j:=by unfold heatScale;positivity
lemma heatScale_mono:Monotone heatScale:=by
  intro i j hij
  unfold heatScale
  exact pow_le_pow_left' (zpow_le_zpow_right₀ (by norm_num) hij) 2

def frequencySize (j:ℤ)(ξ:Plane):ℝ:=(2:ℝ)^j*(2*π*‖ξ‖)
def heatPhi (j:ℤ)(ξ:Plane):ℝ:=Real.exp (-(frequencySize j ξ)^2/2)
def heatPhiDiff (j:ℤ)(ξ:Plane):ℝ:=heatPhi j ξ-heatPhi (j+1) ξ

lemma heatPhi_eq_multiplier (j:ℤ)(ξ:Plane):gaussianMultiplier (heatScale j) ξ=(heatPhi j ξ:ℂ):=by
  rw [actual_gaussianMultiplier]
  unfold heatPhi frequencySize heatScale
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  push_cast
  ring
lemma frequencySize_succ (j:ℤ)(ξ:Plane):frequencySize (j+1) ξ=2*frequencySize j ξ:=by
  unfold frequencySize
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  ring
lemma frequencySize_nonneg (j:ℤ)(ξ:Plane):0≤ frequencySize j ξ:=by unfold frequencySize;positivity
lemma heatPhi_pos (j:ℤ)(ξ:Plane):0<heatPhi j ξ:=Real.exp_pos _
lemma heatPhi_le_one (j:ℤ)(ξ:Plane):heatPhi j ξ≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
lemma heatPhiDiff_nonneg (j:ℤ)(ξ:Plane):0≤ heatPhiDiff j ξ:=by
  unfold heatPhiDiff heatPhi
  rw [frequencySize_succ,sub_nonneg]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (frequencySize j ξ)]
lemma heatPhiDiff_le_left (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤ heatPhi j ξ:=sub_le_self _ (heatPhi_pos _ _).le

lemma one_sub_heatPhi_low (j:ℤ)(ξ:Plane):1-heatPhi j ξ≤(frequencySize j ξ)^2/2:=by
  unfold heatPhi
  have h:=Real.add_one_le_exp (-(frequencySize j ξ)^2/2)
  linarith
lemma heatPhi_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhi j ξ≤2/(frequencySize j ξ)^2:=by
  let t:=frequencySize j ξ
  have ht:0<t:=by unfold t frequencySize;positivity
  have hE:t^2/2≤ Real.exp (t^2/2):=by linarith [Real.add_one_le_exp (t^2/2)]
  unfold heatPhi
  change Real.exp (-(t^2)/2)≤2/t^2
  rw [show -(t^2)/2=-(t^2/2) by ring,Real.exp_neg]
  exact (inv_anti₀ (by positivity:0<t^2/2) hE).trans_eq (by field_simp <;> ring)
lemma heatPhiDiff_low (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤2*(frequencySize j ξ)^2:=by
  unfold heatPhiDiff
  refine (sub_le_sub_right (heatPhi_le_one _ _) _).trans ?_
  have h:=one_sub_heatPhi_low (j+1) ξ
  rw [frequencySize_succ] at h
  exact h.trans_eq (by ring)
lemma heatPhiDiff_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhiDiff j ξ≤2/(frequencySize j ξ)^2:=
  (heatPhiDiff_le_left j ξ).trans (heatPhi_high j hξ)

def dyadicDistance (j c:ℤ):ℕ:=(j-c).natAbs
lemma frequencySize_from_center (j c:ℤ)(ξ:Plane):
    frequencySize j ξ=(2:ℝ)^(j-c)*frequencySize c ξ:=by
  unfold frequencySize
  rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0)]
  field_simp
  <;> ring
lemma distance_low {j c:ℤ}(h:j ≤ c):dyadicDistance j c=(c-j).toNat:=by unfold dyadicDistance;omega
lemma distance_high {j c:ℤ}(h:c ≤ j):dyadicDistance j c=(j-c).toNat:=by unfold dyadicDistance;omega

/-- Localized Gaussian frequency difference, with an exact dyadic
two-sided geometric majorant about the frequency center. -/
theorem heatPhiDiff_geometric {c:ℤ}{ξ:Plane}(hξ:0 < ‖ξ‖)
    (hC:1≤ frequencySize c ξ∧frequencySize c ξ<2)(j:ℤ):
    heatPhiDiff j ξ≤8*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  by_cases hj:j ≤ c
  · let l:=dyadicDistance j c
    have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
    have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
      rw [hE]
      exact (mul_le_mul_of_nonneg_left hC.2.le (by positivity)).trans_eq (mul_comm _ _)
    refine (heatPhiDiff_low j ξ).trans ?_
    have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
    calc
      _≤2*(2*((2:ℝ)⁻¹)^l)^2:=mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
  · have hj':c ≤ j:=le_of_lt (lt_of_not_ge hj)
    let l:=dyadicDistance j c
    have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj',Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
    have hLo:(2:ℝ)^l≤ frequencySize j ξ:=by
      rw [hE]
      exact le_mul_of_one_le_right (by positivity) hC.1
    refine (heatPhiDiff_high j hξ).trans ?_
    calc
      _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
      _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
      _≤_:=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
end
end R324

end

/-! ## R324.ActualOffsetGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1700000

lemma dyadicDistance_signed_bounds (j c:ℤ):
    -(dyadicDistance j c:ℤ)≤ j-c ∧ j-c≤(dyadicDistance j c:ℤ):=by unfold dyadicDistance;omega
lemma dyadic_signed_le_distance (j c:ℤ):(2:ℝ)^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  rw [←zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).2
lemma dyadic_signed_ge_distance (j c:ℤ):((2:ℝ)^dyadicDistance j c)⁻¹≤(2:ℝ)^(j-c):=by
  rw [←zpow_natCast,←zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).1

def qReal:ℝ:=(2:ℝ)^(-1/3:ℝ)
lemma qReal_pos:0<qReal:=by unfold qReal;positivity
lemma qReal_le_one:qReal≤1:=by
  unfold qReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma qReal_ge_half:(1/2:ℝ)≤ qReal:=by
  unfold qReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/3:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma qReal_signed_le_distance (j c:ℤ):qReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ qReal_pos qReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:qReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) qReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr qReal_pos.le) hq _)

def offsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((3*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h)

lemma offsetFactor_nonneg (m:ℕ)(h:ℤ):0≤ offsetFactor m h:=bot_le

theorem offsetFactor_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+(1-annularHighRatio)⁻¹:=by
  have h:=dyadic_middle_budget (offsetFactor m) S 0 (3*m) 1 annularHighRatio
  simp only [mul_one,one_mul] at h
  apply h
  · intro j hj
    unfold offsetFactor
    rw [if_pos hj]
    have hN:((0-j-1).toNat:ℤ)= -j-1:=by
      have hh:=Int.toNat_of_nonneg (show 0 ≤ 0-j-1 by omega)
      omega
    have hh:(2:ℝ)^j≤((2:ℝ)⁻¹)^((0-j-1).toNat):=by
      rw [inv_pow,←zpow_natCast,←zpow_neg,hN]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hE:=ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hE
  · intro j hj hj'
    have hh:j < ((3*m:ℕ):ℤ):=by omega
    rw [offsetFactor,if_neg (not_lt_of_ge hj),if_pos hh]
  · intro j hj
    have h0:0 ≤ j:=by omega
    have hj':((3*m:ℕ):ℤ) ≤ j:=by omega
    unfold offsetFactor
    rw [if_neg (not_lt_of_ge h0),if_neg (not_lt_of_ge hj')]
    let l:ℕ:=(j-0-((3*m:ℕ):ℤ)).toNat
    have hl:(l:ℤ)=j-(3*m:ℕ):=by
      unfold l
      have hh:=Int.toNat_of_nonneg (show 0 ≤ j-0-((3*m:ℕ):ℤ) by omega)
      omega
    have he:j=(3*m:ℕ)+(l:ℤ):=by omega
    rw [he,zpow_add₀ qReal_pos.ne',zpow_natCast,zpow_natCast,ENNReal.ofReal_mul (pow_nonneg qReal_pos.le _),
      ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_pow qReal_pos.le,←mul_assoc]
    rw [show (((3*m:ℕ):ℤ)+(l:ℤ)-0-((3*m:ℕ):ℤ)).toNat=l by omega]
    change (2:ℝ≥0∞)^m*annularHighRatio^(3*m)*annularHighRatio^l≤ annularHighRatio^l
    rw [annular_ratio_cancel,one_mul]
end
end R324

end

/-! ## R324.ActualOffsetLocalization -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma low_envelope_offset_case {h j k:ℤ}(hh:h < 0)(hj:j < k):
    ((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(k-j-1).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hL:((2:ℝ)⁻¹)^l=2*(2:ℝ)^h*(2:ℝ)^(j-(k+h)):=by
    rw [inv_pow,←zpow_natCast,←zpow_neg,hl]
    have he:-(k-j-1)=1+h+(j-(k+h)):=by omega
    rw [he,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  have hm:((2:ℝ)⁻¹)^l≤2*(2:ℝ)^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (dyadic_signed_le_distance j (k+h)) (by positivity)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma low_envelope_offset_other {h j k:ℤ}(hh:h < 0)(hj:k ≤ j):
    1≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h+(d:ℤ)≥0:=by unfold d dyadicDistance;omega
  have hR:1≤(2:ℝ)^h*(2:ℝ)^d:=by
    rw [←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) hd
  have hm:1≤2*(2:ℝ)^h*(2:ℝ)^d:=by nlinarith only [mul_le_mul_of_nonneg_left hR (by norm_num:0≤(2:ℝ))]
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    annularHighRatio^((j-k).toNat)≤ ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:qReal^l=qReal^h*qReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ qReal_pos.ne',hl]
    congr 1
    omega
  have hm:qReal^l≤ qReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (qReal_signed_le_distance j (k+h)) (zpow_nonneg qReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:qReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using qReal_ge_half) _
  have hR:1≤ qReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤ A)
    (hL:∀j,j < k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*annularHighRatio^((j-k).toNat)):
    a j≤2*A*offsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [offsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_right (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_right (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [offsetFactor,if_neg hNeg]
    by_cases hm:h < ((3*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_right (high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324

end

/-! ## R324.ActualLocalizedAnnularSymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def localizedAnnularSymbol (K:Circle→ℂ)(j h:ℤ)(ξ:Plane):ℂ:=
  actualAnnularSymbol K ((2:ℝ)^j) ξ*(heatPhiDiff (j-h) ξ:ℂ)

theorem actual_localized_annular_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A){ξ:Plane}(hξ:0<‖ξ‖){k:ℤ}
    (hC:1≤ frequencySize k ξ∧frequencySize k ξ<2)(j h:ℤ):
    ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤16*A*offsetFactor m h*((2:ℝ≥0∞)⁻¹)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hEnv:=dyadic_envelope_transport (fun j=>ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖) A m k h j
    (fun j=>(annularSymbol_uniform hmK hK hξ).trans hLA)
    (fun j hj=>(annularSymbol_relative_low hmK hK hZero hξ hC.2 hj).trans (mul_le_mul_left hLA _))
    (fun j hj=>(annularSymbol_relative_high hmK hK hξ hC.1 hj).trans (mul_le_mul_left hAtom _))
  have hD:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;ring_nf
  have hDiff:=ENNReal.ofReal_le_ofReal (heatPhiDiff_geometric hξ hC (j-h))
  rw [hD,ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hDiff
  unfold localizedAnnularSymbol
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),ENNReal.ofReal_mul (norm_nonneg _)]
  refine (mul_le_mul' hEnv hDiff).trans_eq ?_
  rw [two_mul d,pow_add,←ENNReal.inv_pow]
  have hCancel:(2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹=1:=
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc
    _=16*A*offsetFactor m h*((2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹)*((2:ℝ≥0∞)^d)⁻¹:=by ring
    _=_:=by rw [hCancel,mul_one,ENNReal.inv_pow]

lemma localizedAnnularSymbol_zero {K:Circle→ℂ}(j h:ℤ):localizedAnnularSymbol K j h 0=0:=by
  unfold localizedAnnularSymbol heatPhiDiff heatPhi frequencySize
  simp
end
end R324

end

/-! ## R324.ActualCenteredGeometricBudget -/

@[expose] public section
namespace R324
open Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
def halfGeom:ℝ≥0∞:=(2:ℝ≥0∞)⁻¹
lemma halfGeom_le_one:halfGeom≤1:=by unfold halfGeom;norm_num
lemma halfGeom_sum:(1-halfGeom)⁻¹=2:=by unfold halfGeom;norm_num
lemma halfGeom_pow_le {m n:ℕ}(h:m ≤ n):halfGeom^n≤ halfGeom^m:=
  pow_le_pow_right_of_le_one' halfGeom_le_one h

theorem centered_geometric_sum (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c:ℤ)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S,a j≤4*B:=by
  have hh:=dyadic_two_tail_sum a S c B B halfGeom
    (fun j hj=>by
      refine (ha j).trans (mul_le_mul_right ?_ _)
      rw [distance_low hj.le]
      exact halfGeom_pow_le (by omega))
    (fun j hj=>by simpa [distance_high hj] using ha j)
  exact hh.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_right (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:c ≤ k)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>k ≤ j),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_high_sum a S k (B*halfGeom^dyadicDistance k c) halfGeom (fun j hj=>by
    refine (ha j).trans_eq ?_
    rw [distance_high hk,distance_high (hk.trans hj),show (j-c).toNat=(k-c).toNat+(j-k).toNat by omega,pow_add,mul_assoc])
  have he:S.filter (fun j=>k ≤ j)=S.filter (fun j=>¬j < k):=by ext j;simp
  rw [he]
  exact h.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_left (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:k ≤ c)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>j < k),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_low_sum a S k (B*halfGeom^dyadicDistance k c) (fun j hj=>by
    refine (ha j).trans ?_
    rw [distance_low hk,distance_low (hj.le.trans hk),show (c-j).toNat=(c-k).toNat+(k-j-1).toNat+1 by omega,pow_add,pow_add,mul_assoc]
    have hh:halfGeom^((c-k).toNat+(k-j-1).toNat)*halfGeom^1≤ halfGeom^((c-k).toNat+(k-j-1).toNat):=mul_le_of_le_one_right' (by simpa using halfGeom_le_one)
    rw [pow_add] at hh
    exact (show B*(halfGeom^((c-k).toNat)*(halfGeom^((k-j-1).toNat)*halfGeom^1))≤ B*halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat) by
      calc
        _=B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)*halfGeom^1):=by ring
        _≤ B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)):=mul_le_mul_right hh B
        _=_:=by ring))
  exact h.trans_eq (by ring)

/-- Cumulative frequency split, with arbitrary holes in the finite scale
set. Each boundary error decays around its true frequency center. -/
theorem centered_geometric_boundary (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c k:ℤ)(S:Finset ℤ)
    (p q:ℝ≥0∞)(hp:p≤1)(hq:q≤1)
    (hPL:k ≤ c→p≤2*halfGeom^(2*dyadicDistance k c))
    (hQR:c ≤ k→q≤2*halfGeom^(2*dyadicDistance k c))
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    p*(∑j∈S.filter (fun j=>k ≤ j),a j)+q*(∑j∈S.filter (fun j=>j < k),a j)≤
      10*B*halfGeom^dyadicDistance k c:=by
  let d:=dyadicDistance k c
  have hPow:halfGeom^(2*d)≤ halfGeom^d:=halfGeom_pow_le (by omega)
  have hG:=centered_geometric_sum a B c S ha
  have hL:(∑j∈S.filter (fun j=>j < k),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  have hR:(∑j∈S.filter (fun j=>k ≤ j),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  by_cases hk:k ≤ c
  · have hL2:=centered_geometric_left a B hk S ha
    calc
      _≤(2*halfGeom^(2*d))*(4*B)+1*(2*B*halfGeom^d):=add_le_add (mul_le_mul' (hPL hk) hR) (mul_le_mul' hq hL2)
      _≤(2*halfGeom^d)*(4*B)+1*(2*B*halfGeom^d):=add_le_add_left (mul_le_mul_left (mul_le_mul_right hPow _) _) _
      _=_:=by ring
  · have hk':c ≤ k:=le_of_lt (lt_of_not_ge hk)
    have hR2:=centered_geometric_right a B hk' S ha
    calc
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^(2*d))*(4*B):=add_le_add (mul_le_mul' hp hR2) (mul_le_mul' (hQR hk') hL)
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^d)*(4*B):=add_le_add_right (mul_le_mul_left (mul_le_mul_right hPow _) _) _
      _=_:=by ring
end
end R324

end

/-! ## R324.ActualHeatBoundarySymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma heatPhi_left_geometric {c:ℤ}{ξ:Plane}(hC:frequencySize c ξ<2){j:ℤ}(hj:j ≤ c):
    1-heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
  have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
    rw [hE]
    exact (mul_le_mul_of_nonneg_left hC.le (by positivity)).trans_eq (mul_comm _ _)
  refine (one_sub_heatPhi_low j ξ).trans ?_
  have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
  calc
    _≤(2*((2:ℝ)⁻¹)^l)^2/2:=div_le_div_of_nonneg_right hh (by norm_num)
    _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
lemma heatPhi_right_geometric {c:ℤ}{ξ:Plane}(hξ:0<‖ξ‖)(hC:1≤ frequencySize c ξ){j:ℤ}(hj:c ≤ j):
    heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
  have hLo:(2:ℝ)^l≤ frequencySize j ξ:=by
    rw [hE]
    exact le_mul_of_one_le_right (by positivity) hC
  refine (heatPhi_high j hξ).trans ?_
  calc
    _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
    _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
def localizedTotalSymbol (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S,localizedAnnularSymbol K j h ξ
def localizedTailSymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnularSymbol K j h ξ
def localizedBoundarySymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  localizedTailSymbol K S h l ξ-(heatPhi (l-h) ξ:ℂ)*localizedTotalSymbol K S h ξ

lemma localizedBoundarySymbol_bound (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤
      ENNReal.ofReal (1-heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>l ≤ j),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)+
      ENNReal.ofReal (heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>j < l),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖):=by
  let p:=heatPhi (l-h) ξ
  let T:=localizedTailSymbol K S h l ξ
  let L:=∑j∈S.filter (fun j=>j < l),localizedAnnularSymbol K j h ξ
  have he:T+L=localizedTotalSymbol K S h ξ:=by
    unfold T L localizedTailSymbol localizedTotalSymbol
    have hEq:S.filter (fun j=>l ≤ j)=S.filter (fun j=>¬j < l):=by ext j;simp
    rw [hEq,add_comm,Finset.sum_filter_add_sum_filter_not]
  have hE:localizedBoundarySymbol K S h l ξ=((1:ℂ)-(p:ℂ))*T-(p:ℂ)*L:=by
    unfold localizedBoundarySymbol
    change T-(p:ℂ)*localizedTotalSymbol K S h ξ=_
    rw [←he]
    ring
  rw [hE]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)),abs_of_pos (heatPhi_pos _ _),
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)) (norm_nonneg _))
      (mul_nonneg (heatPhi_pos _ _).le (norm_nonneg _)),
    ENNReal.ofReal_mul (sub_nonneg.mpr (heatPhi_le_one _ _)),ENNReal.ofReal_mul (heatPhi_pos _ _).le]
  apply add_le_add
  · apply mul_le_mul_right
    unfold T localizedTailSymbol
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))
  · apply mul_le_mul_right
    unfold L
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))

theorem actual_localized_boundary_geometric (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane){c:ℤ}(hξ:0<‖ξ‖)
    (hC:1≤ frequencySize c ξ∧frequencySize c ξ<2)(B:ℝ≥0∞)
    (hB:∀j,ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤ B*halfGeom^dyadicDistance j (c+h)):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤10*B*halfGeom^dyadicDistance l (c+h):=by
  refine (localizedBoundarySymbol_bound K S h l ξ).trans ?_
  apply centered_geometric_boundary _ B (c+h) l S _ _
  · exact ENNReal.ofReal_le_one.mpr (by linarith [(heatPhi_pos (l-h) ξ).le])
  · exact ENNReal.ofReal_le_one.mpr (heatPhi_le_one _ _)
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_left_geometric hC.2 (show l-h ≤ c by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_right_geometric hξ hC.1 (show c ≤ l-h by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · exact hB
end
end R324

end

/-! ## R324.ActualOffsetSymbolBudgets -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_localized_total_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedTotalSymbol K S h ξ‖≤64*A*offsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedTotalSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  unfold localizedTotalSymbol
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hh:=centered_geometric_sum (fun j=>ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)
    (16*A*offsetFactor m h) (k+h) S (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
  exact hh.trans_eq (by ring)

theorem actual_localized_boundary_squared_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(320*A*offsetFactor m h)^2:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedBoundarySymbol,localizedTotalSymbol,localizedTailSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let B:=16*A*offsetFactor m h
  have hP:∀l,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(10*B)^2*halfGeom^dyadicDistance l (k+h):=by
    intro l
    have hh:=actual_localized_boundary_geometric K S h l ξ hξp hC B
      (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
    have h2:=pow_le_pow_left' hh 2
    rw [←ENNReal.ofReal_pow (norm_nonneg _),mul_pow,←pow_mul,mul_comm (dyadicDistance l (k+h)) 2] at h2
    exact h2.trans (mul_le_mul_right (halfGeom_pow_le (by omega)) _)
  have hh:=centered_geometric_sum _ ((10*B)^2) (k+h) L hP
  exact hh.trans_eq (by unfold B;ring)
end
end R324

end

/-! ## R324.ActualLocalizedAnnulusOperators -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def heatDifference (j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  heatConvolution (heatScale j) f x-heatConvolution (heatScale (j+1)) f x
def localizedAnnulusOperator (K:Circle→ℂ)(j h:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnulusOperator K j (heatDifference (j-h) f)
def localizedTotalOperator (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,localizedAnnulusOperator K j h f x
def localizedTailOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnulusOperator K j h f x
def localizedBoundaryOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  localizedTailOperator K S h l f x-heatConvolution (heatScale (l-h)) (localizedTotalOperator K S h f) x

lemma FourierFunctionClass.heatDifference (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatDifference j f):=(hf.heat _).sub (hf.heat _)
lemma FourierFunctionClass.localizedAnnulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedAnnulusOperator K j h f):=
  (hf.heatDifference (j-h)).annulus hmK hK j
lemma FourierFunctionClass.localizedTotal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTotalOperator K S h f):=
  FourierFunctionClass.sum S _ (fun j _=>hf.localizedAnnulus hmK hK j h)
lemma FourierFunctionClass.localizedTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTailOperator K S h l f):=
  hf.localizedTotal hmK hK (S.filter (fun j=>l ≤ j)) h
lemma FourierFunctionClass.localizedBoundary {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedBoundaryOperator K S h l f):=
  (hf.localizedTail hmK hK S h l).sub ((hf.localizedTotal hmK hK S h).heat (heatScale (l-h)))

lemma actual_heatDifference_fourier (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (heatDifference j f) ξ=(heatPhiDiff j ξ:ℂ)*𝓕 f ξ:=by
  unfold heatDifference
  rw [actual_fourier_sub (hf.heat _).integrable (hf.heat _).integrable]
  simp_rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier (planeGaussian _) measurable_const (integrable_const _) measurable_id hf.continuous.measurable hf.integrable]
  change gaussianMultiplier (heatScale j) ξ*𝓕 f ξ-gaussianMultiplier (heatScale (j+1)) ξ*𝓕 f ξ=_
  rw [heatPhi_eq_multiplier,heatPhi_eq_multiplier]
  unfold heatPhiDiff
  push_cast
  ring
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma actual_localizedAnnulus_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedAnnulusOperator K j h f) ξ=localizedAnnularSymbol K j h ξ*𝓕 f ξ:=by
  unfold localizedAnnulusOperator dyadicAnnulusOperator
  rw [actual_shiftConvolution_fourier annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
    (annulusShift_measurable _) (hf.heatDifference _).continuous.measurable (hf.heatDifference _).integrable,actual_heatDifference_fourier _ hf]
  unfold localizedAnnularSymbol actualAnnularSymbol;ring

lemma actual_localizedTotal_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTotalOperator K S h f) ξ=localizedTotalSymbol K S h ξ*𝓕 f ξ:=by
  unfold localizedTotalOperator localizedTotalSymbol
  rw [actual_fourier_sum S _ (fun j _=>(hf.localizedAnnulus hmK hK j h).integrable)]
  simp_rw [actual_localizedAnnulus_fourier hmK hK _ h hf ξ]
  rw [Finset.sum_mul]
lemma actual_localizedTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTailOperator K S h l f) ξ=localizedTailSymbol K S h l ξ*𝓕 f ξ:=
  actual_localizedTotal_fourier hmK hK (S.filter (fun j=>l ≤ j)) h hf ξ
lemma actual_localizedBoundary_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedBoundaryOperator K S h l f) ξ=localizedBoundarySymbol K S h l ξ*𝓕 f ξ:=by
  unfold localizedBoundaryOperator
  rw [actual_fourier_sub (hf.localizedTail hmK hK S h l).integrable ((hf.localizedTotal hmK hK S h).heat _).integrable,
    actual_localizedTail_fourier hmK hK S h l hf ξ]
  rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier _ measurable_const (integrable_const _) measurable_id
    (hf.localizedTotal hmK hK S h).continuous.measurable (hf.localizedTotal hmK hK S h).integrable,
    actual_localizedTotal_fourier hmK hK S h hf ξ]
  change localizedTailSymbol K S h l ξ*𝓕 f ξ-gaussianMultiplier (heatScale (l-h)) ξ*(localizedTotalSymbol K S h ξ*𝓕 f ξ)=_
  rw [heatPhi_eq_multiplier]
  unfold localizedBoundarySymbol
  ring
end
end R324

end

/-! ## R324.ActualLocalizedL2Budgets -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem actual_localized_total_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖localizedTotalOperator K S h f x‖^2))≤
      (64*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  rw [fourierFunction_parseval (hf.localizedTotal hmK hK S h),fourierFunction_parseval hf]
  simp_rw [actual_localizedTotal_fourier hmK hK S h hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  rw [←mul_pow,←mul_pow]
  change ENNReal.ofReal (‖localizedTotalSymbol K S h ξ‖^2)*F ξ≤(64*A*offsetFactor m h)^2*F ξ
  apply mul_le_mul_left
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact pow_le_pow_left' (actual_localized_total_symbol_bound hmK hK hZero m A hLA hAtom S h ξ) 2

theorem actual_localized_boundary_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    ∑l∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2)≤
      (320*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hP:∀l,(∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2):=
    fun l=>fourierFunction_parseval (hf.localizedBoundary hmK hK S h l)
  simp_rw [hP]
  have hm:∀l,Measurable (fun ξ=>ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2)):=fun l=>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hf.localizedBoundary hmK hK S h l).integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_finsetSum L (fun l _=>hm l),fourierFunction_parseval hf]
  simp_rw [actual_localizedBoundary_fourier hmK hK S h _ hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  change (∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)*F ξ)≤_
  rw [←Finset.sum_mul]
  rw [←mul_pow,←mul_pow]
  exact mul_le_mul_left (actual_localized_boundary_squared_sum hmK hK hZero m A hLA hAtom S L h ξ) _
end
end R324

end

/-! ## R324.ActualLocalizedJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_positive (m:ℕ)(h:ℤ):0<offsetFactor m h:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_pos.mpr (by positivity)
  · exact zero_lt_one
  · exact pos_iff_ne_zero.mpr (mul_ne_zero (by positivity) (ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos qReal_pos _))))
lemma offsetFactor_finite (m:ℕ)(h:ℤ):offsetFactor m h≠⊤:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top

def offsetCost (m:ℕ)(A:ℝ)(h:ℤ):ℝ:=A*(offsetFactor m h).toReal
lemma offsetCost_pos (m:ℕ){A:ℝ}(hA:0<A)(h:ℤ):0<offsetCost m A h:=
  mul_pos hA (ENNReal.toReal_pos (ne_of_gt (offsetFactor_positive _ _)) (offsetFactor_finite _ _))
lemma offsetCost_ofReal (m:ℕ){A:ℝ}(hA:0≤ A)(h:ℤ):ENNReal.ofReal (offsetCost m A h)=ENNReal.ofReal A*offsetFactor m h:=by
  unfold offsetCost
  rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal (offsetFactor_finite _ _)]

theorem actual_localized_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((6000*offsetCost m A h*J)^2):=by
  let C:=offsetCost m A h
  have hC:0<C:=offsetCost_pos m hA h
  let g:=localizedTotalOperator K S h f
  have hg:FourierFunctionClass g:=hf.localizedTotal hmK hK S h
  let t:Time N→ℝ≥0:=fun i=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) h)
  let a:Plane→Time N→ℂ:=fun x i=>heatConvolution (t i) g x
  let b:Plane→Time N→ℂ:=fun x i=>localizedBoundaryOperator K S h (l i) f x
  obtain ⟨M,hM⟩:=hg.bounded
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ ENNReal.ofReal ((128*C*J/2)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:=actual_complex_heat_sequence_jump_L2 t ht hg.continuous.measurable hg.integrable hM
    (lam:=lam/2) (J:=128*C*J) (by positivity) (by positivity) hG
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>b x i):=fun i=>(hf.localizedBoundary hmK hK S h (l i)).continuous.measurable
  have hP:=actual_jump_L2_perturbation volume a b ha hb (lam:=lam/2) (by positivity)
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  simp_rw [he,show 2*(lam/2)=lam by ring] at hP
  have hL:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hL,mul_assoc]
  refine (mul_le_mul_right hP 4).trans ?_
  refine (mul_le_mul_right (add_le_add hAJ (mul_le_mul_right hE 4)) _).trans ?_
  change (4:ℝ≥0∞)*(ENNReal.ofReal (384*(128*C*J)^2)+4*ENNReal.ofReal ((320*C*J)^2))≤_
  have he1:(4:ℝ≥0∞)*ENNReal.ofReal ((320*C*J)^2)=ENNReal.ofReal (4*(320*C*J)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  rw [he1,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (C*J)]
end
end R324

end

/-! ## R324.ActualFiniteWeightedSumJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

/-- Actual arbitrary finite sum of families with nonuniform L² jump budgets.
The nonlinear jump quasi-seminorm incurs a single universal loss, not a
loss depending on the number of summands. -/
theorem actual_finite_weighted_sum_jump_L2 (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι]
    (a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {lam:ℝ}(hlam:0<lam)
    (hJump:∀j u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,(finiteJumpCount (a j x) u:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal ((w j)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*H^2):=by
  letI:MeasurableSpace ι:=⊤
  letI:DiscreteMeasurableSpace ι:=⟨fun _=>trivial⟩
  let ν:Measure ι:=Measure.count
  have hM:∀i,Measurable (fun z:ι×X=>a z.1 z.2 i):=by
    intro i
    exact (measurable_from_prod_countable_left (f:=fun z:X×ι=>a z.2 z.1 i) (fun j=>ha j i)).comp measurable_swap
  have hI:∀x i,Integrable (fun j=>a j x i) ν:=by
    intro x i
    exact Integrable.of_finite
  have hInt:∫⁻j,ENNReal.ofReal (w j) ∂ν=ENNReal.ofReal H:=by
    rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum]
  have hJ:∀ᵐ j ∂ν,∀u,0<u→positiveMoment μ 1 (fun x=>(finiteJumpCount (a j x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w j/u)^(2*min 1 (1:ℝ))):=by
    apply Eventually.of_forall
    intro j u hu
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two]
    have h:=hJump j u hu
    have he:ENNReal.ofReal (u^2)*ENNReal.ofReal ((w j/u)^2)=ENNReal.ofReal ((w j)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    rw [←he] at h
    exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0<u^2 by positivity))) ENNReal.ofReal_ne_top).1 h
  have h := actual_weighted_finite_jump_average μ ν (fun z=>a z.1 z.2) hM hI w (measurable_of_countable _) hw H hH hInt (r:=1) (s:=1) (lam:=lam/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hJ
  have he:∀x i,(∫j,a j x i ∂ν)=∑j,a j x i:=fun x i=>integral_count _
  simp_rw [he,show 4*(lam/4)=lam by ring] at h
  simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two] at h
  have hGeo:geometricJumpFactor 1 1=3:=by
    unfold geometricJumpFactor
    have he:(1-2:ℝ)*min 1 1=(-1:ℝ):=by norm_num
    simp_rw [he,Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
    rw [ENNReal.tsum_geometric]
    norm_num
  rw [hGeo] at h
  refine (mul_le_mul_right h (ENNReal.ofReal (lam^2))).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp <;> ring
end
end R324

end

/-! ## R324.ActualSummedOffsetJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_real_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,(offsetFactor m h).toReal≤2+3*(m:ℝ)+annularGeom.toReal:=by
  have h:=offsetFactor_sum m S
  have h1:(∑h∈S,offsetFactor m h)≠⊤:=ENNReal.sum_ne_top.mpr (fun h _=>offsetFactor_finite m h)
  change ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+annularGeom at h
  have hNat:(((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.natCast_ne_top _
  have hAdd:(2+((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.add_ne_top.mpr ⟨by norm_num,hNat⟩
  have h2:(2+((3*m:ℕ):ℝ≥0∞)+annularGeom)≠⊤:=ENNReal.add_ne_top.mpr ⟨hAdd,annularGeom_ne_top⟩
  have hh:=ENNReal.toReal_mono h2 h
  rw [ENNReal.toReal_sum (fun h _=>offsetFactor_finite m h),ENNReal.toReal_add hAdd annularGeom_ne_top,
    ENNReal.toReal_add (by norm_num) hNat] at hh
  simpa using hh

def offsetSumBudget (m:ℕ)(A J:ℝ):ℝ:=6000*A*J*(2+3*(m:ℝ)+annularGeom.toReal)

theorem actual_summed_offset_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (by norm_num) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw hW rfl hlam
    (fun h u hu=>actual_localized_tail_jump_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hf hJ hu hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le ?_ 2) (by norm_num)))
  unfold w offsetSumBudget offsetCost
  calc
    _=6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by positivity)
end
end R324

end

/-! ## R324.ActualOffsetExhaustionSymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def centeredOffsets (n:ℕ):Finset ℤ:=
  (Finset.range (2*n+1)).image (fun k:ℕ=>(n:ℤ)-(k:ℤ))
lemma centeredOffsets_nonempty (n:ℕ):(centeredOffsets n).Nonempty:=by
  unfold centeredOffsets
  exact ⟨n,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩⟩
lemma heatDiff_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑k∈Finset.range n,heatPhiDiff (j+(k:ℤ)) ξ=heatPhi j ξ-heatPhi (j+(n:ℤ)) ξ:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,heatPhiDiff]
    push_cast
    ring_nf
lemma centeredOffsets_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,heatPhiDiff (j-h) ξ=heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  unfold centeredOffsets
  rw [Finset.sum_image (fun a _ b _ he=>by omega)]
  have he:∀k:ℕ,j-((n:ℤ)-(k:ℤ))=j-(n:ℤ)+(k:ℤ):=by intro k;ring
  simp_rw [he]
  rw [heatDiff_telescopes]
  push_cast
  congr 2
  ring
lemma centeredOffsets_prefactor_nonneg (j:ℤ)(n:ℕ)(ξ:Plane):
    0≤ heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  rw [←centeredOffsets_telescopes]
  exact Finset.sum_nonneg (fun h _=>heatPhiDiff_nonneg _ _)
lemma centeredOffsets_prefactor_le_one (j:ℤ)(n:ℕ)(ξ:Plane):
    heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ≤1:=
  (sub_le_self _ (heatPhi_pos _ _).le).trans (heatPhi_le_one _ _)

lemma heatPhi_left_tendsto (j:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ) atTop (𝓝 1):=by
  have he:∀n:ℕ,frequencySize (j-(n:ℤ)) ξ=frequencySize j ξ*((2:ℝ)⁻¹)^n:=by
    intro n
    rw [frequencySize_from_center _ j ξ,show j-(n:ℤ)-j=-(n:ℤ) by ring,zpow_neg,zpow_natCast,inv_pow,mul_comm]
  have ht:Tendsto (fun n:ℕ=>frequencySize (j-(n:ℤ)) ξ) atTop (𝓝 0):=by
    simp_rw [he]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num: (2:ℝ)⁻¹<1)).const_mul (frequencySize j ξ)
  have h:Continuous (fun t:ℝ=>Real.exp (-t^2/2)):=by fun_prop
  simpa [heatPhi,Function.comp_def] using (h.continuousAt.tendsto.comp ht)

lemma heatPhi_right_tendsto (j:ℤ){ξ:Plane}(hξ:ξ≠0):
    Tendsto (fun n:ℕ=>heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 0):=by
  have hc:0<frequencySize (j+1) ξ:=by unfold frequencySize;exact mul_pos (zpow_pos (by norm_num) _) (mul_pos (by positivity) (norm_pos_iff.mpr hξ))
  have he:∀n:ℕ,frequencySize (j+(n:ℤ)+1) ξ=frequencySize (j+1) ξ*(2:ℝ)^n:=by
    intro n
    rw [frequencySize_from_center _ (j+1) ξ,show j+(n:ℤ)+1-(j+1)=(n:ℤ) by ring,zpow_natCast,mul_comm]
  have hB:∀n:ℕ,heatPhi (j+(n:ℤ)+1) ξ≤(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n):=by
    intro n
    refine (heatPhi_high _ (norm_pos_iff.mpr hξ)).trans_eq ?_
    rw [he,mul_pow,pow_mul,inv_pow,inv_pow]
    rw [←pow_mul,←pow_mul,mul_comm 2 n]
    field_simp <;> ring
  have ht:Tendsto (fun n:ℕ=>(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n)) atTop (𝓝 0):=by
    simp_rw [pow_mul,←pow_mul]
    have hh:Tendsto (fun n:ℕ=>(((2:ℝ)⁻¹)^2)^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_mul] using hh.const_mul (2/(frequencySize (j+1) ξ)^2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n=>(heatPhi_pos _ _).le) hB

lemma actual_summedOffset_symbol_eq (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ=
    ∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ*
      ((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℂ):=by
  unfold localizedTailSymbol localizedAnnularSymbol
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Complex.ofReal_sum,centeredOffsets_telescopes,Complex.ofReal_sub]

lemma actual_summedOffset_symbol_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ) atTop
      (𝓝 (∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)):=by
  simp_rw [actual_summedOffset_symbol_eq]
  apply tendsto_finsetSum
  intro j hj
  by_cases hξ:ξ=0
  · subst ξ
    have hz:=annularSymbol_at_zero hmK hK hZero ((2:ℝ)^j)
    simp [hz]
  · have ht: Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
      simpa using (heatPhi_left_tendsto j ξ).sub (heatPhi_right_tendsto j hξ)
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using hh.const_mul (actualAnnularSymbol K ((2:ℝ)^j) ξ)
end
end R324

end

/-! ## R324.ActualFourierPointwiseLimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Genuine pointwise recovery by Fourier inversion and dominated
convergence; all functions belong to actual Fourier-L1 class. -/
theorem actual_fourier_dominated_pointwise_limit
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hg:∀n,FourierFunctionClass (g n))(hf:FourierFunctionClass f)
    (bound:Plane→ℝ)(hI:Integrable bound)(hB:∀n ξ,‖𝓕 (g n) ξ‖≤ bound ξ)
    (hLim:∀ξ,Tendsto (fun n=>𝓕 (g n) ξ) atTop (𝓝 (𝓕 f ξ)))(x:Plane):
    Tendsto (fun n=>g n x) atTop (𝓝 (f x)):=by
  let c:Plane→ℂ:=fun ξ=>Complex.exp ((↑(2*π*⟪ξ,x⟫)*Complex.I))
  have hc:Continuous c:=by unfold c;fun_prop
  have hc1:∀ξ,‖c ξ‖=1:=by intro ξ;unfold c;rw [Complex.norm_exp];simp
  have hme:∀n,Measurable (fun ξ=>c ξ*𝓕 (g n) ξ):=fun n=>
    hc.measurable.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hg n).integrable).measurable
  have h:=tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun n ξ=>c ξ*𝓕 (g n) ξ)
    (f:=fun ξ=>c ξ*𝓕 f ξ) bound (fun n=>(hme n).aestronglyMeasurable) hI
    (fun n=>Eventually.of_forall fun ξ=>by rw [norm_mul,hc1,one_mul];exact hB n ξ)
    (Eventually.of_forall fun ξ=>(hLim ξ).const_mul (c ξ))
  have he:∀n,(∫ξ,c ξ*𝓕 (g n) ξ)=g n x:=by
    intro n
    conv_rhs => rw [←(hg n).continuous.fourierInv_fourier_eq (hg n).integrable (hg n).fourier]
    rw [Real.fourierInv_eq']
    simp only [c,smul_eq_mul]
  have heF:(∫ξ,c ξ*𝓕 f ξ)=f x:=by
    conv_rhs => rw [←hf.continuous.fourierInv_fourier_eq hf.integrable hf.fourier]
    rw [Real.fourierInv_eq']
    simp only [c,smul_eq_mul]
  simpa only [he,heF] using h
end
end R324

end

/-! ## R324.ActualOffsetExhaustion -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def summedOffsetTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈centeredOffsets n,localizedTailOperator K S h l f x
def annularTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnuliSum (S.filter (fun j=>l ≤ j)) K f

lemma FourierFunctionClass.summedOffsetTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (summedOffsetTail K S l n f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.localizedTail hmK hK S h l)
lemma FourierFunctionClass.annularTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (annularTail K S l f):=
  FourierFunctionClass.sum _ _ (fun j _=>hf.annulus hmK hK j)
lemma actual_summedOffset_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (summedOffsetTail K S l n f) ξ=
    (∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ)*𝓕 f ξ:=by
  unfold summedOffsetTail
  rw [actual_fourier_sum _ _ (fun h _=>(hf.localizedTail hmK hK S h l).integrable)]
  simp_rw [actual_localizedTail_fourier hmK hK S _ l hf ξ]
  rw [Finset.sum_mul]

/-- Pointwise (not merely a.e.) actual finite tails recovered from all
Gaussian frequency offsets. Only the genuine mean-zero kernel assumed. -/
theorem actual_summedOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>summedOffsetTail K S l n f x) atTop (𝓝 (annularTail K S l f x)):=by
  let B:ℝ:=(S.card:ℝ)*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)
  have hB:0≤ B:=by unfold B;positivity
  apply actual_fourier_dominated_pointwise_limit _ _
    (fun n=>hf.summedOffsetTail hmK hK S l n) (hf.annularTail hmK hK S l)
    (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [actual_summedOffset_fourier hmK hK S l n hf ξ,norm_mul,actual_summedOffset_symbol_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have h1:∀j:ℤ,‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*
        (heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ)≤∫p,‖annulusWeight K p‖ ∂annulusParamMeasure:=by
      intro j
      calc
        _≤‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*1:=mul_le_mul_of_nonneg_left (centeredOffsets_prefactor_le_one j n ξ) (norm_nonneg _)
        _≤_:=by rw [mul_one];exact shiftMultiplier_bound _ ξ
    refine (Finset.sum_le_sum (g:=fun _=>∫p,‖annulusWeight K p‖ ∂annulusParamMeasure) (fun j _=>?_)).trans ?_
    · rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg j n ξ)]
      exact h1 j
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (integral_nonneg fun _=>norm_nonneg _)
  · intro ξ
    unfold annularTail
    simp_rw [actual_summedOffset_fourier hmK hK S l _ hf ξ,dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ]
    exact (actual_summedOffset_symbol_tendsto hmK hK hZero S l ξ).mul_const (𝓕 f ξ)
end
end R324

end

/-! ## R324.ActualJumpPointwiseLimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteJumpCount_eventually_le_of_tendsto (a:ℕ→Time N→E)(b:Time N→E)
    (h:∀i,Tendsto (fun n=>a n i) atTop (𝓝 (b i)))(lam:ℝ):
    ∀ᶠ n in (atTop:Filter ℕ),finiteJumpCount b lam≤ finiteJumpCount (a n) lam:=by
  unfold finiteJumpCount at *
  have hne:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hne Finset.card
  rw [←Finset.sup'_eq_sup hne,he]
  have hD:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have hJ:∀ᶠ n in (atTop:Filter ℕ),∀p∈S,lam<‖a n p.2-a n p.1‖:=by
    rw [Finset.eventually_all]
    intro p hp
    exact ((h p.2).sub (h p.1)).norm.eventually (eventually_gt_nhds (hD.2 p hp))
  filter_upwards [hJ] with n hn
  exact finiteJumpCount_ge ⟨hD.1,hn⟩

variable {X:Type*}[MeasurableSpace X]
variable [MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
/-- Uniform finite strict-threshold jump bounds survive actual
pointwise convergence by lower semicontinuity and Fatou. -/
theorem actual_jump_L2_pointwise_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀x i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {lam:ℝ}(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a n x) lam:ℝ≥0∞) ∂μ)≤ B):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤ B:=by
  let c:=ENNReal.ofReal (lam^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  let F:ℕ→X→ℝ≥0∞:=fun n x=>(finiteJumpCount (a n x) lam:ℝ≥0∞)
  have hMe:∀n,Measurable (F n):=fun n=>jumpCount_ennreal_measurable _ (ha n) _
  have hPoint:∀x,(finiteJumpCount (b x) lam:ℝ≥0∞)≤ liminf (fun n=>F n x) atTop:=by
    intro x
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) (h x) lam] with n hn
    change (finiteJumpCount (b x) lam:ℝ≥0∞)≤(finiteJumpCount (a n x) lam:ℝ≥0∞)
    exact_mod_cast hn
  have hB:∀n,(∫⁻x,F n x ∂μ)≤ B/c:=by
    intro n
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).2
    rw [mul_comm]
    exact hBound n
  have hL:liminf (fun n=>∫⁻x,F n x ∂μ) atTop≤ B/c:=by
    exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
  have hFin:(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤ B/c:=
    (lintegral_mono hPoint).trans ((lintegral_liminf_le hMe).trans hL)
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).1 hFin
end
end R324

end

/-! ## R324.ActualAnnularTailJumpAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Genuine rough annular long jump L² with logarithmic atomic cost
for the full frequency offset sum. Arbitrary finite dyadic annulus
set and finite strictly increasing (not necessarily consecutive) samples. -/
theorem actual_annular_tail_jump_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_summed_offset_tail_jump_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hf hJ hlam hBudget)
end
end R324

end

/-! ## R324.ActualRadialTailGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000

lemma actual_radial_integrand_integrableOn {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){u v:ℝ}(hu:0<u):
    IntegrableOn (fun r:ℝ=>(r:ℂ)⁻¹*circularConvolution K r f x) (Set.Ioc u v) volume:=by
  have hN:0≤ M:=(norm_nonneg (f x)).trans (hM x)
  have hMe:Measurable (fun r:ℝ=>circularConvolution K r f x):=
    (circularConvolution_joint_measurable hmK hmf).comp (measurable_id.prodMk measurable_const)
  have hB:∀r,‖circularConvolution K r f x‖≤ M*(∫z,‖K z‖ ∂circleProb):=fun r=>
    shiftConvolution_bound circleProb K (circularShift r) f hK (circularShift_measurable r) hmf hM x
  apply (integrableOn_const (C:=u⁻¹*(M*(∫z,‖K z‖ ∂circleProb))) measure_Ioc_lt_top.ne).mono'
    ((Complex.continuous_ofReal.measurable.inv.mul hMe).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ‖(r:ℂ)⁻¹*circularConvolution K r f x‖ ≤ u⁻¹*(M*(∫z,‖K z‖ ∂circleProb))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
  exact mul_le_mul (inv_anti₀ hu hr.1.le) (hB r) (norm_nonneg _) (inv_nonneg.mpr hu.le)

lemma actual_radial_annulus_add {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){u v w:ℝ}(hu:0<u)(huv:u≤ v)(hvw:v≤ w):
    euclideanPlaneAnnulus K f u v x+euclideanPlaneAnnulus K f v w x=euclideanPlaneAnnulus K f u w x:=by
  let a:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*circularConvolution K r f x
  have h1:IntervalIntegrable a volume u v:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x hu
  have h2:IntervalIntegrable a volume v w:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x (hu.trans_le huv)
  have h:=intervalIntegral.integral_add_adjacent_intervals h1 h2
  simpa [euclideanPlaneAnnulus,weightedRadialIntegral,a,intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le hvw,intervalIntegral.integral_of_le (huv.trans hvw)] using h
lemma euclideanPlaneAnnulus_self (K:Circle→ℂ)(f:Plane→ℂ)(u:ℝ)(x:Plane):euclideanPlaneAnnulus K f u u x=0:=by
  simp [euclideanPlaneAnnulus,weightedRadialIntegral]

lemma actual_dyadic_annulus_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(j:ℤ)(x:Plane):
    dyadicAnnulusOperator K j f x=euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+1)) x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hf:Measurable (fun p:Circle×ℝ=>f (x-annulusShift R p)):=
    hmf.comp (measurable_const.sub (annulusShift_measurable _))
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-annulusShift R p)) annulusParamMeasure:=by
    simpa only [mul_comm] using (annulusWeight_integrable hmK hK).bdd_mul_uniform hf.aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold dyadicAnnulusOperator shiftConvolution
  change (∫p,annulusWeight K p*f (x-annulusShift R p) ∂annulusParamMeasure)=_
  rw [annulusParamMeasure,integral_prod_symm _ hi]
  have he:∀t:ℝ,(∫z,annulusWeight K (z,t)*f (x-annulusShift R (z,t)) ∂circleProb)=
      (t:ℂ)⁻¹*circularConvolution K (R*t) f x:=by
    intro t
    unfold circularConvolution shiftConvolution
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    change K z*(t:ℂ)⁻¹*f (x-(R*t)•euclideanCircle z)=(t:ℂ)⁻¹*(K z*f (x-(R*t)•euclideanCircle z))
    ring
  simp_rw [he]
  change weightedRadialIntegral (fun t=>circularConvolution K (R*t) f x) 1 2=_
  rw [weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) hR (show (1:ℝ)≤2 by norm_num),mul_one]
  unfold R euclideanPlaneAnnulus
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]

lemma dyadicFloor_exists {t:ℝ}(ht:0<t):∃k:ℤ,(2:ℝ)^k≤ t∧t<(2:ℝ)^(k+1):=by
  obtain ⟨k,h1,h2⟩:=dyadicFrequency_base t ht
  refine ⟨-k,?_,?_⟩
  · rw [zpow_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    simpa [mul_comm] using h1
  · rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_one,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using h2
def dyadicFloor (t:ℝ):ℤ:=if ht:0<t then Classical.choose (dyadicFloor_exists ht) else 0
lemma dyadicFloor_bounds {t:ℝ}(ht:0<t):
    (2:ℝ)^(dyadicFloor t)≤ t∧t<(2:ℝ)^(dyadicFloor t+1):=by
  unfold dyadicFloor
  rw [dif_pos ht]
  exact Classical.choose_spec (dyadicFloor_exists ht)
lemma dyadicFloor_mono {s t:ℝ}(hs:0<s)(hst:s≤ t):dyadicFloor s≤ dyadicFloor t:=by
  by_contra h
  have hu:dyadicFloor t+1≤ dyadicFloor s:=by omega
  have he:(2:ℝ)^(dyadicFloor t+1)≤(2:ℝ)^(dyadicFloor s):=zpow_le_zpow_right₀ (by norm_num) hu
  exact (not_lt_of_ge (he.trans ((dyadicFloor_bounds hs).1.trans hst))) (dyadicFloor_bounds (hs.trans_le hst)).2
end
end R324

end

/-! ## R324.ActualDyadicTailIdentity -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma actual_radial_dyadic_telescoping {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane)(j:ℤ)(n:ℕ):
    ∑k∈Finset.Ico j (j+(n:ℤ)),dyadicAnnulusOperator K k f x=
      euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+(n:ℤ))) x:=by
  induction n with
  | zero=>simp [euclideanPlaneAnnulus_self]
  | succ n ih=>
    push_cast
    have he:j+((n:ℤ)+1)=j+(n:ℤ)+1:=by ring
    rw [he,←Finset.insert_Ico_right_eq_Ico_add_one (show j≤ j+(n:ℤ) by omega),Finset.sum_insert (by simp),ih,
      actual_dyadic_annulus_eq hmK hK hmf hM]
    rw [add_comm]
    exact actual_radial_annulus_add hmK hK hmf hM x (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma actual_annularTail_Ico_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){a b l:ℤ}(hal:a≤ l)(hlb:l≤ b):
    annularTail K (Finset.Ico a b) l f x=euclideanPlaneAnnulus K f ((2:ℝ)^l) ((2:ℝ)^b) x:=by
  have hE:(Finset.Ico a b).filter (fun j=>l≤ j)=Finset.Ico l b:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Ico]
    omega
  unfold annularTail dyadicAnnuliSum
  rw [hE]
  have hN:(l+((b-l).toNat:ℤ))=b:=by omega
  simpa only [hN] using actual_radial_dyadic_telescoping hmK hK hmf hM x l (b-l).toNat

lemma actual_radial_tail_jump_invariance {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (x:Plane){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (R B:ℝ)(hR:∀i,r i≤ R)(hB:∀i,r i≤ B)(lam:ℝ):
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam=
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) B x) lam:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro T hT
  constructor <;> intro h
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [←he]
    exact h.2 p hp
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [he]
    exact h.2 p hp
end
end R324

end

/-! ## R324.ActualBlockErrorJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Across disjoint genuine intervals crossing distinct blocks, each
starting block and each ending block is used at most once. -/
lemma crossBlock_inj_start {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.1) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
lemma crossBlock_inj_end {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.2) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)

/-- Actual finite short-error square estimate. All crossings cost at
most one start and end per shell; adjacent same-shell intervals are
charged to the single disjoint radial budget of that shell. -/
theorem finiteBlock_path_square_budget (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤ B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤ B j)
    (T:Finset (Interval N))(hT:DisjointFamily T):
    ∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2)≤5*∑j∈S,B j:=by
  classical
  let T₀:=T.filter (fun p=>k p.1=k p.2)
  let T₁:=T.filter (fun p=>k p.1≠k p.2)
  let F:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖a p.2-a p.1‖^2)
  have hD0:DisjointFamily T₀:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hD1:DisjointFamily T₁:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hCross:∀p∈T₁,k p.1<k p.2:=by
    intro p hp
    exact lt_of_le_of_ne (hk (hD1.1 p hp).le) (Finset.mem_filter.mp hp).2
  have hEq:(∑p∈T₀,F p)+(∑p∈T₁,F p)=∑p∈T,F p:=Finset.sum_filter_add_sum_filter_not T _ F
  have h0:(∑p∈T₀,F p)≤∑j∈S,B j:=by
    rw [←Finset.sum_fiberwise_of_maps_to (s:=T₀) (t:=S) (g:=fun p=>k p.1) (fun p _=>hS p.1) F]
    apply Finset.sum_le_sum
    intro j hj
    apply hSame j hj _ (disjointFamily_subset hD0 (Finset.filter_subset _ _))
    intro p hp
    have hh:=Finset.mem_filter.mp hp
    exact ⟨hh.2,((Finset.mem_filter.mp hh.1).2).symm.trans hh.2⟩
  have hL:∑p∈T₁,B (k p.1)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_start hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.1)
  have hR:∑p∈T₁,B (k p.2)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_end hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.2)
  have hP:∀p:Interval N,F p≤2*(B (k p.1)+B (k p.2)):=by
    intro p
    have h:=ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a p.2) (a p.1)) 2).trans
      (show (‖a p.2‖+‖a p.1‖)^2≤2*(‖a p.1‖^2+‖a p.2‖^2) by nlinarith only [sq_nonneg (‖a p.2‖-‖a p.1‖)]))
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    exact h.trans (mul_le_mul_right (add_le_add (hOne _) (hOne _)) _)
  have h1:(∑p∈T₁,F p)≤4*∑j∈S,B j:=by
    refine (Finset.sum_le_sum (fun p _=>hP p)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_right (add_le_add hL hR) 2).trans_eq (by ring)
  rw [←hEq]
  exact (add_le_add h0 h1).trans_eq (by ring)

theorem finiteBlock_jump_bound (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤ B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤ B j)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞)≤5*∑j∈S,B j:=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily a lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨T,hT,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he]
  have hJ:FiniteJumpFamily a lam T:=(Finset.mem_filter.mp hT).2
  have h1:ENNReal.ofReal (lam^2)*(T.card:ℝ≥0∞)≤∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2):=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2))
  exact h1.trans (finiteBlock_path_square_budget a k hk S hS B hOne hSame T hJ.1)
end
end R324

end

/-! ## R324.ActualPhysicalShellError -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_physical_short_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,(2:ℝ)^j≤ u i)(hV:∀i∈S,v i≤(2:ℝ)^(j+1))(hUV:∀i∈S,u i≤ v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (u i) (v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hR2:(2:ℝ)^(j+1)=2*R:=by unfold R;rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
  let U:=fun i=>u i/R
  let V:=fun i=>v i/R
  have hD:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (U i) (V i)):=by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1:R*t∈Set.Ioc (u i) (v i):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht.2⟩
    have h2:R*t∈Set.Ioc (u k) (v k):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht'.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht'.2⟩
    exact Set.disjoint_left.mp (hDis hi hk hik) h1 h2
  have hh:=actual_short_euclidean_shell_bound hmK hmf j x S U V
    (fun i hi=>(le_div_iff₀ hR).2 (by simpa using hU i hi))
    (fun i hi=>(div_le_iff₀ hR).2 ((hV i hi).trans_eq hR2))
    (fun i hi=>div_le_div_of_nonneg_right (hUV i hi) hR.le) hD
  have he:∀t:ℝ,R*(t/R)=t:=fun t=>by field_simp
  change ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*U i) (R*V i) x‖^2)≤_ at hh
  simpa only [U,V,he] using hh

def radialShortError (K:Circle→ℂ)(f:Plane→ℂ)(r:ℝ)(x:Plane):ℂ:=
  euclideanPlaneAnnulus K f ((2:ℝ)^(dyadicFloor r)) r x

lemma radialShortError_one {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    {r:ℝ}(hr:0<r)(x:Plane):
    ENNReal.ofReal (‖radialShortError K f r x‖^2)≤ spatialCircularEnergy K ((2:ℝ)^(dyadicFloor r)) f x:=by
  have hB:=dyadicFloor_bounds hr
  simpa [radialShortError] using actual_physical_short_shell_bound hmK hmf (dyadicFloor r) x ({()}:Finset Unit)
    (fun _=>(2:ℝ)^(dyadicFloor r)) (fun _=>r) (fun _ _=>le_rfl) (fun _ _=>hB.2.le)
    (fun _ _=>hB.1) (by intro i hi j hj hn;exact False.elim (hn (Subsingleton.elim _ _)))

theorem actual_shortError_jump_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞)≤
      5*∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteBlock_jump_bound a k hk S hS (fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x)
    (fun i=>radialShortError_one hmK hmf (hr0 i) x) _ hlam
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤ r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤ r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_physical_short_shell_bound hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324

end

/-! ## R324.ActualAngularJumpCost -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularJumpAtomA (K:Circle→ℂ)(m:ℕ):ℝ:=
  2*angularAtomMass K (angularDyadicBand K m)+16*((2:ℝ)⁻¹)^m
lemma angularJumpAtomA_pos (K:Circle→ℂ)(m:ℕ):0<angularJumpAtomA K m:=by
  unfold angularJumpAtomA
  have h:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  positivity
lemma angularJumpAtomA_ofReal (K:Circle→ℂ)(m:ℕ):
    ENNReal.ofReal (angularJumpAtomA K m)=2*angularDyadicCost K m+16*((2:ℝ≥0∞)⁻¹)^m:=by
  unfold angularJumpAtomA angularDyadicCost
  have hh:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

lemma angularJumpAtom_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ):
    annularL1 (angularAtom K (angularDyadicBand K m))≤ ENNReal.ofReal (angularJumpAtomA K m) ∧
    annularL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+4)*ENNReal.ofReal (angularJumpAtomA K m):=by
  rw [angularJumpAtomA_ofReal]
  constructor
  · exact (dyadicBand_annularL1 hK hmK m).trans le_self_add
  · by_cases h:angularDyadicActive K m
    · refine (active_angular_annular_ratio hmK hK m h).trans (mul_le_mul_right ?_ _)
      exact (le_mul_of_one_le_left' (by norm_num:1≤(2:ℝ≥0∞))).trans le_self_add
    · refine (rare_angular_annular_budget hmK hK m h).trans ?_
      exact le_trans le_add_self (le_mul_of_one_le_left' (one_le_pow₀ (show 1≤(2:ℝ≥0∞) by norm_num)))
lemma angularJumpLow_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularL1 (angularAtom K (angularLowBand K))≤ ENNReal.ofReal 8 ∧
    annularL2 (angularAtom K (angularLowBand K))≤(2:ℝ≥0∞)^0*ENNReal.ofReal 8:=by
  let E:=angularLowBand K
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤ circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  constructor
  · refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    exact ((mul_le_mul_right (ha.trans hμ) 2).trans_eq (mul_one _)).trans (by norm_num)
  · rw [pow_zero,one_mul,ENNReal.ofReal_ofNat]
    refine (angularAtom_annularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    rw [ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_right (by simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))) 8).trans_eq (mul_one _)

lemma angular_cost_real_modular_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℕ):
    ∑m∈S,(m+1:ℝ)*angularAtomMass K (angularDyadicBand K m)≤
      (1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal:=by
  have h:=angularDyadic_modular_sum hmK hK S
  have h1:(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin.ne
  have hh:=ENNReal.toReal_mono h1 h
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have hfin':∀m∈S,(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m)≠⊤:=fun m _=>ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum hfin',
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,angularDyadicCost,
    ENNReal.toReal_ofReal (angularAtom_mass_nonneg K _),Nat.cast_add,Nat.cast_one] at hh
  exact hh

lemma weighted_half_geometric_sum (n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m=4-2*(n+2:ℝ)*((2:ℝ)⁻¹)^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,pow_succ]
    push_cast
    ring

lemma angularJumpAtom_weighted_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*angularJumpAtomA K m≤
      2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64:=by
  unfold angularJumpAtomA
  simp_rw [mul_add,show ∀(a b:ℝ),a*(2*b)=2*(a*b) by intro a b;ring,
    show ∀(a b:ℝ),a*(16*b)=16*(a*b) by intro a b;ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have h1:=angular_cost_real_modular_sum hmK hK hFin (Finset.range n)
  have h2:(∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m)≤4:=by
    rw [weighted_half_geometric_sum]
    exact sub_le_self _ (by positivity)
  nlinarith only [h1,h2]
end
end R324

end
