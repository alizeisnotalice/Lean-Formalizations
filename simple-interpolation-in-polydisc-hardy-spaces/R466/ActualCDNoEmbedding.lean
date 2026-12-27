module

public import R466.ActualCDFejerPolynomials
public import R466.ActualCDSymmetricQuilt
public import R466.ActualCDGlobalRows

@[expose] public section

/- Original exact body: ActualCDFejerHardyMoment.lean, source SHA256 c2e5b59972f3904d95938eb35d5403f86af56330da21799a083069ea072ae76b. -/

/-! Actual polynomial Hardy moments, from the positive product Poisson
formula and Jensen on its true probability density. The radial estimate
is for every radius, not just a boundary evaluation. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance

def cdBoundaryPoint (ξ:CDTorus):CDPoint:=fun j=>circPhase (ξ j)

lemma productPoisson_monomial {z:CDPoint} (hz:cdDisk z) (m n:ℕ):
    (∫ξ,(productDiskPoisson z ξ:ℂ)*(circPhase (ξ 0)^m*circPhase (ξ 1)^n) ∂cdHaar)
      =z 0^m*z 1^n:=by
  let f (j:Fin 2) (x:CAngle):ℂ:=(diskPoisson (z j) x:ℂ)*circPhase x^(if j=0 then m else n)
  have hE:(fun ξ:CDTorus=>(productDiskPoisson z ξ:ℂ)*(circPhase (ξ 0)^m*circPhase (ξ 1)^n))=
      fun ξ=>∏j,f j (ξ j):=by
    funext ξ
    simp [productDiskPoisson,Complex.ofReal_prod,Fin.prod_univ_two,f]
    ring
  rw [hE,cdHaar,integral_fintype_prod_eq_prod f,Fin.prod_univ_two]
  simp [f]
  rw [diskPoisson_monomial m (hz 0),diskPoisson_monomial n (hz 1)]

theorem fejerTestPoly_Poisson {z:CDPoint} (hz:cdDisk z)
    (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ):
    (∫ξ,(productDiskPoisson z ξ:ℂ)*fejerTestPoly N b f (cdBoundaryPoint ξ) ∂cdHaar)=
      fejerTestPoly N b f z:=by
  have hE:(fun ξ:CDTorus=>(productDiskPoisson z ξ:ℂ)*fejerTestPoly N b f (cdBoundaryPoint ξ))=
      fun ξ=>∑i:FejerTerm N,∑j:FejerTerm N,fejerCoeff N b f i j*
        ((productDiskPoisson z ξ:ℂ)*(circPhase (ξ 0)^(fejerDegree i)*circPhase (ξ 1)^(fejerDegree j))):=by
    funext ξ;unfold fejerTestPoly cdBoundaryPoint
    simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi
    apply Finset.sum_congr rfl;intro j hj;ring
  have hI:∀i j:FejerTerm N,Integrable (fun ξ:CDTorus=>fejerCoeff N b f i j*
      ((productDiskPoisson z ξ:ℂ)*(circPhase (ξ 0)^(fejerDegree i)*circPhase (ξ 1)^(fejerDegree j)))) cdHaar:=by
    intro i j
    have h0 : Continuous (fun ξ:CDTorus=>circPhase (ξ 0)^fejerDegree i) := (circPhase_cont.comp (continuous_apply 0)).pow _
    have h1 : Continuous (fun ξ:CDTorus=>circPhase (ξ 1)^fejerDegree j) := by
      have hX : Continuous (fun ξ:CDTorus=>ξ (1:Fin 2)) := continuous_apply _
      have hY : Continuous (fun ξ:CDTorus=>circPhase (ξ 1)) := circPhase_cont.comp hX
      exact hY.pow (fejerDegree j)
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp (productDiskPoisson_cont hz)).mul
      (h0.mul h1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hE,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hI _ j),integral_const_mul,productPoisson_monomial hz]
  unfold fejerTestPoly
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj;ring

def cdPoissonDensity (z:CDPoint) (hz:cdDisk z) (ξ:CDTorus):ℝ≥0:=
  ⟨productDiskPoisson z ξ,productDiskPoisson_nonneg hz ξ⟩

lemma cdPoissonDensity_measurable (z:CDPoint) (hz:cdDisk z):Measurable (cdPoissonDensity z hz):=
  measurable_coe_nnreal_real_iff.mp (show Measurable (fun ξ=>((cdPoissonDensity z hz ξ:ℝ≥0):ℝ)) from
    (productDiskPoisson_cont hz).measurable)

lemma cdPoissonDensity_prob (z:CDPoint) (hz:cdDisk z):
    IsProbabilityMeasure (cdHaar.withDensity (fun ξ=>cdPoissonDensity z hz ξ)):=by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hEq : ∀ξ, ((cdPoissonDensity z hz ξ:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal (productDiskPoisson z ξ) :=
    fun ξ=>(ENNReal.ofReal_eq_coe_nnreal (productDiskPoisson_nonneg hz ξ)).symm
  simp_rw [hEq]
  rw [←ofReal_integral_eq_lintegral_ofReal ((productDiskPoisson_cont hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun ξ=>productDiskPoisson_nonneg hz ξ),productDiskPoisson_mass hz,ENNReal.ofReal_one]

lemma fejerTestPoly_Poisson_power {z:CDPoint} (hz:cdDisk z) {p:ℝ} (hp:1≤p)
    (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ):
    ‖fejerTestPoly N b f z‖^p≤
      ∫ξ,productDiskPoisson z ξ*‖fejerTestPoly N b f (cdBoundaryPoint ξ)‖^p ∂cdHaar:=by
  let g:CDTorus→ℂ:=fun ξ=>fejerTestPoly N b f (cdBoundaryPoint ξ)
  have hg:Continuous g:=(fejerTestPoly_continuous _ _ _).comp (continuous_pi fun j=>circPhase_cont.comp (continuous_apply j))
  let μ:=cdHaar.withDensity (fun ξ=>cdPoissonDensity z hz ξ)
  letI : IsProbabilityMeasure μ:=cdPoissonDensity_prob z hz
  have hInt:Integrable g μ:=hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntN:Integrable (fun ξ=>‖g ξ‖^p) μ:=
    (hg.norm.rpow_const (fun _=>Or.inr (by linarith))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ:= (convexOn_rpow hp).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ fun ξ=>Set.mem_Ici.mpr (norm_nonneg (g ξ))) hInt.norm hIntN
  have hN:‖∫ξ,g ξ ∂μ‖^p≤∫ξ,‖g ξ‖^p ∂μ:=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm (μ:=μ) g) (by linarith)).trans hJ
  have hMeas:=cdPoissonDensity_measurable z hz
  change ‖∫ξ,g ξ ∂cdHaar.withDensity (fun ξ=>((cdPoissonDensity z hz ξ:ℝ≥0):ℝ≥0∞))‖^p ≤
    ∫ξ,‖g ξ‖^p ∂cdHaar.withDensity (fun ξ=>((cdPoissonDensity z hz ξ:ℝ≥0):ℝ≥0∞)) at hN
  rw [integral_withDensity_eq_integral_smul hMeas g,integral_withDensity_eq_integral_smul hMeas (fun ξ=>‖g ξ‖^p)] at hN
  have he:(fun ξ=>cdPoissonDensity z hz ξ • g ξ)=
      fun ξ=>(productDiskPoisson z ξ:ℂ)*fejerTestPoly N b f (cdBoundaryPoint ξ):=by
    funext ξ
    rfl
  rw [he,fejerTestPoly_Poisson hz] at hN
  exact hN

lemma diskPoisson_radial_symm {r:ℝ} (hr:0≤r) (x y:CAngle):
    diskPoisson ((r:ℂ)*circPhase x) y=diskPoisson ((r:ℂ)*circPhase y) x:=by
  have he:‖1-conj ((r:ℂ)*circPhase x)*circPhase y‖=
      ‖1-conj ((r:ℂ)*circPhase y)*circPhase x‖:=by
    rw [←norm_conj];congr 1
    simp [map_sub,map_mul,Complex.conj_ofReal,mul_comm,mul_left_comm,mul_assoc]
  unfold diskPoisson
  rw [he]
  simp [norm_mul,circPhase_norm]

lemma productPoisson_radial_exchange {r:ℝ} (hr:0≤r) (ξ η:CDTorus):
    productDiskPoisson (radCDPoint r ξ) η=productDiskPoisson (radCDPoint r η) ξ:=by
  unfold productDiskPoisson radCDPoint
  exact Finset.prod_congr rfl (fun j _=>diskPoisson_radial_symm hr _ _)

lemma radial_cdDisk {r:ℝ} (hr:0≤r) (hr1:r<1) (η:CDTorus):cdDisk (radCDPoint r η):=by
  intro j
  simpa [radCDPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,circPhase_norm] using hr1

theorem fejerTestPoly_radial_moment {r:ℝ} (hr:0≤r) (hr1:r<1) {p:ℝ} (hp:1≤p)
    (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ):
    (∫ξ,‖fejerTestPoly N b f (radCDPoint r ξ)‖^p ∂cdHaar)≤
      ∫η,‖fejerTestPoly N b f (cdBoundaryPoint η)‖^p ∂cdHaar:=by
  let g:=fun η=>‖fejerTestPoly N b f (cdBoundaryPoint η)‖^p
  have hg:Continuous g:=
    ((fejerTestPoly_continuous _ _ _).comp (continuous_pi fun j=>circPhase_cont.comp (continuous_apply j))).norm.rpow_const
      (fun _=>Or.inr (by linarith))
  have hJoint:Continuous (fun w:CDTorus×CDTorus=>productDiskPoisson (radCDPoint r w.1) w.2*g w.2):=by
    unfold productDiskPoisson diskPoisson radCDPoint
    have hD:∀w:CDTorus×CDTorus,∀j:Fin 2,
      ‖1-conj ((r:ℂ)*circPhase (w.1 j))*circPhase (w.2 j)‖^2≠0:=
      fun w j=>pow_ne_zero _ (poissonDen_pos (radial_cdDisk hr hr1 w.1 j) _).ne'
    have hA (j:Fin 2) : Continuous (fun w:CDTorus×CDTorus=>(r:ℂ)*circPhase (w.1 j)) :=
      continuous_const.mul (circPhase_cont.comp ((continuous_apply j).comp continuous_fst))
    have hB (j:Fin 2) : Continuous (fun w:CDTorus×CDTorus=>circPhase (w.2 j)) :=
      circPhase_cont.comp ((continuous_apply j).comp continuous_snd)
    have hDen (j:Fin 2):Continuous (fun w:CDTorus×CDTorus=>‖1-conj ((r:ℂ)*circPhase (w.1 j))*circPhase (w.2 j)‖^2) := by
      have h : Continuous (fun w:CDTorus×CDTorus=>1-conj ((r:ℂ)*circPhase (w.1 j))*circPhase (w.2 j)) :=
        continuous_const.sub ((continuous_conj.comp (hA j)).mul (hB j))
      exact h.norm.pow 2
    have hNum (j:Fin 2):Continuous (fun w:CDTorus×CDTorus=>1-‖(r:ℂ)*circPhase (w.1 j)‖^2) := by
      have h : Continuous (fun w:CDTorus×CDTorus=>‖(r:ℂ)*circPhase (w.1 j)‖^2) := (hA j).norm.pow 2
      exact continuous_const.sub h
    exact (continuous_finsetProd _ fun j _=>(hNum j).div (hDen j) (fun w=>hD w j)).mul (hg.comp continuous_snd)
  have hI:=hJoint.integrable_of_hasCompactSupport (μ:=cdHaar.prod cdHaar) (HasCompactSupport.of_compactSpace _)
  calc
    _≤∫ξ,∫η,productDiskPoisson (radCDPoint r ξ) η*g η ∂cdHaar ∂cdHaar:=by
      have hRad : Continuous (radCDPoint r) := continuous_pi fun j=>continuous_const.mul (circPhase_cont.comp (continuous_apply j))
      have hIn : Integrable (fun ξ:CDTorus=>‖fejerTestPoly N b f (radCDPoint r ξ)‖^p) cdHaar :=
        (((fejerTestPoly_continuous N b f).comp hRad).norm.rpow_const
          (fun _=>Or.inr (by linarith))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact integral_mono hIn hI.integral_prod_left (fun ξ=>fejerTestPoly_Poisson_power (radial_cdDisk hr hr1 ξ) hp N b f)
    _=∫η,∫ξ,productDiskPoisson (radCDPoint r ξ) η*g η ∂cdHaar ∂cdHaar:=integral_integral_swap hI
    _=_:=by
      apply integral_congr_ae
      filter_upwards with η
      simp_rw [productPoisson_radial_exchange hr]
      rw [integral_mul_const,productDiskPoisson_mass (radial_cdDisk hr hr1 η),one_mul]

end
end R466.CD

/- Original exact body: ActualCDTwoFejerApprox.lean, source SHA256 563e4ae085c94ab86fa0cff53ae4559e3959a4a292e1f72119ea3011c7e0c3bc. -/

/-! Uniform approximate identity of the actual product Fejér kernel:
a common modulus of continuity controls both one-dimensional slices.
The chosen finite degree is allowed to depend on the actual quilt. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

lemma pairRealSmoothing_iterated (N:ℕ) {f:PairTorus→ℝ} (hf:Continuous f) (x:PairTorus):
    pairRealSmoothing N f x=
      ∫t,fejerReal N (x.1-t)*fejerSmoothing N (fun y=>f (t,y)) x.2 ∂cHaar:=by
  unfold pairRealSmoothing fejerSmoothing
  have hI:Integrable (fun y:PairTorus=>fejerReal N (x.1-y.1)*fejerReal N (x.2-y.2)*f y) pairHaar:=
    ((((fejerReal_cont N).comp (continuous_const.sub continuous_fst)).mul
      ((fejerReal_cont N).comp (continuous_const.sub continuous_snd))).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hI]
  simp_rw [mul_assoc,integral_const_mul]

lemma pairRealSmoothing_uniform {f:PairTorus→ℝ} (hf:Continuous f)
    {η:ℝ} (hη:0<η):
    ∃N:ℕ,0<N ∧ ∀x,|pairRealSmoothing N f x-f x|<η:=by
  obtain ⟨C,hC⟩:=(isCompact_range hf.abs).isBounded.bddAbove
  have hC0:0≤C:=(abs_nonneg _).trans (hC ⟨(0,0),rfl⟩)
  have hUC:=CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ,hδ,hMod⟩:=Metric.uniformContinuous_iff.mp hUC (η/8) (by positivity)
  let K:=8*C/(4*δ)^2
  have hK:0≤K:=by unfold K; positivity
  obtain ⟨N,hN⟩:=exists_nat_gt (max 1 (8*K/η))
  have hN0:0<N:=by have h:1<(N:ℝ):=(le_max_left _ _).trans_lt hN; exact_mod_cast (by linarith : (0:ℝ)<N)
  have hN':0<(N:ℝ):=by exact_mod_cast hN0
  let E:=η/8+8*C/((N:ℝ)*(4*δ)^2)
  have hE:E<η/4:=by
    have h:= (le_max_right 1 (8*K/η)).trans_lt hN
    have hh:K/(N:ℝ)<η/8:=by
      apply (div_lt_iff₀ hN').mpr
      apply (div_lt_iff₀ hη).mp at h
      linarith
    have he : E=η/8+K/(N:ℝ) := by
      unfold E K
      field_simp [hδ.ne',hN'.ne'] <;> ring
    rw [he]
    linarith
  have hFirst:∀x:PairTorus,|fejerSmoothing N (fun y=>f (y,x.2)) x.1-f x|≤E:=by
    intro x
    exact fejer_uniform_modulus (hf.comp (continuous_id.prodMk continuous_const)) hC0
      (fun y=>hC ⟨(y,x.2),rfl⟩) (by positivity) hδ
      (fun a b hab=>le_of_lt (by
        have hD:dist ((a,x.2):PairTorus) (b,x.2)<δ:=by simpa [Prod.dist_eq] using hab
        simpa [Real.dist_eq] using hMod hD)) hN0 _
  have hSecond:∀x:PairTorus,|fejerSmoothing N (fun y=>f (x.1,y)) x.2-f x|≤E:=by
    intro x
    exact fejer_uniform_modulus (hf.comp (continuous_const.prodMk continuous_id)) hC0
      (fun y=>hC ⟨(x.1,y),rfl⟩) (by positivity) hδ
      (fun a b hab=>le_of_lt (by
        have hD:dist ((x.1,a):PairTorus) (x.1,b)<δ:=by simpa [Prod.dist_eq] using hab
        simpa [Real.dist_eq] using hMod hD)) hN0 _
  refine ⟨N,hN0,?_⟩
  intro x
  have hDiff:(pairRealSmoothing N f x-fejerSmoothing N (fun y=>f (y,x.2)) x.1)=
      ∫t,fejerReal N (x.1-t)*(fejerSmoothing N (fun y=>f (t,y)) x.2-f (t,x.2)) ∂cHaar:=by
    rw [pairRealSmoothing_iterated N hf,fejerSmoothing]
    have hA:Integrable (fun t=>fejerReal N (x.1-t)*fejerSmoothing N (fun y=>f (t,y)) x.2) cHaar:=by
      have hI:Integrable (fun y:PairTorus=>fejerReal N (x.1-y.1)*fejerReal N (x.2-y.2)*f y) pairHaar:=
        ((((fejerReal_cont N).comp (continuous_const.sub continuous_fst)).mul
          ((fejerReal_cont N).comp (continuous_const.sub continuous_snd))).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [fejerSmoothing,mul_assoc,integral_const_mul] using hI.integral_prod_left
    have hB:Integrable (fun t=>fejerReal N (x.1-t)*f (t,x.2)) cHaar:=
      (((fejerReal_cont N).comp (continuous_const.sub continuous_id)).mul
        (hf.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [mul_sub]
    exact (integral_sub hA hB).symm
  have hSmall:|pairRealSmoothing N f x-fejerSmoothing N (fun y=>f (y,x.2)) x.1|≤E:=by
    rw [hDiff]
    apply abs_integral_le_integral_abs.trans
    apply le_trans _ (show (∫t,fejerReal N (x.1-t)*E ∂cHaar)≤E by
      rw [integral_mul_const,fejerSmoothing_kernel_mass hN0,one_mul])
    apply integral_mono_of_nonneg (ae_of_all _ fun t=>abs_nonneg _) 
      ((((fejerReal_cont N).comp (continuous_const.sub continuous_id)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    filter_upwards with t
    rw [abs_mul,abs_of_nonneg (fejerReal_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hSecond (t,x.2)) (fejerReal_nonneg _ _)
  have hTri:=abs_sub_le (pairRealSmoothing N f x)
    (fejerSmoothing N (fun y=>f (y,x.2)) x.1) (f x)
  linarith [hFirst x,hSmall]

end
end R466.CD

/- Original exact body: ActualCDReflectedPoisson.lean, source SHA256 8abbf608b7df7dd50025af56fc7087c2ff0950b6895b9512c6dbba08bb475d33. -/

/-! Reflection covariance of the actual positive Poisson integral and
product polynomial reproduction on all four physical reflected blocks. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance

lemma diskPoisson_orientedMonomial (b:Bool) (m:ℕ) {z:ℂ} (hz:‖z‖<1):
    (∫x,(diskPoisson z x:ℂ)*circPhase (orientAngle b x)^m ∂cHaar)=
      reflectedCoord z b^m:=by
  cases b
  · simpa [orientAngle,reflectedCoord] using diskPoisson_monomial m hz
  · have h:∀x:CAngle,circPhase (-x)=conj (circPhase x) := by
      intro x; unfold circPhase; rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    have hC:=congrArg conj (diskPoisson_monomial m hz)
    rw [←integral_conj] at hC
    simpa [orientAngle,reflectedCoord,h,map_mul,map_pow] using hC

def orientNode (b:Bool×Bool) (z:CDPoint):CDPoint:=
  ![reflectedCoord (z 0) b.1,reflectedCoord (z 1) b.2]

lemma orientedPoisson_monomial {z:CDPoint} (hz:cdDisk z) (b:Bool×Bool) (m n:ℕ):
    (∫ξ:CDTorus,(productDiskPoisson z ξ:ℂ)*
      (circPhase (orientAngle b.1 (ξ 0))^m*circPhase (orientAngle b.2 (ξ 1))^n) ∂cdHaar)=
        (orientNode b z 0)^m*(orientNode b z 1)^n:=by
  let f (j:Fin 2) (x:CAngle):ℂ:=(diskPoisson (z j) x:ℂ)*
    circPhase (orientAngle (if j=0 then b.1 else b.2) x)^(if j=0 then m else n)
  have hE:(fun ξ:CDTorus=>(productDiskPoisson z ξ:ℂ)*
      (circPhase (orientAngle b.1 (ξ 0))^m*circPhase (orientAngle b.2 (ξ 1))^n))=
      fun ξ=>∏j,f j (ξ j):=by
    funext ξ
    simp [productDiskPoisson,Complex.ofReal_prod,Fin.prod_univ_two,f]
    ring
  rw [hE,cdHaar,integral_fintype_prod_eq_prod f,Fin.prod_univ_two]
  simp [f,orientNode]
  rw [diskPoisson_orientedMonomial b.1 m (hz 0),diskPoisson_orientedMonomial b.2 n (hz 1)]

theorem fejerTestPoly_orientedPoisson {z:CDPoint} (hz:cdDisk z) (N:ℕ) (b:Bool×Bool)
    (f:PairTorus→ℂ):
    (∫ξ,(productDiskPoisson z ξ:ℂ)*
       fejerTestPoly N b f (orientedCirclePoint b (ξ 0,ξ 1)) ∂cdHaar)=
      fejerTestPoly N b f (orientNode b z):=by
  have hE:(fun ξ:CDTorus=>(productDiskPoisson z ξ:ℂ)*
      fejerTestPoly N b f (orientedCirclePoint b (ξ 0,ξ 1)))=
      fun ξ=>∑i:FejerTerm N,∑j:FejerTerm N,fejerCoeff N b f i j*
        ((productDiskPoisson z ξ:ℂ)*(circPhase (orientAngle b.1 (ξ 0))^(fejerDegree i)*
          circPhase (orientAngle b.2 (ξ 1))^(fejerDegree j))):=by
    funext ξ;unfold fejerTestPoly orientedCirclePoint
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring
  have hb (s:Bool):Continuous (orientAngle s):=by cases s; exact continuous_id; exact continuous_id.neg
  have hI:∀i j:FejerTerm N,Integrable (fun ξ:CDTorus=>fejerCoeff N b f i j*
      ((productDiskPoisson z ξ:ℂ)*(circPhase (orientAngle b.1 (ξ 0))^(fejerDegree i)*
          circPhase (orientAngle b.2 (ξ 1))^(fejerDegree j)))) cdHaar:=by
    intro i j
    have h0 : Continuous (fun ξ:CDTorus=>circPhase (orientAngle b.1 (ξ 0))^fejerDegree i) :=
      (circPhase_cont.comp ((hb b.1).comp (continuous_apply 0))).pow _
    have h1 : Continuous (fun ξ:CDTorus=>circPhase (orientAngle b.2 (ξ 1))^fejerDegree j) := by
      have hX : Continuous (fun ξ:CDTorus=>ξ (1:Fin 2)) := continuous_apply _
      have hY : Continuous (fun ξ:CDTorus=>circPhase (orientAngle b.2 (ξ 1))) := circPhase_cont.comp ((hb b.2).comp hX)
      exact hY.pow (fejerDegree j)
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp (productDiskPoisson_cont hz)).mul
      (h0.mul h1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hE,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hI _ j),integral_const_mul,orientedPoisson_monomial hz]
  unfold fejerTestPoly
  apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring

end
end R466.CD

/- Original exact body: ActualCDQuiltPolynomialTests.lean, source SHA256 bec15fa6aaa3569a29e8074e5763b5cf1d60511ce2e38f12194e35312db6ef0d. -/

/-! Four actual holomorphic polynomial tests for each compressed finite
quilt: common small radial H^p moment proportional to ε² survival, and
at least one of four reflected evaluations bounded below at every node.
This is the scale-invariant negative embedding mechanism. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance

def quiltPairBump (ε:ℝ) (n:ℕ) (x:PairTorus):ℝ:=torusQuiltBump ε n ![x.1,x.2]

lemma quiltPairBump_cont (ε:ℝ) (n:ℕ):Continuous (quiltPairBump ε n):=
  (torusQuiltBump_cont _ _).comp (continuous_pi fun j=>by fin_cases j <;> fun_prop)

lemma quiltPairBump_bounds (ε:ℝ) (n:ℕ) (x:PairTorus):
    0≤quiltPairBump ε n x ∧ quiltPairBump ε n x≤1:=torusQuiltBump_mem _ _ _

lemma quiltPairBump_input (ε:ℝ) (n:ℕ):BoundedInput (fun x=>(quiltPairBump ε n x:ℂ)):=by
  refine ⟨Complex.continuous_ofReal.measurable.comp (quiltPairBump_cont _ _).measurable,1,?_⟩
  intro x
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (quiltPairBump_bounds ε n x).1] using (quiltPairBump_bounds ε n x).2

lemma quiltPairBump_moment {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) {p:ℝ} (hp:2≤p):
    (∫⁻x,ENNReal.ofReal (‖(quiltPairBump ε n x:ℂ)‖^p) ∂pairHaar)≤ENNReal.ofReal (ε^2*survival n):=by
  have hMap:=measurePreserving_finTwoArrow cHaar
  rw [←hMap.lintegral_comp (f:=fun x=>ENNReal.ofReal (‖(quiltPairBump ε n x:ℂ)‖^p)) ((((Complex.continuous_ofReal.comp (quiltPairBump_cont ε n)).measurable.norm).pow_const p).ennreal_ofReal)]
  have he:∀ξ:CDTorus,quiltPairBump ε n (MeasurableEquiv.finTwoArrow ξ)=torusQuiltBump ε n ξ:=by
    intro ξ
    unfold quiltPairBump
    congr 1
    funext j;fin_cases j <;> rfl
  let U: Set CDTorus:={ξ|0<torusQuiltBump ε n ξ}
  have hU:MeasurableSet U:=measurableSet_lt measurable_const (torusQuiltBump_cont ε n).measurable
  change (∫⁻ξ:CDTorus,ENNReal.ofReal (‖(quiltPairBump ε n (MeasurableEquiv.finTwoArrow ξ):ℂ)‖^p) ∂cdHaar)≤_
  simp_rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (torusQuiltBump_mem _ _ _).1]
  calc
    _≤∫⁻ξ,U.indicator (fun _=>1) ξ ∂cdHaar:=by
      apply lintegral_mono
      intro ξ
      by_cases hξ:ξ∈U
      · rw [indicator_of_mem hξ,←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (torusQuiltBump_mem _ _ _).1 (torusQuiltBump_mem _ _ _).2 (by linarith))
      · rw [indicator_of_notMem hξ]
        have hz:torusQuiltBump ε n ξ=0:=le_antisymm (le_of_not_gt hξ) (torusQuiltBump_mem _ _ _).1
        change ENNReal.ofReal (torusQuiltBump ε n ξ ^ p) ≤ 0
        rw [hz,Real.zero_rpow (by linarith),ENNReal.ofReal_zero]
    _=cdHaar U:=by rw [lintegral_indicator hU,lintegral_const,one_mul,Measure.restrict_apply_univ]
    _≤_:=torusQuiltBump_support_small hε hε1 n

lemma fejerTestPoly_boundary_moment {p:ℝ} (hp:2≤p):
    ∃C:ℝ,0<C ∧ ∀N>0,∀b:Bool×Bool,∀f:PairTorus→ℂ,BoundedInput f→
    (∫⁻ξ,ENNReal.ofReal (‖fejerTestPoly N b f (cdBoundaryPoint ξ)‖^p) ∂cdHaar)
      ≤ENNReal.ofReal C*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂pairHaar):=by
  obtain ⟨C,hC,hM⟩:=pairProj_moment hp
  refine ⟨C,hC,fun N hN b f hf=>?_⟩
  have hOrient:MeasurePreserving (fun x:PairTorus=>(orientAngle b.1 x.1,orientAngle b.2 x.2)) pairHaar pairHaar:=
    (orientAngle_measPres b.1).prod (orientAngle_measPres b.2)
  have hEq:MeasurePreserving (fun x:PairTorus=>![orientAngle b.1 x.1,orientAngle b.2 x.2]) pairHaar cdHaar:=by
    exact (measurePreserving_finTwoArrow cHaar).symm.comp hOrient
  rw [←hEq.lintegral_comp (f:=fun ξ=>ENNReal.ofReal (‖fejerTestPoly N b f (cdBoundaryPoint ξ)‖^p)) (by
    exact (((fejerTestPoly_continuous N b f).comp (continuous_pi fun j=>circPhase_cont.comp (continuous_apply j))).measurable.norm.pow_const _).ennreal_ofReal)]
  have he:∀x:PairTorus,cdBoundaryPoint ![orientAngle b.1 x.1,orientAngle b.2 x.2]=orientedCirclePoint b x:=by
    intro x;funext j;fin_cases j <;> rfl
  change (∫⁻x:PairTorus,ENNReal.ofReal (‖fejerTestPoly N b f (cdBoundaryPoint ![orientAngle b.1 x.1,orientAngle b.2 x.2])‖^p) ∂pairHaar)≤_
  simp_rw [he,fejerTestPoly_boundary hN b hf]
  exact hM N hN b f hf

/-- Complete finite-polynomial test statement for the actual compressed
quilt. The analytic outputs are genuine globally differentiable
functions; the p-moment bound holds at every radial radius. -/
theorem quilt_polynomial_tests {p:ℝ} (hp:2≤p):
    ∃C:ℝ,0<C ∧ ∀ε:ℝ,0<ε→ε≤1/16→∀n:ℕ,
      ∃P:(Bool×Bool)→CDPoint→ℂ,
        (∀b,Differentiable ℂ (P b)) ∧
        (∀ (b:Bool×Bool) (r:ℝ), 0 < r → r < 1 →(∫⁻ξ,ENNReal.ofReal (‖P b (radCDPoint r ξ)‖^p) ∂cdHaar)
          ≤ENNReal.ofReal (C*ε^2*survival n)) ∧
        (∀l:QuiltLabel n,∃b:Bool×Bool,1/1250≤‖P b (orientNode b (quiltNode ε (1/4) n l))‖):=by
  obtain ⟨C,hC,hM⟩:=fejerTestPoly_boundary_moment hp
  refine ⟨C,hC,?_⟩
  intro ε hε hε1 n
  let u:=quiltPairBump ε n
  let f:PairTorus→ℂ:=fun x=>(u x:ℂ)
  have hf:BoundedInput f:=quiltPairBump_input _ _
  obtain ⟨N,hN,hApprox⟩:=pairRealSmoothing_uniform (quiltPairBump_cont ε n) (η:=1/1250) (by norm_num)
  let P:=fun b=>fejerTestPoly N b f
  refine ⟨P,fun b=>fejerTestPoly_differentiable _ _ _,?_,?_⟩
  · intro b r hr hr1
    have hB:=hM N hN b f hf
    have hIn:=quiltPairBump_moment hε hε1 n hp
    have hR:=fejerTestPoly_radial_moment hr.le hr1 (show 1≤p by linarith) N b f
    have hR1:Integrable (fun ξ=>‖P b (radCDPoint r ξ)‖^p) cdHaar:=
      (((fejerTestPoly_continuous _ _ _).comp (continuous_pi fun j=>continuous_const.mul
        (circPhase_cont.comp (continuous_apply j)))).norm.rpow_const (fun _=>Or.inr (by linarith))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hR2:Integrable (fun ξ=>‖P b (cdBoundaryPoint ξ)‖^p) cdHaar:=
      (((fejerTestPoly_continuous _ _ _).comp (continuous_pi fun j=>circPhase_cont.comp
        (continuous_apply j))).norm.rpow_const (fun _=>Or.inr (by linarith))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [←ofReal_integral_eq_lintegral_ofReal hR1 (ae_of_all _ fun ξ=>Real.rpow_nonneg (norm_nonneg _) _)]
    apply (ENNReal.ofReal_le_ofReal hR).trans
    rw [ofReal_integral_eq_lintegral_ofReal hR2 (ae_of_all _ fun ξ=>Real.rpow_nonneg (norm_nonneg _) _)]
    apply hB.trans
    rw [show C*ε^2*survival n=C*(ε^2*survival n) by ring,ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' le_rfl hIn
  · intro l
    let z:=quiltNode ε (1/4) n l
    have hz:cdDisk z:=fun j=>by unfold z quiltNode;rw [quiltCoord_norm];exact (coordRadius_range hε (by linarith) _).2
    let V:=fun ξ:CDTorus=>pairRealSmoothing N u (ξ 0,ξ 1)
    have hV:∀ξ,torusQuiltBump ε n ξ-1/1250≤V ξ:=by
      intro ξ
      have h:=hApprox (ξ 0,ξ 1)
      have he:u (ξ 0,ξ 1)=torusQuiltBump ε n ξ:=by unfold u quiltPairBump; congr 1; funext j;fin_cases j <;> rfl
      change |V ξ-u (ξ 0,ξ 1)|<1/1250 at h
      rw [he] at h
      exact by linarith [(abs_lt.mp h).1]
    have hEq:∀ξ,(V ξ:ℂ)=(∑b:Bool×Bool,P b (orientedCirclePoint b (ξ 0,ξ 1)))/4:=by
      intro ξ
      change (pairRealSmoothing N u (ξ 0,ξ 1):ℂ)=_
      have he : ∀b, P b (orientedCirclePoint b (ξ 0,ξ 1))=pairProj b N f (ξ 0,ξ 1) :=
        fun b=>fejerTestPoly_boundary hN b hf (ξ 0,ξ 1)
      simp_rw [he]
      exact (pairProj_four_sum N (quiltPairBump_cont ε n) (ξ 0,ξ 1)).symm
    have hVC:Continuous V:=by
      have he:V=fun ξ=>((∑b:Bool×Bool,P b (orientedCirclePoint b (ξ 0,ξ 1)))/4).re:=by
        funext ξ;rw [←hEq];simp
      rw [he]
      have hOrient:∀b:Bool,Continuous (orientAngle b):=by intro b;cases b; exact continuous_id; exact continuous_id.neg
      apply continuous_re.comp
      apply Continuous.div_const
      exact continuous_finsetSum _ (fun b _=>(fejerTestPoly_continuous _ _ _).comp
        (continuous_pi fun j=>by fin_cases j <;> exact circPhase_cont.comp ((hOrient _).comp (continuous_apply _))))
    have hL:1/1250≤∫ξ,productDiskPoisson z ξ*V ξ ∂cdHaar:=by
      have hK:=torusQuilt_poisson_lower hε hε1 n l
      have hP:=productDiskPoisson_cont hz
      have hInt:(Integrable (fun ξ=>productDiskPoisson z ξ*(torusQuiltBump ε n ξ-1/1250)) cdHaar):=
        (hP.mul ((torusQuiltBump_cont ε n).sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hh:=integral_mono hInt ((hP.mul hVC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun ξ=>mul_le_mul_of_nonneg_left (hV ξ) (productDiskPoisson_nonneg hz _))
      simp_rw [mul_sub] at hh
      have h1 : Integrable (fun ξ=>productDiskPoisson z ξ*torusQuiltBump ε n ξ) cdHaar :=
        (hP.mul (torusQuiltBump_cont ε n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun ξ=>productDiskPoisson z ξ*(1/1250:ℝ)) cdHaar :=
        (hP.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_sub h1 h2,integral_mul_const,productDiskPoisson_mass hz,one_mul] at hh
      change 1/625≤∫ξ,productDiskPoisson z ξ*torusQuiltBump ε n ξ ∂cdHaar at hK
      change _≤∫ξ,productDiskPoisson z ξ*V ξ ∂cdHaar at hh
      linarith
    have hInt:∀b:Bool×Bool,Integrable (fun ξ=>(productDiskPoisson z ξ:ℂ)*P b (orientedCirclePoint b (ξ 0,ξ 1))) cdHaar:=by
      intro b
      have hh:∀s:Bool,Continuous (orientAngle s):=by intro s;cases s; exact continuous_id; exact continuous_id.neg
      have hOr : Continuous (fun ξ:CDTorus=>orientedCirclePoint b (ξ 0,ξ 1)) := by
        apply continuous_pi
        intro j
        fin_cases j
        · exact circPhase_cont.comp ((hh b.1).comp (continuous_apply 0))
        · exact circPhase_cont.comp ((hh b.2).comp (continuous_apply 1))
      exact ((Complex.continuous_ofReal.comp (productDiskPoisson_cont hz)).mul
        ((fejerTestPoly_continuous N b f).comp hOr)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hAvg:(∑b:Bool×Bool,P b (orientNode b z))/4=
       ((∫ξ,productDiskPoisson z ξ*V ξ ∂cdHaar):ℂ):=by
      change _=∫ξ,(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ) ∂cdHaar
      simp_rw [hEq,←mul_div_assoc,Finset.mul_sum]
      rw [integral_div,integral_finsetSum _ (fun b _=>hInt b)]
      have hPO : ∀b, (∫ξ,(productDiskPoisson z ξ:ℂ)*P b (orientedCirclePoint b (ξ 0,ξ 1)) ∂cdHaar)=P b (orientNode b z) :=
        fun b=>fejerTestPoly_orientedPoisson hz N b f
      simp_rw [hPO]
    by_contra hn
    push_neg at hn
    have hSum:‖∑b:Bool×Bool,P b (orientNode b z)‖<4*(1/1250):=by
      apply (norm_sum_le _ _).trans_lt
      have hh:=Finset.sum_lt_sum_of_nonempty (f:=fun b:Bool×Bool=>‖P b (orientNode b z)‖)
        (g:=fun _=>1/1250) Finset.univ_nonempty (fun b _=>hn b)
      simpa [Fintype.card_prod] using hh
    have hIC : Integrable (fun ξ:CDTorus=>(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ)) cdHaar :=
      ((Complex.continuous_ofReal.comp (productDiskPoisson_cont hz)).mul
        (Complex.continuous_ofReal.comp hVC)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRe : (∫ξ,(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ) ∂cdHaar).re =
        ∫ξ,productDiskPoisson z ξ*V ξ ∂cdHaar := by
      have hh : (∫ξ,((productDiskPoisson z ξ:ℂ)*(V ξ:ℂ)).re ∂cdHaar)=
          (∫ξ,(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ) ∂cdHaar).re := integral_re hIC
      rw [←hh]
      apply integral_congr_ae
      filter_upwards with ξ
      simp [Complex.mul_re]
    have hL' : (∫ξ,productDiskPoisson z ξ*V ξ ∂cdHaar) ≤
        ‖(∑b:Bool×Bool,P b (orientNode b z))/4‖ := by
      rw [←hRe]
      change (∫ξ,(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ) ∂cdHaar).re ≤ _
      change _= (∫ξ,(productDiskPoisson z ξ:ℂ)*(V ξ:ℂ) ∂cdHaar) at hAvg
      rw [←hAvg]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [norm_div,Complex.norm_ofNat] at hL'
    linarith

end
end R466.CD

/- Original exact body: ActualCDNoEmbedding.lean, source SHA256 1a9760e58deee4c00ae5244e7da530c7c484059f33e7c6366e9b88d9c784a4d3. -/

/-! Actual countably infinite compressed symmetric quilt has no Hardy
embedding, even when tested only by globally holomorphic polynomials.
All positive real exponents follow from the power tests. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

def cdHardyPower (p:ℝ) (f:CDPoint→ℂ):ℝ≥0∞ :=
  ⨆ (r:ℝ) (_:0<r) (_:r<1),∫⁻ξ,ENNReal.ofReal (‖f (radCDPoint r ξ)‖^p) ∂cdHaar

def cdEmbedding (z:QuiltIndex→CDPoint) (p C:ℝ):Prop:=
  ∀f:CDPoint→ℂ,Differentiable ℂ f→cdHardyPower p f<⊤→
    (∑'i,ENNReal.ofReal (cdWeight (z i))*ENNReal.ofReal (‖f (z i)‖^p))≤
      ENNReal.ofReal C*cdHardyPower p f

def boolSigns (b:Bool×Bool):Fin 2→Bool:=![b.1,b.2]

lemma selectedQuilt_oriented (L:ℕ) (hL:2≤L) (n:ℕ) (l:QuiltLabel n) (b:Bool×Bool):
    selectedQuilt L hL ⟨n,(l,boolSigns b)⟩=
      orientNode b (quiltNode (selectedScale L hL n) (1/4) n l):=by
  funext j;fin_cases j <;> rfl

lemma selectedQuilt_block_weight (L:ℕ) (hL:2≤L) (n:ℕ) (l:QuiltLabel n) (b:Bool×Bool):
    cdWeight (selectedQuilt L hL ⟨n,(l,boolSigns b)⟩)=
      (selectedScale L hL n/2)^2*(2:ℝ)⁻¹^remainingDepth n:=
  symmetricQuilt_weight (selectedScale_range L hL _).1 (selectedScale_range L hL _).2 _ _

lemma quiltSelected_totalWeight (L:ℕ) (hL:2≤L) (n:ℕ) (b:QuiltLabel n→Bool×Bool):
    ∑l:QuiltLabel n,cdWeight (selectedQuilt L hL ⟨n,(l,boolSigns (b l))⟩)=
      (selectedScale L hL n/2)^2:=by
  simp_rw [selectedQuilt_block_weight]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,quiltLabel_card,Nat.cast_pow,
    Nat.cast_ofNat,inv_pow]
  have h:(2:ℝ)^remainingDepth n≠0:=by positivity
  field_simp <;> ring

theorem selectedQuilt_no_embedding_big (L:ℕ) (hL:2≤L) {p:ℝ} (hp:2≤p) {C:ℝ} (hC:0<C):
    ¬cdEmbedding (selectedQuilt L hL) p C:=by
  intro hEmb
  obtain ⟨K,hK,hTest⟩:=quilt_polynomial_tests hp
  let u:ℝ:=(1/1250:ℝ)^p
  have hu:0<u:=by unfold u; positivity
  obtain ⟨n,hn⟩:=exists_nat_gt (64*C*K/u)
  have hS:16*C*K*survival n<u:=by
    have hSur:=survival_le n
    have hn':0<(n:ℝ)+4:=by positivity
    have hN:64*C*K<u*((n:ℝ)+4):=by
      have hh:64*C*K<u*(n:ℝ):=by
        have hh := (div_lt_iff₀ hu).mp hn
        linarith
      nlinarith
    have h1:=mul_le_mul_of_nonneg_left hSur (show 0≤16*C*K by positivity)
    calc
      _≤16*C*K*(4/((n:ℝ)+4)):=h1
      _=(64*C*K)/((n:ℝ)+4):=by ring
      _<u:=(div_lt_iff₀ hn').mpr (by simpa [mul_comm] using hN)
  let ε:=selectedScale L hL n
  have hε:0<ε:=(selectedScale_range L hL n).1
  have hε1:ε≤1/16:=(selectedScale_range L hL n).2
  obtain ⟨P,hDiff,hMoment,hEval⟩:=hTest ε hε hε1 n
  choose b hb using hEval
  have hH:∀t,cdHardyPower p (P t)≤ENNReal.ofReal (K*ε^2*survival n):=by
    intro t
    unfold cdHardyPower
    exact iSup_le fun r=>iSup_le fun hr=>iSup_le fun hr1=>hMoment t r hr hr1
  have hE:∀t,(∑'i,ENNReal.ofReal (cdWeight (selectedQuilt L hL i))*
      ENNReal.ofReal (‖P t (selectedQuilt L hL i)‖^p))≤ENNReal.ofReal (C*K*ε^2*survival n):=by
    intro t
    apply (hEmb _ (hDiff t) (lt_of_le_of_lt (hH t) ENNReal.ofReal_lt_top)).trans
    calc
      _≤ENNReal.ofReal C*ENNReal.ofReal (K*ε^2*survival n):=mul_le_mul' le_rfl (hH t)
      _=_:=by rw [←ENNReal.ofReal_mul hC.le];congr 1;ring
  let Z (l:QuiltLabel n) (t:Bool×Bool):QuiltIndex:=⟨n,(l,boolSigns t)⟩
  let v (l:QuiltLabel n) (t:Bool×Bool):ℝ≥0∞:=
    ENNReal.ofReal (cdWeight (selectedQuilt L hL (Z l t)))*
      ENNReal.ofReal (‖P t (selectedQuilt L hL (Z l t))‖^p)
  have hZinj (t:Bool×Bool):Function.Injective (fun l=>Z l t):=by
    intro a b he
    have hh:=eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact congrArg Prod.fst hh
  have hUpper:∀t,(∑l,v l t)≤ENNReal.ofReal (C*K*ε^2*survival n):=by
    intro t
    apply le_trans _ (hE t)
    exact (tsum_fintype (f:=fun l=>v l t)).symm.le.trans
      (tsum_comp_le_tsum_of_injective (hZinj t) (fun i=>ENNReal.ofReal (cdWeight (selectedQuilt L hL i))* ENNReal.ofReal (‖P t (selectedQuilt L hL i)‖^p)))
  have hLower:∀l,ENNReal.ofReal (cdWeight (selectedQuilt L hL (Z l (b l)))*u)≤v l (b l):=by
    intro l
    unfold v
    rw [←ENNReal.ofReal_mul (cdWeight_pos (selectedQuilt_disk L hL _)).le]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (cdWeight_pos (selectedQuilt_disk L hL _)).le
    unfold u Z
    rw [selectedQuilt_oriented]
    exact Real.rpow_le_rpow (by norm_num) (hb l) (by linarith)
  have hSum:ENNReal.ofReal ((ε/2)^2*u)≤ENNReal.ofReal (4*(C*K*ε^2*survival n)):=by
    calc
      _=∑l:QuiltLabel n,ENNReal.ofReal (cdWeight (selectedQuilt L hL (Z l (b l)))*u):=by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun l _=>mul_nonneg (cdWeight_pos (selectedQuilt_disk L hL _)).le hu.le),
          ←Finset.sum_mul,quiltSelected_totalWeight L hL n b]
      _≤∑l,v l (b l):=Finset.sum_le_sum (fun l _=>hLower l)
      _≤∑l:QuiltLabel n,∑t:Bool×Bool,v l t:=
        Finset.sum_le_sum (fun l _=>Finset.single_le_sum (fun t _=>by positivity) (Finset.mem_univ (b l)))
      _=∑t:Bool×Bool,∑l,v l t:=Finset.sum_comm
      _≤∑t:Bool×Bool,ENNReal.ofReal (C*K*ε^2*survival n):=Finset.sum_le_sum (fun t _=>hUpper t)
      _=_:=by simp [Finset.sum_const,Fintype.card_prod,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  have hNon:0≤4*(C*K*ε^2*survival n):=by positivity [(survival_mem n).1]
  have hR:((ε/2)^2*u)≤4*(C*K*ε^2*survival n):=(ENNReal.ofReal_le_ofReal_iff hNon).mp hSum
  have hh:=mul_le_mul_of_nonneg_right hS.le (sq_nonneg ε)
  have hStrict:=mul_lt_mul_of_pos_right hS (sq_pos_of_pos hε)
  nlinarith

lemma cdHardyPower_pow (p:ℝ) (k:ℕ) (f:CDPoint→ℂ):
    cdHardyPower p (fun z=>f z^k)=cdHardyPower ((k:ℝ)*p) f:=by
  unfold cdHardyPower
  simp_rw [norm_pow,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]

theorem selectedQuilt_no_embedding (L:ℕ) (hL:2≤L) {p:ℝ} (hp:0<p) {C:ℝ} (hC:0<C):
    ¬cdEmbedding (selectedQuilt L hL) p C:=by
  intro h
  obtain ⟨k,hk⟩:=exists_nat_gt (2/p)
  have hkP:2≤(k:ℝ)*p:=le_of_lt ((div_lt_iff₀ hp).mp hk)
  apply selectedQuilt_no_embedding_big L hL hkP hC
  intro f hf hF
  have hPow:=h (fun z=>f z^k) (hf.pow k) (by rwa [cdHardyPower_pow])
  simpa [cdHardyPower_pow,norm_pow,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)] using hPow

end
end R466.CD
