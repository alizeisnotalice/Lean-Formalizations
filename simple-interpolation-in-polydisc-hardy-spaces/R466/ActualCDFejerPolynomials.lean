module

public import R466.ActualCDFejerProjectionBound
public import R466.ActualCDPoissonQuiltTest
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/- Original exact body: ActualCDFejerApprox.lean, source SHA256 ef4e0d9b804247ff8677e03bc1c075a2950513e73f485188110fbb3d9531aaa4. -/

/-! True Fejér approximate identity at every angle with a quantitative
uniform tail. Both Fourier signs use the same actual p-moment bound. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate ENNReal Topology
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

lemma phase_zero_lower (y:CAngle) : 4*dist y 0≤‖1-circPhase y‖:=by
  let e:=AddCircle.equivIco (1:ℝ) (-1/2)
  let t:ℝ:=(e y).val
  have ht:(t:CAngle)=y:=e.symm_apply_apply _
  have hmem:t∈Ico (-1/2:ℝ) ((-1/2:ℝ)+1):=(e y).property
  have hb:|t|≤1/2:=abs_le.mpr ⟨by linarith [hmem.1],by linarith [hmem.2]⟩
  have hd:dist y 0=|t|:=by
    rw [dist_zero_right,←ht,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using hb)]
  have h:=nodePhase_chord_lower (x:=t) (y:=0) (by simpa using hb)
  rw [hd,←ht,norm_sub_rev]
  simpa [nodePhase_eq_circle,circPhase] using h

lemma fejerSmoothing_change (N:ℕ) (f:CAngle→ℝ) (x:CAngle):
    fejerSmoothing N f x=∫y,fejerReal N y*f (x-y) ∂cHaar:=by
  unfold fejerSmoothing
  let G:CAngle→ℝ:=fun y=>fejerReal N (x-y)*f y
  have he:(fun y=>G (x-y))=fun y=>fejerReal N y*f (x-y):=by
    funext y; simp [G]
  rw [←he,show (fun y=>G (x-y))=fun y=>G (x+ -y) by funext y;rw [sub_eq_add_neg]]
  change (∫y,G y ∂cHaar)=∫y,G (x+ -y) ∂cHaar
  calc
    _=(∫y,G (x+y) ∂cHaar):=(integral_add_left_eq_self (μ:=cHaar) G x).symm
    _=_:=(integral_neg_eq_self (fun y=>G (x+y)) cHaar).symm

/-- One common bound for an entire equicontinuous family, so it applies
in both coordinates of the actual product torus. -/
theorem fejer_uniform_modulus {f:CAngle→ℝ} (hf:Continuous f) {C η δ:ℝ}
    (hC:0≤C) (hB:∀x,|f x|≤C) (hη:0<η) (hδ:0<δ)
    (hMod:∀x y,dist x y<δ→|f x-f y|≤η)
    {N:ℕ} (hN:0<N):
    ∀x,|fejerSmoothing N f x-f x|≤η+8*C/((N:ℝ)*(4*δ)^2):=by
  intro x
  have hN':0<(N:ℝ):=by exact_mod_cast hN
  have hInt:Integrable (fun y=>fejerReal N y*(f (x-y)-f x)) cHaar:=
    ((fejerReal_cont N).mul ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE:fejerSmoothing N f x-f x=∫y,fejerReal N y*(f (x-y)-f x) ∂cHaar:=by
    rw [fejerSmoothing_change]
    simp_rw [mul_sub]
    have h1 : Integrable (fun y:CAngle=>fejerReal N y*f (x-y)) cHaar :=
      ((fejerReal_cont N).mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun y:CAngle=>fejerReal N y*f x) cHaar :=
      ((fejerReal_cont N).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub h1 h2,integral_mul_const,fejerReal_mass hN,one_mul]
  let B:=8*C/((N:ℝ)*(4*δ)^2)
  have hPoint:∀y,|fejerReal N y*(f (x-y)-f x)|≤η*fejerReal N y+B:=by
    intro y
    rw [abs_mul,abs_of_nonneg (fejerReal_nonneg _ _),mul_comm (fejerReal N y)]
    by_cases hy:dist y 0<δ
    · have he:dist (x-y) x=dist y 0:=by
        rw [dist_eq_norm,dist_zero_right,show x-y-x= -y by abel,norm_neg]
      have h:=hMod _ _ (by rwa [he])
      exact (mul_le_mul_of_nonneg_right h (fejerReal_nonneg _ _)).trans
        (le_add_of_nonneg_right (by unfold B; positivity))
    · have hd:δ≤dist y 0:=le_of_not_gt hy
      have hK:0<‖1-circPhase y‖:=by linarith [phase_zero_lower y]
      have hLower:4*δ≤‖1-circPhase y‖:=by linarith [phase_zero_lower y]
      have h:=fejerReal_away hN y hK
      have hUpper:fejerReal N y≤4/((N:ℝ)*(4*δ)^2):=
        h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLower _) hN'.le))
      have hF:|f (x-y)-f x|≤2*C:=
        (abs_sub _ _).trans (by linarith [hB (x-y),hB x])
      calc
        _≤(2*C)*(4/((N:ℝ)*(4*δ)^2)):=mul_le_mul hF hUpper (fejerReal_nonneg _ _) (by positivity)
        _=B:=by unfold B; ring
        _≤_:=le_add_of_nonneg_left (mul_nonneg hη.le (fejerReal_nonneg N y))
  rw [hE]
  calc
    _≤∫y,|fejerReal N y*(f (x-y)-f x)| ∂cHaar:=abs_integral_le_integral_abs
    _≤∫y,η*fejerReal N y+B ∂cHaar:=
      integral_mono (by simpa [Real.norm_eq_abs] using hInt.norm)
        ((((fejerReal_cont N).const_mul η).add continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hPoint
    _=_:=by
      rw [integral_add (((fejerReal_cont N).const_mul η).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _),integral_const_mul,fejerReal_mass hN,integral_const]
      simp [Measure.real,B]

def signedFejer (b:Bool) (N:ℕ) (f:CAngle→ℂ) (x:CAngle):ℂ:=
  if b then conj (fejerOperator N (fun y=>conj (f y)) x) else fejerOperator N f x

lemma signedFejer_bound {N:ℕ} (hN:0<N) (b:Bool) {f:CAngle→ℂ} (hf:BoundedInput f):
    BoundedInput (signedFejer b N f):=by
  cases b
  · exact fejerOperator_bound hN hf
  · obtain ⟨hm,C,hC⟩:=hf
    have hF:BoundedInput (fun x=>conj (f x)):=⟨continuous_conj.measurable.comp hm,C,by simpa using hC⟩
    obtain ⟨hm',C',hC'⟩:=fejerOperator_bound hN hF
    exact ⟨continuous_conj.measurable.comp hm',C',fun x=>by change ‖conj (fejerOperator N (fun y=>conj (f y)) x)‖≤C'; simpa only [norm_conj] using hC' x⟩

theorem signedFejer_moment {p:ℝ} (hp:2≤p):
    ∃C:ℝ,0<C ∧ ∀N>0,∀b:Bool,∀f:CAngle→ℂ,BoundedInput f→
      (∫⁻x,ENNReal.ofReal (‖signedFejer b N f x‖^p) ∂cHaar) ≤
        ENNReal.ofReal C*∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂cHaar:=by
  obtain ⟨C,hC,hF⟩:=fejerOperator_real_exponent hp
  refine ⟨C,hC,fun N hN b f hf=>?_⟩
  cases b
  · simpa [signedFejer] using hF N hN f hf
  · obtain ⟨hm,K,hK⟩:=hf
    have hM:BoundedInput (fun x=>conj (f x)):=⟨continuous_conj.measurable.comp hm,K,by simpa using hK⟩
    simpa [signedFejer,norm_conj] using hF N hN _ hM

def signedKernel (b:Bool) (N:ℕ) (x:CAngle):ℂ:=
  if b then conj (fejerAnalytic N x) else fejerAnalytic N x

lemma signedKernel_cont (b:Bool) (N:ℕ):Continuous (signedKernel b N):=by
  cases b
  · exact fejerAnalytic_cont N
  · exact continuous_conj.comp (fejerAnalytic_cont N)

lemma signedFejer_integral (b:Bool) (N:ℕ) {f:CAngle→ℂ} (hf:BoundedInput f) (x:CAngle):
    signedFejer b N f x=∫y,signedKernel b N (x-y)*f y ∂cHaar:=by
  cases b
  · rfl
  · obtain ⟨hm,C,hC⟩:=hf
    have hF:BoundedInput (fun x=>conj (f x)):=⟨continuous_conj.measurable.comp hm,C,by simpa using hC⟩
    simp only [signedFejer,signedKernel,if_true,fejerOperator]
    rw [←integral_conj]
    simp [map_mul]

lemma signedKernel_sum (N:ℕ) (x:CAngle):
    (signedKernel false N x+signedKernel true N x)/2=(fejerReal N x:ℂ):=by
  change (fejerAnalytic N x + conj (fejerAnalytic N x))/2=(fejerReal N x:ℂ)
  rw [Complex.add_conj,fejer_real_part]
  push_cast
  ring

end
end R466.CD

/- Original exact body: ActualCDTwoFejer.lean, source SHA256 50078bdc1c5426a3084a0e3f56efaba7adeb747b313284ea3d83fc330b1f758c. -/

/-! The actual product of the two signed finite Fejér projections.
Uses genuine product Haar Fubini and the one-dimensional verified-pending
moment estimates. No tensor-operator norm premise is introduced. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate ENNReal Topology
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

abbrev PairTorus := CAngle×CAngle
abbrev pairHaar : Measure PairTorus:=cHaar.prod cHaar

def pairFirst (b:Bool) (N:ℕ) (f:PairTorus→ℂ) (x:PairTorus):ℂ:=
  signedFejer b N (fun y=>f (y,x.2)) x.1

def pairSecond (b:Bool) (N:ℕ) (f:PairTorus→ℂ) (x:PairTorus):ℂ:=
  signedFejer b N (fun y=>f (x.1,y)) x.2

def pairProj (b:Bool×Bool) (N:ℕ) (f:PairTorus→ℂ):PairTorus→ℂ:=
  pairFirst b.1 N (pairSecond b.2 N f)

lemma pairSlice_first_bound {f:PairTorus→ℂ} (hf:BoundedInput f) (x:CAngle):
    BoundedInput (fun y=>f (y,x)):=by
  obtain ⟨hm,C,hC⟩:=hf
  exact ⟨hm.comp (measurable_id.prodMk measurable_const),C,fun _=>hC _⟩

lemma pairSlice_second_bound {f:PairTorus→ℂ} (hf:BoundedInput f) (x:CAngle):
    BoundedInput (fun y=>f (x,y)):=by
  obtain ⟨hm,C,hC⟩:=hf
  exact ⟨hm.comp (measurable_const.prodMk measurable_id),C,fun _=>hC _⟩

lemma pairFirst_integral (b:Bool) (N:ℕ) {f:PairTorus→ℂ} (hf:BoundedInput f) (x:PairTorus):
    pairFirst b N f x=∫y,signedKernel b N (x.1-y)*f (y,x.2) ∂cHaar :=
  signedFejer_integral b N (pairSlice_first_bound hf _) _

lemma pairSecond_integral (b:Bool) (N:ℕ) {f:PairTorus→ℂ} (hf:BoundedInput f) (x:PairTorus):
    pairSecond b N f x=∫y,signedKernel b N (x.2-y)*f (x.1,y) ∂cHaar :=
  signedFejer_integral b N (pairSlice_second_bound hf _) _

lemma pairFirst_bounded (b:Bool) (N:ℕ) {f:PairTorus→ℂ} (hf:BoundedInput f):
    BoundedInput (pairFirst b N f):=by
  have hM:Measurable (fun w:PairTorus×CAngle=>signedKernel b N (w.1.1-w.2)*f (w.2,w.1.2)):=by
    exact ((signedKernel_cont b N).measurable.comp (measurable_fst.fst.sub measurable_snd)).mul
      (hf.1.comp (measurable_snd.prodMk measurable_fst.snd))
  obtain ⟨hm,C,hC⟩:=hf
  obtain ⟨D,hD⟩:=(isCompact_range (signedKernel_cont b N).norm).isBounded.bddAbove
  refine ⟨?_,max D 0*max C 0,?_⟩
  · have he : pairFirst b N f = fun x=>∫y,signedKernel b N (x.1-y)*f (y,x.2) ∂cHaar :=
      funext (fun x=>pairFirst_integral b N ⟨hm,C,hC⟩ x)
    rw [he]
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  · intro x
    rw [pairFirst_integral b N ⟨hm,C,hC⟩]
    have hMass : cHaar.real univ = 1 := by simp [Measure.real]
    conv_rhs => rw [←mul_one (max D 0*max C 0),←hMass]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul ((hD ⟨x.1-y,rfl⟩).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)

lemma pairSecond_bounded (b:Bool) (N:ℕ) {f:PairTorus→ℂ} (hf:BoundedInput f):
    BoundedInput (pairSecond b N f):=by
  have hM:Measurable (fun w:PairTorus×CAngle=>signedKernel b N (w.1.2-w.2)*f (w.1.1,w.2)):=by
    exact ((signedKernel_cont b N).measurable.comp (measurable_fst.snd.sub measurable_snd)).mul
      (hf.1.comp (measurable_fst.fst.prodMk measurable_snd))
  obtain ⟨hm,C,hC⟩:=hf
  obtain ⟨D,hD⟩:=(isCompact_range (signedKernel_cont b N).norm).isBounded.bddAbove
  refine ⟨?_,max D 0*max C 0,?_⟩
  · have he : pairSecond b N f = fun x=>∫y,signedKernel b N (x.2-y)*f (x.1,y) ∂cHaar :=
      funext (fun x=>pairSecond_integral b N ⟨hm,C,hC⟩ x)
    rw [he]
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  · intro x
    rw [pairSecond_integral b N ⟨hm,C,hC⟩]
    have hMass : cHaar.real univ = 1 := by simp [Measure.real]
    conv_rhs => rw [←mul_one (max D 0*max C 0),←hMass]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul ((hD ⟨x.2-y,rfl⟩).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)

set_option maxHeartbeats 1500000 in
theorem pairProj_moment {p:ℝ} (hp:2≤p):
    ∃C:ℝ,0<C ∧ ∀N>0,∀b:Bool×Bool,∀f:PairTorus→ℂ,BoundedInput f→
      (∫⁻x,ENNReal.ofReal (‖pairProj b N f x‖^p) ∂pairHaar) ≤
        ENNReal.ofReal C*∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂pairHaar:=by
  obtain ⟨K,hK,hM⟩:=signedFejer_moment hp
  refine ⟨K^2,by positivity,fun N hN b f hf=>?_⟩
  have h1:∀b:Bool,∀g:PairTorus→ℂ,BoundedInput g→
      (∫⁻x,ENNReal.ofReal (‖pairFirst b N g x‖^p) ∂pairHaar) ≤
        ENNReal.ofReal K*∫⁻x,ENNReal.ofReal (‖g x‖^p) ∂pairHaar:=by
    intro b g hg
    rw [lintegral_prod_symm,lintegral_prod_symm]
    · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro y
      change (∫⁻x,ENNReal.ofReal (‖signedFejer b N (fun a=>g (a,y)) x‖^p) ∂cHaar) ≤ _
      exact hM N hN b (fun a=>g (a,y)) (pairSlice_first_bound hg y)
    · exact (hg.1.norm.pow_const _).ennreal_ofReal.aemeasurable
    · exact ((pairFirst_bounded b N hg).1.norm.pow_const _).ennreal_ofReal.aemeasurable
  have h2:∀b:Bool,∀g:PairTorus→ℂ,BoundedInput g→
      (∫⁻x,ENNReal.ofReal (‖pairSecond b N g x‖^p) ∂pairHaar) ≤
        ENNReal.ofReal K*∫⁻x,ENNReal.ofReal (‖g x‖^p) ∂pairHaar:=by
    intro b g hg
    rw [lintegral_prod,lintegral_prod]
    · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      change (∫⁻y,ENNReal.ofReal (‖signedFejer b N (fun a=>g (x,a)) y‖^p) ∂cHaar) ≤ _
      exact hM N hN b (fun a=>g (x,a)) (pairSlice_second_bound hg x)
    · exact (hg.1.norm.pow_const _).ennreal_ofReal.aemeasurable
    · exact ((pairSecond_bounded b N hg).1.norm.pow_const _).ennreal_ofReal.aemeasurable
  unfold pairProj
  apply (h1 _ _ (pairSecond_bounded _ _ hf)).trans
  have hh := mul_le_mul' (le_refl (ENNReal.ofReal K)) (h2 b.2 f hf)
  simpa [←mul_assoc,←ENNReal.ofReal_mul hK.le,pow_two] using hh

lemma pairProj_integral (b:Bool×Bool) (N:ℕ) {f:PairTorus→ℂ} (hf:BoundedInput f) (x:PairTorus):
    pairProj b N f x=∫y,signedKernel b.1 N (x.1-y.1)*signedKernel b.2 N (x.2-y.2)*f y ∂pairHaar:=by
  unfold pairProj
  rw [pairFirst_integral b.1 N (pairSecond_bounded b.2 N hf)]
  simp_rw [pairSecond_integral b.2 N hf,←integral_const_mul,mul_assoc]
  have hI:Integrable (fun y:PairTorus=>signedKernel b.1 N (x.1-y.1)*signedKernel b.2 N (x.2-y.2)*f y) pairHaar:=by
    obtain ⟨K,hK⟩:=(isCompact_range (signedKernel_cont b.1 N).norm).isBounded.bddAbove
    obtain ⟨L,hL⟩:=(isCompact_range (signedKernel_cont b.2 N).norm).isBounded.bddAbove
    obtain ⟨hm,C,hC⟩:=hf
    have h1 : Measurable (fun y:PairTorus=>signedKernel b.1 N (x.1-y.1)) :=
      (signedKernel_cont b.1 N).measurable.comp (measurable_const.sub measurable_fst)
    have h2 : Measurable (fun y:PairTorus=>signedKernel b.2 N (x.2-y.2)) :=
      (signedKernel_cont b.2 N).measurable.comp (measurable_const.sub measurable_snd)
    refine Integrable.of_bound ((h1.mul h2).mul hm).aestronglyMeasurable (max K 0*max L 0*max C 0) (ae_of_all _ fun y=>?_ )
    simp only [norm_mul]
    gcongr
    · exact (hK ⟨_,rfl⟩).trans (le_max_left _ _)
    · exact (hL ⟨_,rfl⟩).trans (le_max_left _ _)
    · exact (hC _).trans (le_max_left _ _)
  simp_rw [←mul_assoc (signedKernel b.1 N _) _ _]
  exact (integral_prod _ hI).symm

def pairRealSmoothing (N:ℕ) (f:PairTorus→ℝ) (x:PairTorus):ℝ:=
  ∫y,fejerReal N (x.1-y.1)*fejerReal N (x.2-y.2)*f y ∂pairHaar

lemma pairProj_four_sum (N:ℕ) {f:PairTorus→ℝ} (hf:Continuous f) (x:PairTorus):
    (∑b:Bool×Bool,pairProj b N (fun y=>(f y:ℂ)) x)/4=(pairRealSmoothing N f x:ℂ):=by
  obtain ⟨C,hC⟩:=(isCompact_range hf.abs).isBounded.bddAbove
  have hF:BoundedInput (fun y=>(f y:ℂ)):=
    ⟨Complex.continuous_ofReal.measurable.comp hf.measurable,C,fun y=>by simpa [Complex.norm_real,Real.norm_eq_abs] using hC ⟨y,rfl⟩⟩
  have hI : ∀b:Bool×Bool, b∈Finset.univ →
      Integrable (fun y:PairTorus=>signedKernel b.1 N (x.1-y.1)*signedKernel b.2 N (x.2-y.2)*(f y:ℂ)) pairHaar := by
    intro b hb
    exact (((signedKernel_cont b.1 N).comp (continuous_const.sub continuous_fst)).mul
      ((signedKernel_cont b.2 N).comp (continuous_const.sub continuous_snd)) |>.mul
      (Complex.continuous_ofReal.comp hf)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [pairProj_integral _ _ hF]
  rw [←integral_finsetSum _ hI]
  · unfold pairRealSmoothing
    rw [←integral_div,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0:=signedKernel_sum N (x.1-y.1)
    have h1:=signedKernel_sum N (x.2-y.2)
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    rw [←h0,←h1]
    ring

end
end R466.CD

/- Original exact body: ActualCDFejerPolynomials.lean, source SHA256 594f084102a922b10c4ae49ad442eb8b67cef233d09180009351355459484c81. -/

/-! The four actual tensor Fejér pieces are globally analytic
polynomials evaluated at signed circle coordinates. This establishes
the actual holomorphic test functions, not an assumed projection
decomposition. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def orientAngle (b:Bool) (x:CAngle):CAngle := if b then -x else x

lemma orientAngle_sub (b:Bool) (x y:CAngle):
    orientAngle b (x-y)=orientAngle b x-orientAngle b y:=by cases b <;> simp [orientAngle]; abel

lemma orientAngle_measPres (b:Bool):
    MeasurePreserving (orientAngle b) cHaar cHaar:=by
  cases b
  · exact MeasurePreserving.id cHaar
  · exact Measure.measurePreserving_neg cHaar

lemma signedKernel_phase (b:Bool) (N:ℕ) (x:CAngle):
    signedKernel b N x=fejerAnalytic N (orientAngle b x):=by
  cases b
  · rfl
  · have h:circPhase (-x)=conj (circPhase x):=by
      unfold circPhase
      rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    change conj (fejerAnalytic N x)=fejerAnalytic N (-x)
    simp [fejerAnalytic,fejerAnalyticRaw,h,map_sum,map_mul,map_pow,map_div,map_ofNat]

abbrev FejerTerm (N:ℕ):Type:=Option (Σ i:Fin N,Fin i.val)

def fejerDegree {N:ℕ}:FejerTerm N→ℕ
  | none=>0
  | some i=>i.1.val-i.2.val

def fejerTermFactor (N:ℕ):FejerTerm N→ℂ
  | none=>1
  | some _=>2/(N:ℂ)

def fejerZ (N:ℕ) (b:Bool) (z:ℂ) (y:CAngle):ℂ:=
  ∑i:FejerTerm N,fejerTermFactor N i*z^(fejerDegree i)*
    conj (circPhase (orientAngle b y)^(fejerDegree i))

lemma fejerZ_boundary {N:ℕ} (hN:0<N) (b:Bool) (x y:CAngle):
    fejerZ N b (circPhase (orientAngle b x)) y=signedKernel b N (x-y):=by
  have hN':(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  unfold fejerZ
  rw [signedKernel_phase,orientAngle_sub]
  simp_rw [fejerAnalytic_sub]
  simp only [Fintype.sum_option,fejerDegree,fejerTermFactor,pow_zero,map_one,mul_one,one_mul,Fintype.sum_sigma]
  simp_rw [←Fin.sum_univ_eq_sum_range]
  have he : (∑i:Fin N, ∑j:Fin i.val,
      (2/(N:ℂ))*circPhase (orientAngle b x)^(i.val-j.val)*
        conj (circPhase (orientAngle b y)^(i.val-j.val))) =
      (2/(N:ℂ))*(∑i:Fin N, ∑j:Fin i.val,
      circPhase (orientAngle b x)^(i.val-j.val)*conj (circPhase (orientAngle b y)^(i.val-j.val))) := by
    simp_rw [Finset.mul_sum,mul_assoc]
  rw [he]
  field_simp [hN'] <;> ring

def fejerCoeff (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ) (i j:FejerTerm N):ℂ:=
  fejerTermFactor N i*fejerTermFactor N j*
    ∫y,conj (circPhase (orientAngle b.1 y.1)^(fejerDegree i))*
      conj (circPhase (orientAngle b.2 y.2)^(fejerDegree j))*f y ∂pairHaar

def fejerTestPoly (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ) (z:CDPoint):ℂ:=
  ∑i:FejerTerm N,∑j:FejerTerm N,fejerCoeff N b f i j*z 0^(fejerDegree i)*z 1^(fejerDegree j)

lemma fejerTestPoly_differentiable (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ):
    Differentiable ℂ (fejerTestPoly N b f):=by
  unfold fejerTestPoly
  apply Differentiable.fun_sum
  intro i hi
  apply Differentiable.fun_sum
  intro j hj
  exact ((differentiable_const (fejerCoeff N b f i j)).mul ((differentiable_apply (𝕜:=ℂ) 0).pow _)).mul
    ((differentiable_apply (𝕜:=ℂ) 1).pow _)

lemma fejerTestPoly_continuous (N:ℕ) (b:Bool×Bool) (f:PairTorus→ℂ):
    Continuous (fejerTestPoly N b f):=(fejerTestPoly_differentiable _ _ _).continuous

lemma fejerCoeff_integrable (N:ℕ) (b:Bool×Bool) {f:PairTorus→ℂ}
    (hf:BoundedInput f) (i j:FejerTerm N):
    Integrable (fun y=>conj (circPhase (orientAngle b.1 y.1)^(fejerDegree i))*
      conj (circPhase (orientAngle b.2 y.2)^(fejerDegree j))*f y) pairHaar:=by
  obtain ⟨hm,C,hC⟩:=hf
  refine Integrable.of_bound (by
    have h : ∀b:Bool,Continuous (orientAngle b) := by
      intro b; cases b
      · exact continuous_id
      · exact continuous_id.neg
    have h1 : Measurable (fun y:PairTorus=>conj (circPhase (orientAngle b.1 y.1)^(fejerDegree i))) :=
      (continuous_conj.comp ((circPhase_cont.comp ((h b.1).comp continuous_fst)).pow _)).measurable
    have h2 : Measurable (fun y:PairTorus=>conj (circPhase (orientAngle b.2 y.2)^(fejerDegree j))) :=
      (continuous_conj.comp ((circPhase_cont.comp ((h b.2).comp continuous_snd)).pow _)).measurable
    exact ((h1.mul h2).mul hm).aestronglyMeasurable) C (ae_of_all _ fun y=>?_ )
  simpa [norm_mul,norm_conj,norm_pow,circPhase_norm] using hC y

lemma fejerTestPoly_integral (N:ℕ) (b:Bool×Bool) {f:PairTorus→ℂ}
    (hf:BoundedInput f) (z:CDPoint):
    fejerTestPoly N b f z=∫y,fejerZ N b.1 (z 0) y.1*fejerZ N b.2 (z 1) y.2*f y ∂pairHaar:=by
  unfold fejerTestPoly
  have hE:(fun y:PairTorus=>fejerZ N b.1 (z 0) y.1*fejerZ N b.2 (z 1) y.2*f y)=
      fun y=>∑i:FejerTerm N,∑j:FejerTerm N,
        (fejerTermFactor N i*fejerTermFactor N j*z 0^(fejerDegree i)*z 1^(fejerDegree j))*
        (conj (circPhase (orientAngle b.1 y.1)^(fejerDegree i))*
          conj (circPhase (orientAngle b.2 y.2)^(fejerDegree j))*f y):=by
    funext y
    unfold fejerZ
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi;apply Finset.sum_congr rfl
    intro j hj;ring
  have hI:∀i j:FejerTerm N,Integrable (fun y:PairTorus=>
      (fejerTermFactor N i*fejerTermFactor N j*z 0^(fejerDegree i)*z 1^(fejerDegree j))*
      (conj (circPhase (orientAngle b.1 y.1)^(fejerDegree i))*
        conj (circPhase (orientAngle b.2 y.2)^(fejerDegree j))*f y)) pairHaar:=
    fun i j=>(fejerCoeff_integrable N b hf i j).const_mul _
  rw [hE,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hI _ j),integral_const_mul,fejerCoeff]
  apply Finset.sum_congr rfl
  intro i hi;apply Finset.sum_congr rfl
  intro j hj;ring

def orientedCirclePoint (b:Bool×Bool) (x:PairTorus):CDPoint:=
  ![circPhase (orientAngle b.1 x.1),circPhase (orientAngle b.2 x.2)]

theorem fejerTestPoly_boundary {N:ℕ} (hN:0<N) (b:Bool×Bool) {f:PairTorus→ℂ}
    (hf:BoundedInput f) (x:PairTorus):
    fejerTestPoly N b f (orientedCirclePoint b x)=pairProj b N f x:=by
  rw [fejerTestPoly_integral N b hf,pairProj_integral b N hf]
  apply integral_congr_ae
  filter_upwards with y
  simp [orientedCirclePoint,fejerZ_boundary hN]

end
end R466.CD
