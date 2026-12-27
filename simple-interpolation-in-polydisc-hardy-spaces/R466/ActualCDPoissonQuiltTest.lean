module

public import R466.ActualCDModifiedKernelPair
public import R466.ActualCDQuiltNodes
public import R466.ActualCDPolydiscAtoms

@[expose] public section

/- Original exact body: ActualCDPoissonMonomials.lean, source SHA256 f8d7643266867e79d2c9741fb9ffb630c67fa074555c208366d7c27d1f5b11c2. -/

/-! Actual positive disk Poisson kernel, exact analytic monomial
reproduction and the quantitative central quilt plateau test. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate ENNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def diskPoisson (z:ℂ) (x:CAngle):ℝ :=
  (1-‖z‖^2)/‖1-conj z*circPhase x‖^2

lemma poissonDen_pos {z:ℂ} (hz:‖z‖<1) (x:CAngle):
    0<‖1-conj z*circPhase x‖:=by
  apply norm_pos_iff.mpr;intro h
  have he:conj z*circPhase x=1:=by linear_combination -h
  have hN:=congrArg norm he
  rw [norm_mul,norm_conj,circPhase_norm,mul_one,norm_one] at hN
  exact hz.ne hN

lemma diskPoisson_nonneg {z:ℂ} (hz:‖z‖<1) (x:CAngle):0≤diskPoisson z x:=by
  unfold diskPoisson
  apply div_nonneg
  · nlinarith [norm_nonneg z]
  · positivity

lemma diskPoisson_cont {z:ℂ} (hz:‖z‖<1):Continuous (diskPoisson z):=by
  have h:Continuous (fun x:CAngle=>‖1-conj z*circPhase x‖^2):=
    ((continuous_const (y:=(1:ℂ))).sub ((continuous_const (y:=conj z)).mul circPhase_cont)).norm.pow 2
  change Continuous (fun x:CAngle=>(1-‖z‖^2)/‖1-conj z*circPhase x‖^2)
  exact continuous_const.div h (fun x=>pow_ne_zero 2 (poissonDen_pos hz x).ne')

lemma diskPoisson_complex {z:ℂ} (hz:‖z‖<1) (x:CAngle):
    (diskPoisson z x:ℂ)=modifiedKernel 0 (conj z) x+conj (modifiedKernel 0 (conj z) x)-1:=by
  let a:=conj z*circPhase x
  have ha:‖a‖=‖z‖:=by simp [a,norm_mul,norm_conj,circPhase_norm]
  have hD:0<‖1-a‖:=poissonDen_pos hz x
  apply Complex.ext
  · simp only [diskPoisson,Complex.ofReal_re,Complex.sub_re,Complex.add_re,Complex.conj_re,Complex.one_re]
    unfold modifiedKernel
    simp only [Nat.zero_add,pow_one]
    change (1-‖z‖^2)/‖1-a‖^2=((1-a)⁻¹).re+((1-a)⁻¹).re-1
    rw [←two_mul]
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq,←ha,Complex.sub_re,Complex.one_re]
    have he:‖1-a‖^2=1+‖a‖^2-2*a.re:=by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,one_mul,Complex.conj_re]
    field_simp [hD.ne']
    nlinarith
  · simp only [Complex.ofReal_im,Complex.add_im,Complex.sub_im,Complex.conj_im,Complex.one_im]
    ring

lemma analyticKernel_monomial (m:ℕ) {z:ℂ} (hz:‖z‖<1):
    (∫x,circPhase x^m*modifiedKernel 0 (conj z) x ∂cHaar)=if m=0 then 1 else 0:=by
  have hC:‖conj z‖<1:=by simpa using hz
  have he:(fun x=>circPhase x^m*modifiedKernel 0 (conj z) x)=
      fun x=>∑'j:ℕ,circPhase x^m*modifiedTerm 0 (conj z) j x:=by
    funext x
    exact ((modifiedKernel_hasSum 0 hC x).mul_left _).tsum_eq.symm
  rw [he,←integral_tsum_of_summable_integral_norm]
  · have hEach:∀j:ℕ,(∫x,circPhase x^m*modifiedTerm 0 (conj z) j x ∂cHaar)=
      if m+j=0 then (conj z)^j else 0:=by
      intro j
      have hE:(fun x=>circPhase x^m*modifiedTerm 0 (conj z) j x)=
        fun x=>(conj z)^j*(circPhase x^(m+j)*conj (circPhase x^0)):=by
        funext x; simp [modifiedTerm,pow_add]; ring
      rw [hE,integral_const_mul,circPhase_pair]
      split <;> simp
    simp_rw [hEach]
    by_cases hm:m=0
    · subst m; simp only [zero_add,if_true]
      rw [tsum_eq_single 0] <;> simp_all
    · have hJ:∀j:ℕ,m+j≠0:=by intro j;omega
      simp [hm,hJ]
  · intro j
    exact ((circPhase_cont.pow m).mul (modifiedTerm_cont 0 (conj z) j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hh:=modifiedTerm_sum_norm 0 hC
    convert hh using 1
    funext j
    simp [norm_mul,modifiedTerm_norm,norm_pow,circPhase_norm]

lemma conjugateKernel_monomial (m:ℕ) {z:ℂ} (hz:‖z‖<1):
    (∫x,circPhase x^m*conj (modifiedKernel 0 (conj z) x) ∂cHaar)=z^m:=by
  have hC:‖conj z‖<1:=by simpa using hz
  have h:=modified_term_kernel_pair 0 1 hC m
  simpa [modifiedTerm] using h

/-- Actual harmonic extension of every analytic monomial by the positive
Poisson kernel, with the full constant term. -/
theorem diskPoisson_monomial (m:ℕ) {z:ℂ} (hz:‖z‖<1):
    (∫x,(diskPoisson z x:ℂ)*circPhase x^m ∂cHaar)=z^m:=by
  have hC:‖conj z‖<1:=by simpa using hz
  have h1:Integrable (fun x=>circPhase x^m*modifiedKernel 0 (conj z) x) cHaar:=
    ((circPhase_cont.pow m).mul (modifiedKernel_cont 0 hC)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2:Integrable (fun x=>circPhase x^m*conj (modifiedKernel 0 (conj z) x)) cHaar:=
    ((circPhase_cont.pow m).mul (continuous_conj.comp (modifiedKernel_cont 0 hC))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h3:Integrable (fun x=>circPhase x^m) cHaar:=
    (circPhase_cont.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he:(fun x=>(diskPoisson z x:ℂ)*circPhase x^m)=
      fun x=>circPhase x^m*modifiedKernel 0 (conj z) x+
        circPhase x^m*conj (modifiedKernel 0 (conj z) x)-circPhase x^m:=by
    funext x; rw [diskPoisson_complex hz]; ring
  rw [he]
  have h12:Integrable (fun x=>circPhase x^m*modifiedKernel 0 (conj z) x+circPhase x^m*conj (modifiedKernel 0 (conj z) x)) cHaar:=h1.add h2
  rw [integral_sub h12 h3,integral_add h1 h2,analyticKernel_monomial m hz,conjugateKernel_monomial m hz]
  have h0:=circPhase_pair m 0
  simp only [pow_zero,map_one,mul_one] at h0
  rw [h0]
  ring

lemma diskPoisson_mass {z:ℂ} (hz:‖z‖<1):(∫x,diskPoisson z x ∂cHaar)=1:=by
  have h:=diskPoisson_monomial 0 hz
  simp only [pow_zero,mul_one] at h
  simpa only [integral_complex_ofReal,Complex.ofReal_eq_one] using h

lemma nodePhase_chord_upper (x y:ℝ):
    ‖nodePhase x-nodePhase y‖≤2*Real.pi*|x-y|:=by
  rw [nodePhase_chord]
  have h:|Real.sin (Real.pi*(x-y))|≤|Real.pi*(x-y)|:=Real.abs_sin_le_abs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  linarith

lemma phase_lipschitz (x y:CAngle) : ‖circPhase x-circPhase y‖≤2*Real.pi*dist x y:=by
  let e:=AddCircle.equivIco (1:ℝ) (-1/2)
  let t:ℝ:=(e (x-y)).val
  have ht:(t:CAngle)=x-y:=e.symm_apply_apply _
  have hmem:t∈Ico (-1/2:ℝ) ((-1/2:ℝ)+1):=(e (x-y)).property
  have hb:|t|≤1/2:=abs_le.mpr ⟨by linarith [hmem.1],by linarith [hmem.2]⟩
  have hd:dist x y=|t|:=by
    rw [dist_eq_norm,←ht,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using hb)]
  have he:circPhase x=circPhase y*circPhase (t:CAngle):=by
    unfold circPhase
    rw [ht,←Circle.coe_mul,←AddCircle.toCircle_add]
    congr 2
    abel
  rw [he,show circPhase y*circPhase (t:CAngle)-circPhase y=
    circPhase y*(circPhase (t:CAngle)-1) by ring,norm_mul,circPhase_norm,one_mul,hd]
  have h:=nodePhase_chord_upper t 0
  simpa [nodePhase_eq_circle,circPhase] using h

end
end R466.CD

/- Original exact body: ActualCDTorusQuiltBump.lean, source SHA256 846e8d31d9876e986ed9a3b2f769a159ef8df4b4d758613341fbc37392cab902. -/

/-! Continuous genuine small-support torus tests on the compressed quilt.
Pixel covering uses the actual geometric union and the exact surviving
digit count, not the total labelled area. -/
namespace R466.CD
noncomputable section
open Classical Set MeasureTheory Metric
open scoped BigOperators ENNReal

local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

lemma cHaar_volume : cHaar=(volume:Measure CAngle) := by
  symm; simpa using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))

def torusCenter (ε:ℝ) (a:List Bool) : CAngle := (coordAngle ε (1/4) a:CAngle)

def torusSideBump (ε:ℝ) (a:List Bool) (x:CAngle) : ℝ :=
  max 0 (min 1 (2-4*dist x (torusCenter ε a)/(ε*bitLength a)))

lemma torusSideBump_mem (ε:ℝ) (a:List Bool) (x:CAngle) :
    0≤torusSideBump ε a x ∧ torusSideBump ε a x≤1 := by
  unfold torusSideBump
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma torusSideBump_cont (ε:ℝ) (a:List Bool) : Continuous (torusSideBump ε a) := by unfold torusSideBump; fun_prop

lemma torusSideBump_pos {ε:ℝ} (hε:0<ε) {a:List Bool} {x:CAngle}
    (h:0<torusSideBump ε a x) : dist x (torusCenter ε a)<ε*bitLength a/2 := by
  unfold torusSideBump at h
  have he:0<2-4*dist x (torusCenter ε a)/(ε*bitLength a) := by
    have hm := lt_of_lt_of_le h (max_le_iff.mpr ⟨(show (0:ℝ)≤ max 0 _ from le_max_left _ _),le_max_right _ _⟩)
    exact (lt_min_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))).2
  have hp:=mul_pos hε (bitLength_pos a)
  have hh:= (div_lt_iff₀ hp).mp (by linarith : 4*dist x (torusCenter ε a)/(ε*bitLength a)<2)
  linarith

lemma torusSideBump_plateau {ε:ℝ} (hε:0<ε) {a:List Bool} {x:CAngle}
    (h:dist x (torusCenter ε a)≤ε*bitLength a/4) : torusSideBump ε a x=1 := by
  unfold torusSideBump
  have hp:=mul_pos hε (bitLength_pos a)
  have hh : 4*dist x (torusCenter ε a)/(ε*bitLength a)≤1 :=
    (div_le_iff₀ hp).mpr (by linarith)
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

/-- Lift a point in a positive support arc to its actual affine real cell,
using a shortest representative of the circle difference. -/
lemma torusSide_lift {ε:ℝ} (hε:0<ε) {a:List Bool} {x:CAngle}
    (h:0<torusSideBump ε a x) :
    ∃t:ℝ,t∈bitInterval a ∧ x=((1/4+ε*t:ℝ):CAngle) := by
  let c:=torusCenter ε a
  let e:=AddCircle.equivIco (1:ℝ) (-1/2)
  let v:ℝ:=(e (x-c)).val
  have hv : (v:CAngle)=x-c:=e.symm_apply_apply _
  have hmem : v∈Ico (-1/2:ℝ) ((-1/2:ℝ)+1) := (e (x-c)).property
  have hvb : |v|≤1/2:=abs_le.mpr ⟨by linarith [hmem.1],by linarith [hmem.2]⟩
  have hnorm : dist x c=|v| := by
    rw [dist_eq_norm,←hv,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using hvb)]
  have hsmall := torusSideBump_pos hε h
  change dist x c<ε*bitLength a/2 at hsmall
  rw [hnorm] at hsmall
  let t := bitCenter a+v/ε
  have htd : |v/ε|<bitLength a/2 := by
    rw [abs_div,abs_of_pos hε]
    exact (div_lt_iff₀ hε).mpr (by nlinarith)
  refine ⟨t,?_ ,?_⟩
  · rw [bitInterval_center]
    unfold t
    exact ⟨by linarith [(abs_lt.mp htd).1],by linarith [(abs_lt.mp htd).2]⟩
  · have hReal : (1/4+ε*t:ℝ)=coordAngle ε (1/4) a+v := by unfold t coordAngle; field_simp [hε.ne']; ring
    rw [hReal,AddCircle.coe_add]
    change x=c+(v:CAngle)
    rw [hv]
    abel

def torusCellBump (ε:ℝ) (n:ℕ) (l:QuiltLabel n) (ξ:CDTorus) : ℝ :=
  torusSideBump ε (bitCell n l).1 (ξ 0)*torusSideBump ε (bitCell n l).2 (ξ 1)

def torusQuiltBump (ε:ℝ) (n:ℕ) (ξ:CDTorus) : ℝ :=
  1-∏l:QuiltLabel n,(1-torusCellBump ε n l ξ)

lemma torusCellBump_mem (ε:ℝ) (n:ℕ) (l:QuiltLabel n) (ξ:CDTorus) :
    0≤torusCellBump ε n l ξ ∧ torusCellBump ε n l ξ≤1 := by
  unfold torusCellBump
  have h1:=torusSideBump_mem ε (bitCell n l).1 (ξ 0)
  have h2:=torusSideBump_mem ε (bitCell n l).2 (ξ 1)
  exact ⟨mul_nonneg h1.1 h2.1,(mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (by ring)⟩

lemma torusQuiltBump_mem (ε:ℝ) (n:ℕ) (ξ:CDTorus) :
    0≤torusQuiltBump ε n ξ ∧ torusQuiltBump ε n ξ≤1 := by
  unfold torusQuiltBump
  have h1 : ∀l,0≤1-torusCellBump ε n l ξ:=fun l=>sub_nonneg.mpr (torusCellBump_mem ε n l ξ).2
  have h2 : ∀l,1-torusCellBump ε n l ξ≤1:=fun l=>by linarith [(torusCellBump_mem ε n l ξ).1]
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun l _=>h1 l) (fun l _=>h2 l)),
    sub_le_self _ (Finset.prod_nonneg fun l _=>h1 l)⟩

lemma torusQuiltBump_cont (ε:ℝ) (n:ℕ) : Continuous (torusQuiltBump ε n) := by
  unfold torusQuiltBump torusCellBump
  exact continuous_const.sub (continuous_finsetProd _ fun l _=>continuous_const.sub
    ((torusSideBump_cont _ _).comp (continuous_apply 0) |>.mul
      ((torusSideBump_cont _ _).comp (continuous_apply 1))))

lemma torusQuiltBump_ge_cell (ε:ℝ) (n:ℕ) (l:QuiltLabel n) (ξ:CDTorus) :
    torusCellBump ε n l ξ≤torusQuiltBump ε n ξ := by
  unfold torusQuiltBump
  have h1 : ∀l,0≤1-torusCellBump ε n l ξ:=fun l=>sub_nonneg.mpr (torusCellBump_mem ε n l ξ).2
  have h2 : ∀l,1-torusCellBump ε n l ξ≤1:=fun l=>by linarith [(torusCellBump_mem ε n l ξ).1]
  have h := Finset.prod_le_prod_of_subset_of_le_one₀ (s:={l}) (t:=Finset.univ)
    (f:=fun i:QuiltLabel n=>1-torusCellBump ε n i ξ) (Finset.subset_univ _)
    (fun i _=>h1 i) (fun i _ _=>h2 i)
  simp only [Finset.prod_singleton] at h
  linarith

def torusPixelBox (ε:ℝ) (n:ℕ) (z:DigitSquare n) : Set CDTorus :=
  univ.pi (fun j=>closedBall (torusCenter ε (if j=0 then List.ofFn z.1 else List.ofFn z.2))
    (ε*(2:ℝ)⁻¹^remainingDepth n/2))

lemma torusPixelBox_mass {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (z:DigitSquare n) :
    cdHaar (torusPixelBox ε n z)=ENNReal.ofReal (ε^2*(2:ℝ)⁻¹^(2*remainingDepth n)) := by
  unfold cdHaar torusPixelBox
  rw [Measure.pi_pi,Fin.prod_univ_two]
  simp_rw [cHaar_volume,AddCircle.volume_closedBall]
  have h : ε*(2:ℝ)⁻¹^remainingDepth n≤1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ)⁻¹^remainingDepth n≤1 from pow_le_one₀ (by norm_num) (by norm_num)) hε.le]
  rw [show 2*(ε*(2:ℝ)⁻¹^remainingDepth n/2)=ε*(2:ℝ)⁻¹^remainingDepth n by ring,
      min_eq_right h,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 2*remainingDepth n=remainingDepth n+remainingDepth n by omega,pow_add]
  ring

lemma compressed_mem_pixel_side {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16)
    {a:List Bool} {t:ℝ} (ht:t∈bitInterval a) :
    ((1/4+ε*t:ℝ):CAngle)∈closedBall (torusCenter ε a) (ε*bitLength a/2) := by
  rw [bitInterval_center] at ht
  have hd : |t-bitCenter a|≤bitLength a/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he : |ε*(t-bitCenter a)|≤ε*bitLength a/2 := by
    rw [abs_mul,abs_of_pos hε]
    nlinarith [mul_le_mul_of_nonneg_left hd hε.le]
  have hb : |ε*(t-bitCenter a)|≤1/2 := by
    nlinarith [he,bitLength_le_one a,mul_le_mul_of_nonneg_left (bitLength_le_one a) hε.le]
  change dist ((1/4+ε*t:ℝ):CAngle) ((1/4+ε*bitCenter a:ℝ):CAngle)≤_
  rw [dist_eq_norm,←AddCircle.coe_sub,show 1/4+ε*t-(1/4+ε*bitCenter a)=ε*(t-bitCenter a) by ring,
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using hb)]
  exact he

theorem torusQuiltBump_support_small {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) :
    cdHaar {ξ | 0<torusQuiltBump ε n ξ} ≤ ENNReal.ofReal (ε^2*survival n) := by
  have hSub : {ξ|0<torusQuiltBump ε n ξ} ⊆
      ⋃z:{z:DigitSquare n // digitAlive n z=true},torusPixelBox ε n z.val := by
    intro ξ hξ
    have h : ∃l:QuiltLabel n,0<torusCellBump ε n l ξ := by
      by_contra hn
      push_neg at hn
      have he : ∀l,torusCellBump ε n l ξ=0 := fun l=>le_antisymm (hn l) (torusCellBump_mem ε n l ξ).1
      change 0<1-∏l:QuiltLabel n,(1-torusCellBump ε n l ξ) at hξ
      simp [he] at hξ
    obtain ⟨l,hl⟩:=h
    have h1 : 0<torusSideBump ε (bitCell n l).1 (ξ 0) :=
      pos_of_mul_pos_left hl (torusSideBump_mem ε (bitCell n l).2 (ξ 1)).1
    have h2 : 0<torusSideBump ε (bitCell n l).2 (ξ 1) :=
      pos_of_mul_pos_right hl (torusSideBump_mem ε (bitCell n l).1 (ξ 0)).1
    obtain ⟨x,hx,hX⟩:=torusSide_lift hε h1
    obtain ⟨y,hy,hY⟩:=torusSide_lift hε h2
    have hxy : (x,y)∈⋃l:QuiltLabel n,realQuiltCell n l := mem_iUnion.mpr ⟨l,⟨hx,hy⟩⟩
    rw [realQuilt_union_pixels] at hxy
    obtain ⟨z,hz⟩:=mem_iUnion.mp hxy
    apply mem_iUnion.mpr
    refine ⟨z,?_⟩
    intro j hj
    fin_cases j
    · change ξ 0∈closedBall (torusCenter ε (List.ofFn z.val.1)) (ε*(2:ℝ)⁻¹^remainingDepth n/2)
      rw [hX]
      have hh:=compressed_mem_pixel_side hε hε1 hz.1
      simpa [bitLength] using hh
    · change ξ 1∈closedBall (torusCenter ε (List.ofFn z.val.2)) (ε*(2:ℝ)⁻¹^remainingDepth n/2)
      rw [hY]
      have hh:=compressed_mem_pixel_side hε hε1 hz.2
      simpa [bitLength] using hh
  calc
    _ ≤ cdHaar (⋃z:{z:DigitSquare n // digitAlive n z=true},torusPixelBox ε n z.val) := measure_mono hSub
    _ ≤ ∑'z:{z:DigitSquare n // digitAlive n z=true},cdHaar (torusPixelBox ε n z.val) := measure_iUnion_le _
    _ = _ := by
      simp only [torusPixelBox_mass hε hε1,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [←digitAlive_probability n]
      unfold goodProbability goodCount
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [inv_pow,show 2*remainingDepth n=remainingDepth n+remainingDepth n by omega,pow_add]
      ring

end
end R466.CD

/- Original exact body: ActualCDPoissonQuiltTest.lean, source SHA256 7cf81e0cf92017b43cb7e6647a7cd81ff5b712d247735d63f5fc27eb69eba87b. -/

/-! True probability Poisson test of the compactly supported compressed
quilt bump. The mass lower bound is independent of the compression and
the quilt depth. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate ENNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

lemma torusSide_plateau {ε:ℝ} (hε:0<ε) (a:List Bool) {x:CAngle}
    (hx:dist x (torusCenter ε a)≤coordDelta ε a/2):
    torusSideBump ε a x=1:=by
  have hp:0<ε*bitLength a:=mul_pos hε (bitLength_pos _)
  have h:4*dist x (torusCenter ε a)/(ε*bitLength a)≤1:=by
    apply (div_le_iff₀ hp).mpr
    unfold coordDelta at hx
    linarith
  unfold torusSideBump
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

lemma coordDenom_upper_plateau {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16)
    (a:List Bool) {x:CAngle} (hx:dist x (torusCenter ε a)≤coordDelta ε a/2):
    ‖1-conj (quiltCoord ε (1/4) a)*circPhase x‖≤5*coordDelta ε a:=by
  let r:=coordRadius ε a
  let c:=torusCenter ε a
  let δ:=coordDelta ε a
  have hδ:0<δ:=coordDelta_pos hε _
  have hr0:=coordRadius_range hε (by linarith) a
  have hr:0<r ∧ r<1:=⟨by unfold r; linarith [hr0.1],hr0.2⟩
  have hr2:r^2=1-δ:=coordRadius_sq hε (by linarith) _
  have hrGap:1-r≤δ:=by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
  have hZ:quiltCoord ε (1/4) a=(r:ℂ)*circPhase c:=by
    unfold quiltCoord r c torusCenter circPhase
    rw [nodePhase_eq_circle]
  have hPhase:=phase_lipschitz x c
  have hSmall:‖circPhase x-circPhase c‖≤Real.pi*δ:=by
    exact hPhase.trans (by nlinarith [mul_le_mul_of_nonneg_left hx (show 0≤2*Real.pi by positivity)])
  have hUnit:conj (circPhase c)*circPhase c=1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,circPhase_norm]; norm_num
  have hE:1-conj (quiltCoord ε (1/4) a)*circPhase x=
      (1-(r:ℂ))+(r:ℂ)*conj (circPhase c)*(circPhase c-circPhase x):=by
    rw [hZ,map_mul,Complex.conj_ofReal]
    calc
      _=1-(r:ℂ)*(conj (circPhase c)*circPhase x):=by ring
      _=_:=by linear_combination -(r:ℂ)*hUnit
  rw [hE]
  calc
    _≤‖1-(r:ℂ)‖+‖(r:ℂ)*conj (circPhase c)*(circPhase c-circPhase x)‖:=norm_add_le _ _
    _=1-r+r*‖circPhase c-circPhase x‖:=by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.2]),
        norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,norm_conj,circPhase_norm,mul_one]
    _≤δ+Real.pi*δ:=by
      rw [norm_sub_rev]
      exact add_le_add hrGap ((mul_le_mul_of_nonneg_left hSmall hr.1.le).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hr.2.le (show 0≤Real.pi*δ by positivity)]))
    _≤5*δ:=by nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_right Real.pi_lt_four.le hδ.le]

lemma diskPoisson_plateau_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16)
    (a:List Bool) {x:CAngle} (hx:dist x (torusCenter ε a)≤coordDelta ε a/2):
    1/(25*coordDelta ε a)≤diskPoisson (quiltCoord ε (1/4) a) x:=by
  have hD:=coordDelta_pos hε a
  have hz:‖quiltCoord ε (1/4) a‖<1:=by
    rw [quiltCoord_norm]; exact (coordRadius_range hε (by linarith) _).2
  have he:=coordDenom_upper_plateau hε hε1 a hx
  have hDen:=poissonDen_pos hz x
  unfold diskPoisson
  rw [quiltCoord_weight hε (by linarith)]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hDen)).mpr
  nlinarith [mul_self_le_mul_self hDen.le he]

lemma torusSide_plateau_mass {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a:List Bool):
    cHaar (closedBall (torusCenter ε a) (coordDelta ε a/2))=ENNReal.ofReal (coordDelta ε a):=by
  have hD:=coordDelta_pos hε a
  have hD1:coordDelta ε a≤1:=by
    unfold coordDelta
    nlinarith [mul_le_mul_of_nonneg_left (bitLength_le_one a) hε.le]
  rw [cHaar_volume,AddCircle.volume_closedBall]
  simp [show 2*(coordDelta ε a/2)=coordDelta ε a by ring,min_eq_right hD1]

theorem torusSide_poisson_test {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a:List Bool):
    1/25≤∫x,diskPoisson (quiltCoord ε (1/4) a) x*torusSideBump ε a x ∂cHaar:=by
  let B:=closedBall (torusCenter ε a) (coordDelta ε a/2)
  let c:=1/(25*coordDelta ε a)
  have hc:0<c:=by unfold c; positivity [coordDelta_pos hε a]
  have hz:‖quiltCoord ε (1/4) a‖<1:=by
    rw [quiltCoord_norm]; exact (coordRadius_range hε (by linarith) _).2
  have hInt:Integrable (fun x=>diskPoisson (quiltCoord ε (1/4) a) x*torusSideBump ε a x) cHaar:=
    ((diskPoisson_cont hz).mul (torusSideBump_cont ε a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPt:∀x,B.indicator (fun _=>c) x≤diskPoisson (quiltCoord ε (1/4) a) x*torusSideBump ε a x:=by
    intro x
    by_cases hx:x∈B
    · rw [indicator_of_mem hx,torusSide_plateau hε a hx,mul_one]
      exact diskPoisson_plateau_lower hε hε1 a hx
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (diskPoisson_nonneg hz _) (torusSideBump_mem ε a x).1
  have hI:Integrable (B.indicator (fun _=>c)) cHaar:=
    (integrable_const c).indicator measurableSet_closedBall
  have h:=integral_mono hI hInt hPt
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,Measure.real,torusSide_plateau_mass hε hε1,
    ENNReal.toReal_ofReal (coordDelta_pos hε a).le] at h
  have he:coordDelta ε a*c=1/25:=by unfold c; field_simp [(coordDelta_pos hε a).ne'] <;> ring
  rwa [he] at h

local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance

def productDiskPoisson (z:CDPoint) (ξ:CDTorus):ℝ:=∏j,diskPoisson (z j) (ξ j)

lemma productDiskPoisson_nonneg {z:CDPoint} (hz:cdDisk z) (ξ:CDTorus):0≤productDiskPoisson z ξ:=
  Finset.prod_nonneg fun j _=>diskPoisson_nonneg (hz j) _

lemma productDiskPoisson_cont {z:CDPoint} (hz:cdDisk z):Continuous (productDiskPoisson z):=
  continuous_finsetProd _ fun j _=>(diskPoisson_cont (hz j)).comp (continuous_apply j)

lemma productDiskPoisson_mass {z:CDPoint} (hz:cdDisk z):
    (∫ξ,productDiskPoisson z ξ ∂cdHaar)=1:=by
  unfold productDiskPoisson cdHaar
  rw [integral_fintype_prod_eq_prod (fun j:Fin 2=>diskPoisson (z j))]
  rw [Fin.prod_univ_two,diskPoisson_mass (hz 0),diskPoisson_mass (hz 1),mul_one]

theorem torusQuilt_poisson_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (l:QuiltLabel n):
    1/625≤∫ξ,productDiskPoisson (quiltNode ε (1/4) n l) ξ*torusQuiltBump ε n ξ ∂cdHaar:=by
  let z:=quiltNode ε (1/4) n l
  have hz:cdDisk z:=fun j=>by
    unfold z quiltNode;rw [quiltCoord_norm];exact (coordRadius_range hε (by linarith) _).2
  have hInt:Integrable (fun ξ=>productDiskPoisson z ξ*torusQuiltBump ε n ξ) cdHaar:=
    ((productDiskPoisson_cont hz).mul (torusQuiltBump_cont _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let f (j:Fin 2) (x:CAngle):ℝ:=diskPoisson (z j) x*torusSideBump ε (quiltWord n l j) x
  have hE:∀ξ,∏j,f j (ξ j)=productDiskPoisson z ξ*torusCellBump ε n l ξ:=by
    intro ξ
    simp [productDiskPoisson,f,torusCellBump,quiltWord,Fin.prod_univ_two]
    <;> ring
  have hInt2:Integrable (fun ξ:CDTorus=>∏j,f j (ξ j)) cdHaar:=
    (continuous_finsetProd _ fun j _=>
      ((diskPoisson_cont (hz j)).mul (torusSideBump_cont _ _)).comp (continuous_apply j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    _≤∫ξ:CDTorus,∏j,f j (ξ j) ∂cdHaar:=by
      rw [cdHaar,integral_fintype_prod_eq_prod f,Fin.prod_univ_two]
      have h0:=torusSide_poisson_test hε hε1 (quiltWord n l 0)
      have h1:=torusSide_poisson_test hε hε1 (quiltWord n l 1)
      have hh:=(mul_le_mul h0 h1 (by norm_num:0≤(1:ℝ)/25) ((by norm_num:0≤(1:ℝ)/25).trans h0))
      norm_num [f,z,quiltNode] at hh ⊢
      exact hh
    _≤_:=by
      apply integral_mono hInt2 hInt
      intro ξ
      change (∏j,f j (ξ j))≤productDiskPoisson z ξ*torusQuiltBump ε n ξ
      rw [hE ξ]
      exact mul_le_mul_of_nonneg_left (torusQuiltBump_ge_cell ε n l ξ) (productDiskPoisson_nonneg hz _)

end
end R466.CD
