module

public import R248.ActualGaussianTail
public import R248.ActualCubeFiber
public import R248.ActualFullNorm

/-! ## R248.ActualCubeSmallTail -/

@[expose] public section

/-! True short-time exterior integral. At most two coordinate widths are
enlarged; the polynomial in d from the union and coordinate sum is
absorbed by a cubic elementary Gaussian tail bound at t≤ d^-3. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def cubeExterior (d:ℕ):Set (R245.HeatSpace d):={x|∃ i:Fin d,1+1/(d:ℝ)< |x i|}

theorem cubeExterior_measurable (d:ℕ):MeasurableSet (cubeExterior d):=by
  have he:cubeExterior d=⋃ i:Fin d,{x:R245.HeatSpace d|1+1/(d:ℝ)< |x i|}:=by ext x;simp [cubeExterior]
  rw [he];exact MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))

theorem cubeExterior_displacement {d:ℕ} {x y:R245.HeatSpace d} (hx:x∈cubeExterior d) (hy:y∈unitCube d):
    ∃ i:Fin d,1/(d:ℝ)≤ |x i-y i|:=by
  obtain ⟨i,hi⟩:=hx
  refine ⟨i,?_⟩
  have hY:|y i|≤1:=abs_le.mpr (hy i)
  have H:=abs_add_le (x i-y i) (y i)
  rw [sub_add_cancel] at H
  linarith

theorem heatDK_on_cube_ext {n:ℕ} {t:ℝ} (ht:0< t) (j:Fin (n+1))
    {x y:R245.HeatSpace (n+1)} (hx:x∈cubeExterior (n+1)) (hy:y∈unitCube (n+1)):
    |R245.heatDK t j x y|≤(4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t))*
      ∑ i:Fin (n+1),heatTwoWidened t i j x y:=by
  obtain ⟨i,hi⟩:=cubeExterior_displacement hx hy
  have h:=heatDK_tail_bound ht (by positivity : (0:ℝ)≤1/((n+1:ℕ):ℝ)) i j x y hi
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun k:Fin (n+1)=>heatTwoWidened t k j x y) (fun k _=>heatTwoWidened_nonneg _ _ _ _ _) (Finset.mem_univ i)) (by positivity))

theorem cubeInput_outside_zero {d:ℕ} {q:R245.HeatSpace d→ℝ} {y:R245.HeatSpace d} (hy:y∉unitCube d):cubeInput q y=0:=by
  unfold cubeInput
  rw [cubeUniform_indicator,indicator_of_notMem hy,zero_mul]

theorem real_heat_DK_abs_lintegral {d:ℕ} {t:ℝ} (ht:0< t) (j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M) (x:R245.HeatSpace d):
    ENNReal.ofReal |R245.heatR_DK t (cubeInput q) j x|≤
      ∫⁻ y,ENNReal.ofReal |R245.heatDK t j x y| *ENNReal.ofReal |cubeInput q y|:=by
  have hI:Integrable (fun y=>R245.heatDK t j x y*cubeInput q y):=by
    have hm:Measurable (R245.heatDK t j x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht j x).norm.const_mul M).mono' (hm.mul (cubeInput_measurable hq)).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      change ‖R245.heatDK t j x y*cubeInput q y‖≤_
      rw [norm_mul,Real.norm_eq_abs (cubeInput q y)]
      exact (mul_le_mul_of_nonneg_left (cubeInput_abs_le hM hb y) (norm_nonneg _)).trans_eq (by ring)
  unfold R245.heatR_DK
  rw [←Real.norm_eq_abs]
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply le_of_eq
  apply lintegral_congr
  intro y
  rw [Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

theorem heatTwoWidened_lintegral_mass {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d) (y:R245.HeatSpace d):
    ∫⁻ x,ENNReal.ofReal (heatTwoWidened t i j x y)=1:=by
  rw [←ofReal_integral_eq_lintegral_ofReal (heatTwoWidened_integrable ht i j y)
    (Eventually.of_forall fun x=>heatTwoWidened_nonneg _ _ _ _ _),heatTwoWidened_mass ht,ENNReal.ofReal_one]

theorem heatDK_exterior_lintegral_bound {n:ℕ} {t:ℝ} (ht:0< t) (j:Fin (n+1))
    (y:R245.HeatSpace (n+1)) (hy:y∈unitCube (n+1)):
    ∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |R245.heatDK t j x y|≤
      ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞):=by
  let C:ℝ:=(4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t))
  let μ:Measure (R245.HeatSpace (n+1)):=volume.restrict (cubeExterior (n+1))
  let F:Fin (n+1)→R245.HeatSpace (n+1)→ℝ≥0∞:=fun i x=>ENNReal.ofReal (heatTwoWidened t i j x y)
  have hC:0≤ C:=by unfold C;positivity
  have hF (i:Fin (n+1)):Measurable (F i):=by
    unfold F
    apply Measurable.ennreal_ofReal
    unfold heatTwoWidened
    apply Finset.measurable_prod
    intro k _
    unfold R245.heat1;fun_prop
  calc
    _≤∫⁻ x,ENNReal.ofReal C*∑ i,F i x ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (cubeExterior_measurable (n+1))] with x hx
      have H:=ENNReal.ofReal_le_ofReal (heatDK_on_cube_ext ht j hx hy)
      change ENNReal.ofReal |R245.heatDK t j x y|≤ ENNReal.ofReal (C*∑ i:Fin (n+1),heatTwoWidened t i j x y) at H
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg (fun i _=>heatTwoWidened_nonneg t i j x y)] at H
      exact H
    _=ENNReal.ofReal C*(∑ i,∫⁻ x,F i x ∂μ):=by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _=>hF i)),lintegral_finsetSum _ (fun i _=>hF i)]
    _≤ ENNReal.ofReal C*(∑ _i:Fin (n+1),(1:ℝ≥0∞)):=by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      exact (lintegral_mono' (Measure.restrict_le_self (s:=cubeExterior (n+1))) (le_refl (F i))).trans_eq
        (heatTwoWidened_lintegral_mass ht i j y)
    _=_:=by simp [C]

theorem cube_heat_small_exterior_slice {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ j,Measurable (q j))
    {M:ℝ} (hM:0≤ M) (hb:∀ j y,|q j y|≤ M):
    ∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|≤
      ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞)*
        ∑ j:Fin (n+1),∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|:=by
  let μ:Measure (R245.HeatSpace (n+1)):=volume.restrict (cubeExterior (n+1))
  let C:ℝ≥0∞:=ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/((n+1:ℕ):ℝ))^2/(16*t)))*((n+1:ℕ):ℝ≥0∞)
  let G:Fin (n+1)→R245.HeatSpace (n+1)→R245.HeatSpace (n+1)→ℝ≥0∞:=fun j x y=>
    ENNReal.ofReal |R245.heatDK t j x y| * ENNReal.ofReal |cubeInput (q j) y|
  have hG (j:Fin (n+1)):Measurable (Function.uncurry (G j)):=by
    have hK:Measurable (fun p:R245.HeatSpace (n+1)×R245.HeatSpace (n+1)=>R245.heatDK t j p.1 p.2):=by
      unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    exact ((continuous_abs.measurable.comp hK).ennreal_ofReal).mul
      ((continuous_abs.measurable.comp ((cubeInput_measurable (hq j)).comp measurable_snd)).ennreal_ofReal)
  have hGM (j:Fin (n+1)):Measurable (fun x=>∫⁻ y,G j x y):=
    (hG j).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  have h1:∀ x:R245.HeatSpace (n+1),ENNReal.ofReal |cubeDivergence t q x|≤∑ j,∫⁻ y,G j x y:=by
    intro x
    unfold cubeDivergence
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>abs_nonneg _)]
    exact Finset.sum_le_sum fun j _=>real_heat_DK_abs_lintegral ht j (hq j) hM (hb j) x
  have h2 (j:Fin (n+1)):(∫⁻ x,(∫⁻ y,G j x y) ∂μ)≤ C*(∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|):=by
    have hQ:Measurable (fun y:R245.HeatSpace (n+1)=>ENNReal.ofReal |cubeInput (q j) y|):=
      (continuous_abs.measurable.comp (cubeInput_measurable (hq j))).ennreal_ofReal
    rw [lintegral_lintegral_swap (hG j).aemeasurable,←lintegral_const_mul _ hQ]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy:y∈unitCube (n+1)
    · unfold G
      have hm:Measurable (fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal |R245.heatDK t j x y|):=by
        apply Measurable.ennreal_ofReal
        apply continuous_abs.measurable.comp
        unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_left (heatDK_exterior_lintegral_bound ht j y hy) _
    · have H:cubeInput (q j) y=0:=cubeInput_outside_zero hy
      unfold G
      simp [H]
  calc
    _≤∫⁻ x,(∑ j,∫⁻ y,G j x y) ∂μ:=lintegral_mono h1
    _=∑ j,∫⁻ x,(∫⁻ y,G j x y) ∂μ:=lintegral_finsetSum _ (fun j _=>hGM j)
    _≤∑ j,C*(∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|):=Finset.sum_le_sum fun j _=>h2 j
    _=_:=by rw [←Finset.mul_sum]

theorem exp_neg_le_cubic {u:ℝ} (hu:0< u):Real.exp (-u)≤(3/u)^3:=by
  let v:=u/3
  have hv:0< v:=by dsimp [v];positivity
  have H:v≤ Real.exp v:=(le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have H':Real.exp (-v)≤ v⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ hv).mpr
    have h:=mul_le_mul_of_nonneg_right H (Real.exp_pos (-v)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    rwa [mul_comm] at h
  have hp:=pow_le_pow_left₀ (Real.exp_pos (-v)).le H' 3
  have he:Real.exp (-u)=(Real.exp (-v))^3:=by
    rw [←Real.exp_nat_mul]
    congr 1
    dsimp [v];ring
  rw [he]
  exact hp.trans_eq (by unfold v;field_simp [hu.ne'] <;> ring)

theorem cube_small_time_point_bound {d:ℕ} (hd:0< d) {t:ℝ} (ht:0< t):
    (Real.sqrt t)⁻¹*((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ)^2≤
      (4*48^3:ℝ)*(d:ℝ)^8*t^2:=by
  have hD:0<(d:ℝ):=Nat.cast_pos.mpr hd
  have hu:0<(1/(d:ℝ))^2/(16*t):=by positivity
  have H:=exp_neg_le_cubic hu
  rw [←neg_div] at H
  have hV:(3/((1/(d:ℝ))^2/(16*t)))^3=(48*(d:ℝ)^2*t)^3:=by field_simp [hD.ne',ht.ne'] <;> ring
  rw [hV] at H
  calc
    _≤(Real.sqrt t)⁻¹*((4/Real.sqrt t)*(48*(d:ℝ)^2*t)^3)*(d:ℝ)^2:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity)) (sq_nonneg _)
    _=_:=by
      field_simp [(Real.sqrt_pos.2 ht).ne']; exact (Real.sq_sqrt ht.le).symm

theorem cube_small_exterior_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ j,Measurable (q j))
    {M:ℝ} (hM:0≤ M) (hb:∀ j y,|q j y|≤ M)
    (hsource:∑ j:Fin (n+1),∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|≤((n+1:ℕ):ℝ≥0∞)):
    ∫⁻ t in Ioc (0:ℝ) ((((n+1:ℕ):ℝ)^3)⁻¹),ENNReal.ofReal ((Real.sqrt t)⁻¹)*
      (∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|)≤ ENNReal.ofReal (4*48^3:ℝ):=by
  let d:=n+1
  let a:ℝ:=((d:ℝ)^3)⁻¹
  have hd:0< d:=by unfold d;omega
  have hd':0<(d:ℝ):=Nat.cast_pos.mpr hd
  have ha:0< a:=by dsimp [a];positivity
  let K:ℝ:=(4*48^3:ℝ)*(d:ℝ)^8
  have hK:0≤ K:=by unfold K;positivity
  have hI:IntervalIntegrable (fun t:ℝ=>K*t^2) volume 0 a:=by
    exact (continuous_const.mul (continuous_id.pow (2:ℕ))).intervalIntegrable _ _
  calc
    _≤∫⁻ t in Ioc (0:ℝ) a,ENNReal.ofReal (K*t^2):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hS:=cube_heat_small_exterior_slice ht.1 q hq hM hb
      have H:=mul_le_mul_right (hS.trans (mul_le_mul_right hsource _)) (ENNReal.ofReal ((Real.sqrt t)⁻¹))
      have he:ENNReal.ofReal ((Real.sqrt t)⁻¹)*
        (ENNReal.ofReal ((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ≥0∞)*(d:ℝ≥0∞))=
        ENNReal.ofReal ((Real.sqrt t)⁻¹*((4/Real.sqrt t)*Real.exp (-(1/(d:ℝ))^2/(16*t)))*(d:ℝ)^2):=by
        rw [←ENNReal.ofReal_natCast d,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1;ring
      exact H.trans (he.trans_le (ENNReal.ofReal_le_ofReal (cube_small_time_point_bound hd ht.1)))
    _=ENNReal.ofReal (K*(a^3/3)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hI)
        (Eventually.of_forall fun t=>mul_nonneg hK (sq_nonneg _)),←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,integral_pow]
      norm_num
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      have hd1:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
      have H:K*(a^3/3)=(4*48^3:ℝ)/(3*d):=by
        dsimp [K,a]
        field_simp [hd'.ne'] <;> ring
      rw [H]
      exact div_le_self (by norm_num) (by linarith)

end
end R248.Actual

end

/-! ## R248.ActualCubePhysicalBridge -/

@[expose] public section

/-! Connect the true normalized product heat inequalities to the actual
Euclidean Riesz kernels. The time-truncated physical convolution equals
the actual finite time integral, with Fubini justified by the previously
verified integrable finite-window envelope. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def heatCoordEquiv (d:ℕ):Space d≃ᵐ R245.HeatSpace d:=(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

theorem heatCoord_preserving (d:ℕ):MeasurePreserving (heatCoordEquiv d) volume volume:=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)

theorem gradHeat_translate_eq {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d) (x y:Space d):
    gradHeatReal t i (x-y)=R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y):=by
  rw [gradHeatReal_eq_product t ht i]
  unfold R245.heatDK
  have he:heatCoordEquiv d (x-y)=heatCoordEquiv d x-heatCoordEquiv d y:=rfl
  rw [show (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm (x-y)=heatCoordEquiv d x-heatCoordEquiv d y from he]
  have hK:R245.heatKernel d t (heatCoordEquiv d x-heatCoordEquiv d y) 0=
      R245.heatKernel d t (heatCoordEquiv d x) (heatCoordEquiv d y):=by
    unfold R245.heatKernel R245.heat1
    apply Finset.prod_congr rfl
    intro j _
    simp only [Pi.sub_apply,Pi.zero_apply]
    congr 2 <;> ring
  rw [hK]
  congr 1
  change (0-(heatCoordEquiv d x i-heatCoordEquiv d y i))/(2*t)=_
  ring

def euclideanCubeInput {d:ℕ} (q:R245.HeatSpace d→ℝ) (x:Space d):ℂ:=(cubeInput q (heatCoordEquiv d x):ℂ)

theorem euclideanCubeInput_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (euclideanCubeInput q):=Complex.measurable_ofReal.comp ((cubeInput_measurable hq).comp (heatCoordEquiv d).measurable)

theorem euclideanCubeInput_integrable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    Integrable (euclideanCubeInput q):=
  ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
    (cubeInput_integrable hq hM hb).ofReal

theorem timeKernel_cube_pair {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d) (q:R245.HeatSpace d→ℝ) (x:Space d):
    ∫ y,timeKernel i t (x-y)*euclideanCubeInput q y=
      (timeWeight t*R245.heatR_DK t (cubeInput q) i (heatCoordEquiv d x):ℝ):=by
  have he:∀ y:Space d,timeKernel i t (x-y)*euclideanCubeInput q y=
      ((timeWeight t*(R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y)*cubeInput q (heatCoordEquiv d y))):ℝ):=by
    intro y
    unfold timeKernel gradHeatComplex euclideanCubeInput
    rw [gradHeat_translate_eq ht]
    push_cast
    ring
  simp_rw [he]
  rw [integral_complex_ofReal,integral_const_mul]
  have H: (∫ y:Space d,R245.heatDK t i (heatCoordEquiv d x) (heatCoordEquiv d y)*cubeInput q (heatCoordEquiv d y))=
      ∫ y:R245.HeatSpace d,R245.heatDK t i (heatCoordEquiv d x) y*cubeInput q y:=
    (heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding (fun y=>R245.heatDK t i (heatCoordEquiv d x) y*cubeInput q y)
  rw [H]
  rfl

theorem truncatedKernel_convolution_time {d:ℕ} (i:Fin d) {a b:ℝ} (ha:0< a)
    {f:Space d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:Space d):
    convolution (truncatedKernel i a b) f x=
      ∫ t in Icc a b,∫ y,timeKernel i t (x-y)*f y:=by
  let μ:Measure ℝ:=volume.restrict (Icc a b)
  let B:=fun t:ℝ=>‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t))
  have hK:Measurable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)):=
    (timeKernel_measurable i).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hI:Integrable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)*f p.2) (μ.prod volume):=by
    apply ((kernelSupEnvelope_integrable (d:=d) (b:=b) ha).mul_prod hf.norm).mono'
      (hK.mul (hfm.comp measurable_snd)).aestronglyMeasurable
    have hT:∀ᵐ p:ℝ×Space d ∂μ.prod volume,p.1∈Icc a b:=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>Eventually.of_forall fun _=>ht))
    filter_upwards [hT] with p hp
    change ‖timeKernel i p.1 (x-p.2)*f p.2‖≤ B p.1*‖f p.2‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ht:0< p.1:=ha.trans_le hp.1
    unfold timeKernel B
    rw [norm_mul,Complex.norm_real]
    apply mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound i ht (x-p.2)) (norm_nonneg _)
  rw [convolution_commute_source]
  unfold truncatedKernel
  simp_rw [←integral_mul_const]
  exact (integral_integral_swap hI).symm

theorem timeWeight_abs {t:ℝ} (ht:0< t):|timeWeight t|=(Real.sqrt Real.pi)⁻¹*(Real.sqrt t)⁻¹:=by
  unfold timeWeight
  rw [show -(1:ℝ)/2= -(1/2) by ring,Real.rpow_neg ht.le,←Real.sqrt_eq_rpow,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem truncatedCubeDivergence_time {d:ℕ} {a b:ℝ} (ha:0< a)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M) (x:Space d):
    ∑ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x=
      ((∫ t in Icc a b,timeWeight t*cubeDivergence t q (heatCoordEquiv d x)):ℝ):=by
  let μ:Measure ℝ:=volume.restrict (Icc a b)
  have hI (i:Fin d):Integrable (fun t=>∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y) μ:=by
    have hF:=euclideanCubeInput_integrable (hq i) hM (hb i)
    have hK:Measurable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)):=
      (timeKernel_measurable i).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    have hP:Integrable (fun p:ℝ×Space d=>timeKernel i p.1 (x-p.2)*euclideanCubeInput (q i) p.2) (μ.prod volume):=by
      apply ((kernelSupEnvelope_integrable (d:=d) (b:=b) ha).mul_prod hF.norm).mono'
        (hK.mul ((euclideanCubeInput_measurable (hq i)).comp measurable_snd)).aestronglyMeasurable
      have hT:∀ᵐ p:ℝ×Space d ∂μ.prod volume,p.1∈Icc a b:=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>Eventually.of_forall fun _=>ht))
      filter_upwards [hT] with p hp
      change ‖timeKernel i p.1 (x-p.2)*euclideanCubeInput (q i) p.2‖≤_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold timeKernel
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound i (ha.trans_le hp.1) (x-p.2)) (norm_nonneg _)
    exact hP.integral_prod_left
  have he:∀ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x=
      ∫ t in Icc a b,∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y:=
    fun i=>truncatedKernel_convolution_time i ha (euclideanCubeInput_integrable (hq i) hM (hb i))
      (euclideanCubeInput_measurable (hq i)) x
  simp_rw [he]
  rw [←integral_finsetSum _ (fun i _=>hI i),←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hT:∀ i:Fin d,(∫ y,timeKernel i t (x-y)*euclideanCubeInput (q i) y)=
      ((timeWeight t*R245.heatR_DK t (cubeInput (q i)) i (heatCoordEquiv d x):ℝ):ℂ):=
    fun i=>timeKernel_cube_pair (ha.trans_le ht.1) i (q i) x
  simp_rw [hT,←Complex.ofReal_sum,←Finset.mul_sum,cubeDivergence]

end
end R248.Actual

end

/-! ## R248.ActualCubeWholeTime -/

@[expose] public section

/-! The three physical time regimes assembled with the exact normalized
source energy. This theorem is still stated on the true product heat
representation; the physical Riesz/BMO bridge is a separate module. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeUniformEnergy_eq {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    cubeUniformEnergy q=ENNReal.ofReal (∫ y,q y^2 ∂cubeProb d):=by
  unfold cubeUniformEnergy
  rw [cubeProb_integral_eq,ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (cubeUniform_nonneg _)]
  · exact cubeInput_integrable (hq.pow_const (2:ℕ)) (sq_nonneg _) (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
  · exact Eventually.of_forall fun y=>mul_nonneg (cubeUniform_nonneg _) (sq_nonneg _)

theorem cubeInput_L1_eq {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    ∫⁻ y,ENNReal.ofReal |cubeInput q y|=ENNReal.ofReal (∫ y,|q y| ∂cubeProb d):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (cubeInput_integrable hq hM hb).abs
    (Eventually.of_forall fun _=>abs_nonneg _),cubeProb_integral_eq]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    unfold cubeInput;dsimp only
    rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]

theorem cubeInput_L1_le_one {d:ℕ} {q:R245.HeatSpace d→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M) (hE:∫ y,(q y)^2 ∂cubeProb d≤1):
    ∫⁻ y,ENNReal.ofReal |cubeInput q y|≤1:=by
  rw [cubeInput_L1_eq hq hM hb]
  have H:=probability_Jensen_square (μ:=cubeProb d) (continuous_abs.measurable.comp hq) hM (fun y=>by simpa using hb y)
  change (∫ y,|q y| ∂cubeProb d)^2≤∫ y,|q y|^2 ∂cubeProb d at H
  simp_rw [sq_abs] at H
  have hp:0≤∫ y,|q y| ∂cubeProb d:=integral_nonneg fun _=>abs_nonneg _
  have h:=le_of_sq_le_sq (H.trans (show (∫ y,q y^2 ∂cubeProb d)≤(1:ℝ)^2 by simpa using hE)) (by norm_num:0≤(1:ℝ))
  exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one

def cubeWholeTimeBound (d:ℕ):ℝ≥0∞:=
    ENNReal.ofReal (4*48^3:ℝ)+
      (ENNReal.ofReal (Real.log ((d:ℝ)^3)))^((1:ℝ)/2)*
        (((1/2:ℝ≥0∞)+intervalHardyConstant))^((1:ℝ)/2)+ENNReal.ofReal 4

theorem cube_whole_time_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal ((Real.sqrt t)⁻¹)*
       (∫⁻ x in cubeExterior (n+1),ENNReal.ofReal |cubeDivergence t q x|)≤ cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let a:ℝ:=((d:ℝ)^3)⁻¹
  let F:=fun t:ℝ=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x in cubeExterior d,ENNReal.ofReal |cubeDivergence t q x|)
  have hD:0< d:=by unfold d;omega
  have hd:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hD
  have ha:0< a:=by dsimp [a];positivity
  have ha1:a≤1:=by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hd
  have h1:∑ j:Fin d,∫⁻ y,ENNReal.ofReal |cubeInput (q j) y|≤(d:ℝ≥0∞):=by
    calc
      _≤∑ _j:Fin d,(1:ℝ≥0∞):=Finset.sum_le_sum fun i _=>
        cubeInput_L1_le_one (hq i) hM (hb i) ((Finset.single_le_sum (fun j _=>integral_nonneg fun y=>sq_nonneg (q j y)) (Finset.mem_univ i)).trans hE)
      _=_:=by simp
  have hSmall:=cube_small_exterior_budget q hq hM hb h1
  have hTotalEnergy:∑ i:Fin d,cubeUniformEnergy (q i)≤1:=by
    have H:∀ i:Fin d,cubeUniformEnergy (q i)=ENNReal.ofReal (∫ y,(q i y)^2 ∂cubeProb d):=fun i=>cubeUniformEnergy_eq (hq i) hM (hb i)
    simp_rw [H]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg fun y=>sq_nonneg (q i y))]
    exact (ENNReal.ofReal_le_ofReal hE).trans_eq ENNReal.ofReal_one
  have hMiddle:∫⁻ t in Ioc a 1,F t≤(ENNReal.ofReal (Real.log ((d:ℝ)^3)))^((1:ℝ)/2)*
       (((1/2:ℝ≥0∞)+intervalHardyConstant))^((1:ℝ)/2):=by
    have H:=cubeDivergence_middle_budget ha ha1 q hq hM hb
    have hA:1/a=(d:ℝ)^3:=by dsimp [a];rw [one_div,inv_inv]
    rw [hA] at H
    apply le_trans ?_ (H.trans ?_)
    · apply lintegral_mono
      intro t
      exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    · apply mul_le_mul_right
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact (mul_le_mul_right hTotalEnergy _).trans_eq (mul_one _)
  have hLarge:∫⁻ t in Ioi (1:ℝ),F t≤ ENNReal.ofReal 4:=by
    apply le_trans _ (cubeDivergence_large_budget q hq hM hb hzero |>.trans ?_)
    · apply lintegral_mono
      intro t
      exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    · apply ENNReal.ofReal_le_ofReal
      have H:=Real.sqrt_le_sqrt hE
      rw [Real.sqrt_one] at H
      linarith
  have hEq:Ioi (0:ℝ)=(Ioc 0 a∪Ioc a 1)∪Ioi 1:=by
    ext t; simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Ioc];constructor
    · intro ht
      by_cases h:t≤ a
      · exact Or.inl (Or.inl ⟨ht,h⟩)
      · by_cases h':t≤1
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h,h'⟩)
        · exact Or.inr (lt_of_not_ge h')
    · intro h;rcases h with (h|h)|h
      · exact h.1
      · exact ha.trans h.1
      · exact zero_lt_one.trans h
  change (∫⁻ t in Ioi (0:ℝ),F t)≤_
  rw [hEq]
  exact (lintegral_union_le _ _ _).trans (add_le_add
    ((lintegral_union_le _ _ _).trans (add_le_add hSmall hMiddle)) hLarge)

end
end R248.Actual

end

/-! ## R248.ActualCubeNormalizedExterior -/

@[expose] public section

/-! Normalized true Euclidean exterior estimate, using finite time
truncations, actual product coordinates, Tonelli and Fatou on the
classical Riesz convolution. No singular-internal point is used. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 3500000

def physicalCubeExterior (d:ℕ):Set (Space d):=(heatCoordEquiv d)⁻¹' cubeExterior d

theorem physicalCubeExterior_measurable (d:ℕ):MeasurableSet (physicalCubeExterior d):=
  (heatCoordEquiv d).measurable (cubeExterior_measurable d)

theorem euclideanCubeInput_separated {n:ℕ} (q:R245.HeatSpace (n+1)→ℝ)
    {x:Space (n+1)} (hx:x∈physicalCubeExterior (n+1)):
    ∀ y:Space (n+1),euclideanCubeInput q y≠0→ 1/((n+1:ℕ):ℝ)≤‖x-y‖:=by
  intro y hy
  have hY:heatCoordEquiv (n+1) y∈unitCube (n+1):=by
    by_contra h
    exact hy (by unfold euclideanCubeInput;rw [cubeInput_outside_zero h];norm_num)
  obtain ⟨i,hi⟩:=cubeExterior_displacement hx hY
  have H:‖(x-y) i‖≤‖x-y‖:=PiLp.norm_apply_le _ _
  exact hi.trans (by simpa [Real.norm_eq_abs,heatCoordEquiv,PiLp.sub_apply] using H)

theorem convolution_measurable_actual {d:ℕ} {k f:Space d→ℂ} (hk:Measurable k) (hf:Measurable f):
    Measurable (convolution k f):=by
  have H:Measurable (fun p:Space d×Space d=>k (p.1-p.2)*f p.2):=
    (hk.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  have he:convolution k f=(fun x=>∫ y,k (x-y)*f y):=funext (convolution_commute_source k f)
  rw [he];exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem physicalExterior_lintegral_comp {d:ℕ} (g:R245.HeatSpace d→ℝ≥0∞):
    ∫⁻ x in physicalCubeExterior d,g (heatCoordEquiv d x)=∫⁻ x in cubeExterior d,g x:=by
  rw [←lintegral_indicator (physicalCubeExterior_measurable d),←lintegral_indicator (cubeExterior_measurable d),
    ←(heatCoord_preserving d).lintegral_comp_emb (heatCoordEquiv d).measurableEmbedding]
  apply lintegral_congr
  intro x
  by_cases hx:heatCoordEquiv d x∈cubeExterior d
  · simp [physicalCubeExterior,hx]
  · simp [physicalCubeExterior,hx]

theorem truncated_cube_norm_bound {n:ℕ} {a b:ℝ} (ha:0< a)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
      ‖∑ i:Fin (n+1),convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x‖≤
      ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹
  let μ:=volume.restrict (Icc a b)
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let F:=fun t:ℝ=>fun x:Space d=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*ENNReal.ofReal |cubeDivergence t q (heatCoordEquiv d x)|
  have hF:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry
    exact ((Real.continuous_sqrt.measurable.comp measurable_fst).inv.ennreal_ofReal).mul
      ((_root_.continuous_abs.measurable.comp ((cubeDivergence_heat_measurable q hq).comp
        (show Measurable (fun p:ℝ×Space d=>(p.1,heatCoordEquiv d p.2)) from measurable_fst.prodMk ((heatCoordEquiv d).measurable.comp measurable_snd)))).ennreal_ofReal)
  have hP:∀ x:Space d,ENNReal.ofReal ‖∑ i:Fin d,convolution (truncatedKernel i a b) (euclideanCubeInput (q i)) x‖≤
      C*(∫⁻ t,F t x ∂μ):=by
    intro x
    rw [truncatedCubeDivergence_time ha q hq hM hb,Complex.norm_real,Real.norm_eq_abs]
    change ENNReal.ofReal |∫ t,timeWeight t*cubeDivergence t q (heatCoordEquiv d x) ∂μ|≤_
    have H:=eNorm_integral_le_lintegral_eNorm (μ:=μ) (fun t=>timeWeight t*cubeDivergence t q (heatCoordEquiv d x))
    simp only [eNorm_eq_ofReal_abs] at H
    refine H.trans ?_
    have hM:Measurable (fun t:ℝ=>F t x):=by
      have hPair:Measurable (fun t:ℝ=>(t,x)):=measurable_id.prodMk measurable_const
      change Measurable ((Function.uncurry F) ∘ (fun t:ℝ=>(t,x)))
      exact hF.comp hPair
    rw [←lintegral_const_mul _ hM]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [abs_mul,timeWeight_abs (ha.trans_le ht.1),ENNReal.ofReal_mul (by positivity : 0≤(Real.sqrt Real.pi)⁻¹*(Real.sqrt t)⁻¹),
      ENNReal.ofReal_mul (by positivity : 0≤(Real.sqrt Real.pi)⁻¹)]
    unfold C F
    rw [mul_assoc]
  calc
    _≤∫⁻ x,(C*(∫⁻ t,F t x ∂μ)) ∂ν:=lintegral_mono hP
    _=C*(∫⁻ t,(∫⁻ x,F t x ∂ν) ∂μ):=by
      have hSwap:Measurable (fun p:Space d×ℝ=>(p.2,p.1)):=measurable_snd.prodMk measurable_fst
      have hSw:Measurable (fun p:Space d×ℝ=>F p.2 p.1):=by
        change Measurable ((Function.uncurry F) ∘ (fun p:Space d×ℝ=>(p.2,p.1)))
        exact hF.comp hSwap
      have hM:Measurable (fun x:Space d=>∫⁻ t,F t x ∂μ):=hSw.lintegral_prod_right' (ν:=μ)
      rw [lintegral_const_mul _ hM]
      congr 1
      exact lintegral_lintegral_swap (μ:=ν) (ν:=μ) hSw.aemeasurable
    _≤_:=by
      apply mul_le_mul_right
      have he:∀ t:ℝ,(∫⁻ x,F t x ∂ν)=ENNReal.ofReal ((Real.sqrt t)⁻¹)*
         (∫⁻ x in cubeExterior d,ENNReal.ofReal |cubeDivergence t q x|):=by
        intro t
        unfold F
        have hPair:Measurable (fun x:Space d=>(t,heatCoordEquiv d x)):=measurable_const.prodMk (heatCoordEquiv d).measurable
        have hDiv:Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2):=cubeDivergence_heat_measurable q hq
        have hD:Measurable (fun x:Space d=>cubeDivergence t q (heatCoordEquiv d x)):=by
          change Measurable ((fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2) ∘ (fun x:Space d=>(t,heatCoordEquiv d x)))
          exact hDiv.comp hPair
        have hG:Measurable (fun x:Space d=>ENNReal.ofReal |cubeDivergence t q (heatCoordEquiv d x)|):=(_root_.continuous_abs.measurable.comp hD).ennreal_ofReal
        rw [lintegral_const_mul _ hG]
        have H:=physicalExterior_lintegral_comp (d:=d) (fun x=>ENNReal.ofReal |cubeDivergence t q x|)
        exact congrArg (fun v:ℝ≥0∞=>ENNReal.ofReal ((Real.sqrt t)⁻¹)*v) H
      simp_rw [he]
      exact (lintegral_mono_set (show Icc a b⊆Ioi (0:ℝ) from fun t ht=>ha.trans_le ht.1)).trans
        (cube_whole_time_budget q hq hM hb hzero hE)

theorem normalized_cube_classical_exterior {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M)
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
        ‖∑ i:Fin (n+1),convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖≤
        ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d
  let F:=fun k:ℕ=>fun x:Space d=>ENNReal.ofReal
    ‖∑ i:Fin d,convolution (truncatedKernel i (1/((k:ℝ)+1)) ((k:ℝ)+1)) (euclideanCubeInput (q i)) x‖
  let G:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖
  have hFm:∀ k,Measurable (F k):=by
    intro k
    unfold F
    exact (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual
      (truncatedKernel_measurable i _ _) (euclideanCubeInput_measurable (hq i)))).norm.ennreal_ofReal
  have hLim:∀ᵐ x ∂ν,G x=liminf (fun k=>F k x) atTop:=by
    filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
    have H:∀ i:Fin d,Tendsto (fun k:ℕ=>convolution (truncatedKernel i (1/((k:ℝ)+1)) ((k:ℝ)+1))
        (euclideanCubeInput (q i)) x) atTop
        (𝓝 (convolution (classicalKernel i) (euclideanCubeInput (q i)) x)):=fun i=>
      physical_clock_pointwise_tendsto i (euclideanCubeInput_integrable (hq i) hM (hb i)) (euclideanCubeInput_measurable (hq i))
        x (by positivity : (0:ℝ)<1/(d:ℝ)) (euclideanCubeInput_separated (q i) hx)
    have Hs:=tendsto_finsetSum Finset.univ (fun i _=>H i)
    have HH:Tendsto (fun k=>F k x) atTop (𝓝 (G x)):=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp Hs.norm
    exact HH.liminf_eq.symm
  change (∫⁻ x,G x ∂ν)≤ C
  rw [lintegral_congr_ae hLim]
  exact (lintegral_liminf_le (μ:=ν) hFm).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k=>
    truncated_cube_norm_bound (by positivity : 0<1/((k:ℝ)+1)) q hq hM hb hzero hE))

end
end R248.Actual

end

/-! ## R248.ActualCubeUnboundedExterior -/

@[expose] public section

/-! Actual extension from bounded normalized data to arbitrary normalized
L² atoms, by support truncation, true mean correction and dominated
convergence only on the separated exterior. No unproved Lp-density
principle or singular-point passage is needed. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def realClip {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):ℝ:=if |f x|≤(k:ℝ) then f x else 0

theorem realClip_measurable {α:Type*} [MeasurableSpace α] {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    Measurable (realClip f k):=Measurable.ite (measurableSet_le (_root_.continuous_abs.measurable.comp hf) measurable_const) hf measurable_const

theorem realClip_abs_le {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):|realClip f k x|≤|f x|:=by
  unfold realClip;split <;> simp

theorem realClip_bounded {α:Type*} (f:α→ℝ) (k:ℕ) (x:α):|realClip f k x|≤(k:ℝ):=by
  unfold realClip
  split
  · assumption
  · simp

theorem realClip_tendsto {α:Type*} (f:α→ℝ) (x:α):Tendsto (fun k=>realClip f k x) atTop (𝓝 (f x)):=by
  obtain ⟨N,hN⟩:=exists_nat_ge |f x|
  have H:∀ᶠ k:ℕ in atTop,realClip f k x=f x:=by
    filter_upwards [eventually_ge_atTop N] with k hk
    unfold realClip
    rw [if_pos (hN.trans (by exact_mod_cast hk))]
  exact tendsto_const_nhds.congr' (H.mono (fun _ h=>h.symm))

def correctedRealClip {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ) (k:ℕ) (x:α):ℝ:=
    realClip f k x-∫ y,realClip f k y ∂μ

theorem correctedRealClip_measurable {α:Type*} [MeasurableSpace α] (μ:Measure α) {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    Measurable (correctedRealClip μ f k):=(realClip_measurable hf k).sub_const _

theorem correctedRealClip_bounded {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (k:ℕ) (x:α):|correctedRealClip μ f k x|≤2*(k:ℝ):=by
  unfold correctedRealClip
  exact (abs_sub _ _).trans (by linarith [realClip_bounded f k x,bounded_prob_mean_abs_le (μ:=μ) (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)])

theorem correctedRealClip_zero {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (k:ℕ):
    ∫ x,correctedRealClip μ f k x ∂μ=0:=by
  unfold correctedRealClip
  rw [integral_sub (bounded_prob_integrable (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)) (integrable_const _),integral_const]
  simp

theorem correctedRealClip_energy {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable (fun x=>f x^2) μ) (k:ℕ):
    ∫ x,(correctedRealClip μ f k x)^2 ∂μ≤∫ x,f x^2 ∂μ:=by
  unfold correctedRealClip
  rw [←realVariance_centered (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)]
  unfold realVariance
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  apply integral_mono (bounded_prob_integrable ((realClip_measurable hf k).pow_const (2:ℕ)) (sq_nonneg _)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (realClip_bounded f k x) 2)) hI
  intro x
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (realClip_abs_le f k x) 2

theorem correctedRealClip_dominated {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable f μ) (k:ℕ) (x:α):
    |correctedRealClip μ f k x|≤|f x|+(∫ y,|f y| ∂μ):=by
  unfold correctedRealClip
  have H:|∫ y,realClip f k y ∂μ|≤∫ y,|f y| ∂μ:=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono (bounded_prob_integrable (realClip_measurable hf k) (Nat.cast_nonneg _) (realClip_bounded f k)).norm hI.abs
    exact fun y=>by simpa only [Real.norm_eq_abs] using realClip_abs_le f k y
  exact (abs_sub _ _).trans (add_le_add (realClip_abs_le f k x) H)

theorem correctedRealClip_tendsto {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) (hI:Integrable f μ) (hZ:∫ y,f y ∂μ=0) (x:α):
    Tendsto (fun k=>correctedRealClip μ f k x) atTop (𝓝 (f x)):=by
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) (bound:=fun x=>|f x|)
    (fun k=>(realClip_measurable hf k).aestronglyMeasurable)
    hI.abs (fun k=>Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using realClip_abs_le f k x)
    (Eventually.of_forall (realClip_tendsto f))
  rw [hZ] at H
  simpa only [correctedRealClip,sub_zero] using (realClip_tendsto f x).sub H

theorem cubeInput_integrable_of_prob {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q)
    (hI:Integrable q (cubeProb d)):Integrable (cubeInput q):=by
  have H:Integrable q (volume.withDensity (fun x=>ENNReal.ofReal (cubeUniform x))):=hI
  have HH:Integrable (fun x=>((ENNReal.ofReal (cubeUniform x)).toReal) • q x) volume:=
    (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp H
  exact HH.congr (Eventually.of_forall fun x=>by dsimp only;rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul];rfl)

theorem euclideanCubeInput_integrable_of_prob {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q)
    (hI:Integrable q (cubeProb d)):Integrable (euclideanCubeInput q):=
  ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
    (cubeInput_integrable_of_prob hq hI).ofReal

theorem normalized_cube_unbounded_classical_exterior {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    (hI:∀ i,Integrable (q i) (cubeProb (n+1)))
    (hI2:∀ i,Integrable (fun y=>(q i y)^2) (cubeProb (n+1)))
    (hzero:∀ i:Fin (n+1),∫ y,q i y ∂cubeProb (n+1)=0)
    (hE:∑ i:Fin (n+1),∫ y,(q i y)^2 ∂cubeProb (n+1)≤1):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
      ‖∑ i:Fin (n+1),convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖≤
      ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1):=by
  let d:=n+1
  let ν:Measure (Space d):=volume.restrict (physicalCubeExterior d)
  let C:=ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d
  let Q:=fun k i=>correctedRealClip (cubeProb d) (q i) k
  have hQm:∀ k i,Measurable (Q k i):=fun k i=>correctedRealClip_measurable _ (hq i) k
  have hQzero:∀ k i,∫ y,Q k i y ∂cubeProb d=0:=fun k i=>correctedRealClip_zero _ (hq i) k
  have hQb:∀ k i y,|Q k i y|≤2*(k:ℝ):=fun k i y=>correctedRealClip_bounded _ (hq i) k y
  have hQE:∀ k,∑ i:Fin d,∫ y,(Q k i y)^2 ∂cubeProb d≤1:=fun k=>
    (Finset.sum_le_sum fun i _=>correctedRealClip_energy _ (hq i) (hI2 i) k).trans hE
  let F:=fun k:ℕ=>fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Q k i)) x‖
  let G:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (q i)) x‖
  have hFm:∀ k,Measurable (F k):=fun k=>
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (hQm k i)))).norm.ennreal_ofReal
  have hLim:∀ᵐ x ∂ν,G x=liminf (fun k=>F k x) atTop:=by
    filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
    have H:∀ i:Fin d,Tendsto (fun k=>convolution (classicalKernel i) (euclideanCubeInput (Q k i)) x) atTop
      (𝓝 (convolution (classicalKernel i) (euclideanCubeInput (q i)) x)):=by
      intro i
      let B:=fun y:R245.HeatSpace d=>|q i y|+∫ z,|q i z| ∂cubeProb d
      have hBm:Measurable B:=(_root_.continuous_abs.measurable.comp (hq i)).add_const _
      have hBI:Integrable B (cubeProb d):=(hI i).abs.add (integrable_const _)
      let D:=fun y:Space d=>(rieszConstant d/(1/(d:ℝ))^d)*cubeInput B (heatCoordEquiv d y)
      have hDI:Integrable D:=(((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mpr
        (cubeInput_integrable_of_prob hBm hBI)).const_mul _
      simp_rw [convolution_commute_source]
      apply tendsto_integral_of_dominated_convergence D
        (fun k=>(((classicalKernel_measurable i).comp (measurable_const.sub measurable_id)).mul
          (euclideanCubeInput_measurable (hQm k i))).aestronglyMeasurable) hDI
      · intro k
        exact Eventually.of_forall fun y=>by
          change ‖classicalKernel i (x-y)*euclideanCubeInput (Q k i) y‖≤D y
          by_cases hy:heatCoordEquiv d y∈unitCube d
          · have hSep:1/(d:ℝ)≤‖x-y‖:=by
              obtain ⟨l,hl⟩:=cubeExterior_displacement hx hy
              exact hl.trans (by simpa [Real.norm_eq_abs,heatCoordEquiv,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) l)
            rw [norm_mul,show ‖euclideanCubeInput (Q k i) y‖=|cubeInput (Q k i) (heatCoordEquiv d y)| by
              unfold euclideanCubeInput;rw [Complex.norm_real,Real.norm_eq_abs]]
            unfold cubeInput D
            rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
            exact (mul_le_mul (classicalKernel_far_norm i _ (by positivity) hSep)
              (mul_le_mul_of_nonneg_left (correctedRealClip_dominated _ (hq i) (hI i) k _) (cubeUniform_nonneg _))
              (mul_nonneg (cubeUniform_nonneg _) (abs_nonneg _)) (by have :=rieszConstant_pos d;positivity))
          · unfold euclideanCubeInput D
            rw [cubeInput_outside_zero hy,cubeInput_outside_zero hy]
            simp
      · exact Eventually.of_forall fun y=>by
          have H:=correctedRealClip_tendsto (cubeProb d) (hq i) (hI i) (hzero i) (heatCoordEquiv d y)
          exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul H))
    have Hs:=tendsto_finsetSum Finset.univ (fun i _=>H i)
    have HH:Tendsto (fun k=>F k x) atTop (𝓝 (G x)):=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp Hs.norm
    exact HH.liminf_eq.symm
  change (∫⁻ x,G x ∂ν)≤ C
  rw [lintegral_congr_ae hLim]
  refine (lintegral_liminf_le (μ:=ν) hFm).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k=>?_))
  exact normalized_cube_classical_exterior (Q k) (hQm k) (by positivity) (hQb k) (hQzero k) (hQE k)

end
end R248.Actual

end

/-! ## R248.ActualBMOReceiver -/

@[expose] public section

/-! Actual conversion of geometric Riesz divergence atom bounds to the
true normalized ball/cube truncated endpoint norm. The outstanding
geometric exterior estimate is an explicit input here; the receiver
itself is proven and imposes no hidden operator norm or duality premise. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem atom_coord_indicator_ae {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hA:IsBMOAtom S A) (i:ι):
    (A i:Space d → ℂ)=ᵐ[volume] S.indicator (A i):=by
  classical
  filter_upwards [hA.1 i] with x hx
  by_cases h:x∈S
  · simp [h]
  · rw [Set.indicator_of_notMem h]
    exact hx h

theorem atom_integrable {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hS:MeasurableSet S) (hfin:volume S<∞) (hA:IsBMOAtom S A) (i:ι):
    Integrable (A i:Space d → ℂ):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hi:Integrable (A i:Space d → ℂ) (volume.restrict S):=((Lp.memLp (A i)).restrict S).integrable (by norm_num)
  exact ((integrable_indicator_iff hS).mpr hi).congr (atom_coord_indicator_ae hA i).symm

theorem atom_integral_zero {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hS:MeasurableSet S) (hA:IsBMOAtom S A) (i:ι):
    ∫ x,A i x=0:=by
  rw [integral_congr_ae (atom_coord_indicator_ae hA i),integral_indicator hS]
  exact hA.2.1 i

theorem actual_bounded_pairing_le_l1 {d:ℕ} (f g:L2Space d) (hf:∀ᵐ x ∂volume,‖f x‖ ≤ 1)
    (hg:Integrable (g:Space d → ℂ)):
    ‖inner ℂ g f‖ ≤ ∫ x,‖g x‖:=by
  rw [L2.inner_def]
  apply norm_integral_le_of_norm_le hg.norm
  filter_upwards [hf] with x hx
  rw [RCLike.inner_apply,norm_mul]
  simp only [Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem atom_receiver_local_two {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (f:L2Space d)
    (hf:∀ᵐ x ∂volume,‖f x‖ ≤ 1) (L:ℝ)
    (hdiv:∀ A:Fin d → L2Space d,IsBMOAtom S A → 
      Integrable (rieszDivergence A:Space d → ℂ) ∧ ∫ x,‖rieszDivergence A x‖ ≤ L):
    localOscillation .two S (fun j:Fin d=>riesz j f) ≤ L:=by
  obtain ⟨A,hA,hE⟩:=actual_oscillation_atom S hS hpos hfin (fun j:Fin d=>riesz j f)
  obtain ⟨hI,hL⟩:=hdiv A hA
  have H:=actual_bounded_pairing_le_l1 f (rieszDivergence A) hf hI
  rw [riesz_divergence_pairing,hE,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (localOscillation_nonneg .two S _)] at H
  exact H.trans hL

theorem truncated_vector_of_actual_atoms {d:ℕ} (b:GeometricBasis) (p:OscExponent) (L:ℝ)
    (hdiv:∀ (c:Space d) (r:ℝ),0 < r → ∀ A:Fin d → L2Space d,
      IsBMOAtom (geometricRegion b c r) A → 
        Integrable (rieszDivergence A:Space d → ℂ) ∧ ∫ x,‖rieszDivergence A x‖ ≤ L):
    truncatedRieszVectorNorm d b p ≤ ENNReal.ofReal L:=by
  unfold truncatedRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  let S:=geometricRegion b c r.val
  obtain ⟨hp,hfin⟩:=region_volume_pos_finite b c r.val r.property
  have h2:=atom_receiver_local_two S (geometricRegion_closed b c r.val).measurableSet
    hp hfin f.val f.property L (hdiv c r.val r.property)
  apply ENNReal.ofReal_le_ofReal
  cases p with
  | two=>exact h2
  | one=>exact (finite_local_osc_one_le_two S hp hfin _).trans h2

theorem finite_restricted_L2_L1 {d:ℕ} (T:Set (Space d)) (hpos:0 < volume T) (hfin:volume T<∞)
    (f:L2Space d):
    ∫ x in T,‖f x‖ ≤ Real.sqrt (regionVolume T)*‖f‖:=by
  let μ:Measure (Space d):=volume.restrict T
  letI:IsFiniteMeasure μ:=⟨by simp [μ,hfin]⟩
  let v:=regionVolume T
  have hv:0 < v:=regionVolume_pos T hpos hfin
  let h:Space d → ℝ:=fun x=>‖f x‖
  have hH:Integrable h μ:=(((Lp.memLp f).restrict T).norm.integrable (by norm_num))
  have hI:Integrable (fun x=>h x^2) μ:=(l2_norm_sq_integrable f).restrict
  let a:=v⁻¹*∫ x,h x ∂μ
  have ha:0 ≤ a:=mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>norm_nonneg _)
  have hn:0 ≤ ∫ x,(h x-a)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have he:(fun x=>(h x-a)^2)=(fun x=>(h x^2-2*a*h x)+a^2):=by ext x;ring
  have hSub:Integrable (fun x=>h x^2-2*a*h x) μ:=hI.sub (hH.const_mul (2*a))
  rw [he,integral_add hSub (integrable_const (a^2)),integral_sub hI (hH.const_mul (2*a)),
    integral_const_mul,integral_const] at hn
  simp only [Measure.real,μ,Measure.restrict_apply_univ] at hn
  change 0 ≤ (∫ x,h x^2 ∂μ)-2*a*(∫ x,h x ∂μ)+v*a^2 at hn
  have haeq:a*v=∫ x,h x ∂μ:=by dsimp [a];field_simp
  have hsq:a^2*v ≤ ∫ x,h x^2 ∂μ:=by rw [←haeq] at hn;nlinarith
  have hglobal:(∫ x,h x^2 ∂μ) ≤ ‖f‖^2:=by
    rw [l2_norm_sq_integral]
    exact integral_mono_measure (Measure.restrict_le_self) (Eventually.of_forall fun x=>sq_nonneg _) (l2_norm_sq_integrable f)
  have hsq2:(a*v)^2 ≤ (Real.sqrt v*‖f‖)^2:=by
    simp only [mul_pow,Real.sq_sqrt hv.le]
    nlinarith [mul_le_mul_of_nonneg_right (hsq.trans hglobal) hv.le]
  rw [←haeq]
  exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem atom_near_receiver {d:ℕ} {S T:Set (Space d)} {A:Fin d → L2Space d}
    (hSpos:0 < volume S) (hSfin:volume S<∞) (hTpos:0 < volume T) (hTfin:volume T<∞)
    (hA:IsBMOAtom S A):
    ∫ x in T,‖rieszDivergence A x‖ ≤ Real.sqrt (regionVolume T/regionVolume S):=by
  have hs:0 < regionVolume S:=regionVolume_pos S hSpos hSfin
  have ht:0 < regionVolume T:=regionVolume_pos T hTpos hTfin
  have hL:=finite_restricted_L2_L1 T hTpos hTfin (rieszDivergence A)
  have henergy:‖rieszDivergence A‖^2 ≤ (regionVolume S)⁻¹:=(riesz_divergence_energy_le A).trans hA.2.2
  have hnorm:‖rieszDivergence A‖ ≤ Real.sqrt (regionVolume S)⁻¹:=
    (Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hs.le)).mpr henergy
  refine hL.trans ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [←Real.sqrt_mul ht.le,div_eq_mul_inv]

end
end R248.Actual

end

/-! ## R248.ActualFiniteDimEndpoint -/

@[expose] public section

/-! A genuine finite-dimensional endpoint fallback, needed only to cover
the finite range of dimensions omitted by sharp asymptotics. No uniform
dimension estimate is asserted. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex Metric Finset
open scoped ENNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def atomRep {d:ℕ} (S:Set (Space d)) (a:L2Space d):Space d→ℂ:=S.indicator a

theorem atomRep_measurable {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (a:L2Space d):
    Measurable (atomRep S a):=(Lp.stronglyMeasurable a).measurable.indicator hS

theorem atomRep_ae {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    atomRep S (A i)=ᵐ[volume] A i:=(atom_coord_indicator_ae hA i).symm

theorem atomRep_memLp {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    MemLp (atomRep S (A i)) 2 volume:=(memLp_congr_ae (atomRep_ae hA i)).mpr (Lp.memLp _)

theorem atomRep_toLp {d:ℕ} {S:Set (Space d)} {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    (atomRep_memLp hA i).toLp _=A i:=by
  apply Lp.ext
  exact ((atomRep_memLp hA i).coeFn_toLp).trans (atomRep_ae hA i)

theorem atomRep_integral_zero {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    ∫ y,atomRep S (A i) y=0:=by
  rw [integral_congr_ae (atomRep_ae hA i)]
  exact atom_integral_zero hS hA i

theorem atomRep_integrable {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (hfin:volume S<∞)
    {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    Integrable (atomRep S (A i)):=(atom_integrable hS hfin hA i).congr (atomRep_ae hA i).symm

theorem atomRep_L1_le_one {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S) (hpos:0< volume S) (hfin:volume S<∞)
    {A:Fin d→L2Space d} (hA:IsBMOAtom S A) (i:Fin d):
    ∫ y,‖atomRep S (A i) y‖≤1:=by
  have hp:=regionVolume_pos S hpos hfin
  have he:(fun y=>‖atomRep S (A i) y‖)=S.indicator (fun y=>‖A i y‖):=funext fun y=>by
    unfold atomRep
    by_cases hy:y∈S <;> simp [hy]
  rw [he,integral_indicator hS]
  have hL:=finite_restricted_L2_L1 S hpos hfin (A i)
  have hsq:‖A i‖^2≤(regionVolume S)⁻¹:=
    (Finset.single_le_sum (fun j _=>sq_nonneg ‖A j‖) (Finset.mem_univ i)).trans hA.2.2
  have hn:‖A i‖≤ Real.sqrt (regionVolume S)⁻¹:=(Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hp.le)).mpr hsq
  refine hL.trans ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [←Real.sqrt_mul hp.le,mul_inv_cancel₀ hp.ne',Real.sqrt_one]

theorem classicalKernel_odd {d:ℕ} (i:Fin d) (x:Space d):
    classicalKernel i (-x)= -classicalKernel i x:=by
  unfold classicalKernel
  simp only [PiLp.neg_apply,norm_neg]
  push_cast
  ring

theorem classicalKernel_centered_difference {d:ℕ} (i:Fin d) (c x y:Space d)
    (hx:x-c≠0) (hfar:2*‖y-c‖≤‖x-c‖):
    ‖classicalKernel i (x-y)-classicalKernel i (x-c)‖≤
      kernelDecayConstant d*‖y-c‖/‖x-c‖^(d+1):=by
  have H:=classicalKernel_difference_decay i (y-c) (x-c) hx hfar
  rw [show y-c-(x-c)= -(x-y) by abel,classicalKernel_odd,classicalKernel_odd] at H
  rw [show -classicalKernel i (x-y)- -classicalKernel i (x-c)= -(classicalKernel i (x-y)-classicalKernel i (x-c)) by ring,norm_neg] at H
  exact H

theorem fixedKernelDecayConstant_nonneg (d:ℕ):0≤ kernelDecayConstant d:=by
  unfold kernelDecayConstant
  have :=rieszConstant_pos d
  positivity

def fixedFarMajorant {d:ℕ} (c:Space d) (R:ℝ) (x:Space d):ℝ:=
    (R^d)⁻¹*radialTail d ‖R⁻¹ • (x-c)‖

theorem radialTail_nonneg (d:ℕ) (u:ℝ):0≤ radialTail d u:=by
  unfold radialTail
  by_cases hu:u∈Ioi (1:ℝ)
  · rw [indicator_of_mem hu];exact Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hu)) _
  · rw [indicator_of_notMem hu]

theorem fixedFarMajorant_integrable {d:ℕ} (hd:0< d) (c:Space d) {R:ℝ} (hR:0< R):
    Integrable (fixedFarMajorant c R):=by
  let F:Space d→ℝ:=fun x=>radialTail d ‖x‖
  have h0:Integrable F:=radialTail_integrable hd
  have h1:Integrable (fun x:Space d=>F (R⁻¹ • x)):=
    (integrable_comp_smul_iff volume F (inv_ne_zero hR.ne')).mpr h0
  have h2:Integrable (fun x:Space d=>F (R⁻¹ • (x-c))):=by
    simpa only [sub_eq_add_neg] using h1.comp_add_right (-c)
  exact h2.const_mul _

theorem fixedFarMajorant_integral {d:ℕ} (c:Space d) {R:ℝ} (hR:0< R):
    ∫ x,fixedFarMajorant c R x=∫ x:Space d,radialTail d ‖x‖:=by
  unfold fixedFarMajorant
  rw [integral_const_mul]
  have H:∫ x:Space d,radialTail d ‖R⁻¹ • (x-c)‖=∫ x:Space d,radialTail d ‖R⁻¹ • x‖:=by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ:=volume) (fun x:Space d=>radialTail d ‖R⁻¹ • x‖) (-c)
  rw [H,Measure.integral_comp_inv_smul_of_nonneg volume (fun x:Space d=>radialTail d ‖x‖) hR.le,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp [hR.ne']

theorem fixedFarMajorant_formula {d:ℕ} (c x:Space d) {R:ℝ} (hR:0< R) (hx:R<‖x-c‖):
    fixedFarMajorant c R x=R/‖x-c‖^(d+1):=by
  have hN:0<‖x-c‖:=hR.trans hx
  unfold fixedFarMajorant radialTail
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have hU: R⁻¹*‖x-c‖∈Ioi (1:ℝ):=by
    change 1< R⁻¹*‖x-c‖
    exact (lt_inv_mul_iff₀ hR).mpr (by simpa using hx)
  rw [indicator_of_mem hU,show -(d:ℝ)-1= -((d+1:ℕ):ℝ) by push_cast;ring,Real.rpow_neg (by positivity),Real.rpow_natCast]
  rw [mul_pow,inv_pow,pow_succ R]
  field_simp [hR.ne',hN.ne'] <;> ring

theorem fixedFarMajorant_nonneg {d:ℕ} (c x:Space d) {R:ℝ} (hR:0< R):0≤ fixedFarMajorant c R x:=
  mul_nonneg (by positivity) (radialTail_nonneg _ _)


theorem fixedDim_atom_far_convolution {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0< volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c x:Space d) {R:ℝ} (hR:0< R) (hcover:S⊆closedBall c R) (hx:2*R<‖x-c‖) (i:Fin d):
    ‖convolution (classicalKernel i) (atomRep S (A i)) x‖≤ kernelDecayConstant d*fixedFarMajorant c R x:=by
  let f:=atomRep S (A i)
  let C:=kernelDecayConstant d*R/‖x-c‖^(d+1)
  have hC:0≤ C:=by dsimp [C];have :=fixedKernelDecayConstant_nonneg d;positivity
  have hN:0<‖x-c‖:=by linarith
  have hf:=atomRep_integrable hS hfin hA i
  have hfm:=atomRep_measurable hS (A i)
  have hZ:=atomRep_integral_zero hS hA i
  have hsep:∀ y,f y≠0→ R≤‖x-y‖:=by
    intro y hy
    have hs:y∈S:=by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hdist:‖y-c‖≤ R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
    have H:=norm_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by abel] at H
    linarith
  have hK:Integrable (fun y=>classicalKernel i (x-y)*f y):=by
    have hM:Measurable (fun y=>classicalKernel i (x-y)*f y):=
      ((classicalKernel_measurable i).comp (measurable_const.sub measurable_id)).mul hfm
    apply (hf.norm.const_mul (rieszConstant d/R^d)).mono' hM.aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      by_cases hy:f y=0
      · change ‖classicalKernel i (x-y)*f y‖≤_ * ‖f y‖
        simp only [hy,mul_zero,norm_zero,le_refl]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (classicalKernel_far_norm i _ hR (hsep y hy)) (norm_nonneg _)
  have hH:Integrable (fun y=>classicalKernel i (x-c)*f y):=hf.const_mul _
  have hEq:(∫ y,(classicalKernel i (x-y)-classicalKernel i (x-c))*f y)=
      (∫ y,classicalKernel i (x-y)*f y):=by
    simp_rw [sub_mul]
    rw [integral_sub hK hH,integral_const_mul,hZ,mul_zero,sub_zero]
  rw [convolution_commute_source,←hEq]
  have hD:∀ y,‖(classicalKernel i (x-y)-classicalKernel i (x-c))*f y‖≤ C*‖f y‖:=by
    intro y
    by_cases hy:f y=0
    · simp only [hy,mul_zero,norm_zero,le_refl]
    · have hs:y∈S:=by
        exact Classical.byContradiction (fun hh=>hy (show f y=0 from indicator_of_notMem hh _))
      have hdist:‖y-c‖≤ R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (classicalKernel_centered_difference i c x y (norm_pos_iff.mp hN) (by linarith)).trans ?_
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (fixedKernelDecayConstant_nonneg d)) (by positivity)
  calc
    _≤∫ y,C*‖f y‖:=norm_integral_le_of_norm_le (hf.norm.const_mul C) (Eventually.of_forall hD)
    _≤ C:=by
      rw [integral_const_mul]
      exact mul_le_of_le_one_right hC (atomRep_L1_le_one hS hpos hfin hA i)
    _=_:=by rw [fixedFarMajorant_formula c x hR (by linarith)];dsimp [C];ring

theorem fixedDim_atom_far_ae {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0< volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c:Space d) {R:ℝ} (hR:0< R) (hcover:S⊆closedBall c R):
    ∀ᵐ x ∂volume,2*R<‖x-c‖→‖rieszDivergence A x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=by
  have hAi (i:Fin d):∀ᵐ x ∂volume,2*R<‖x-c‖→
    ‖riesz i (A i) x‖≤ kernelDecayConstant d*fixedFarMajorant c R x:=by
    have H:=riesz_ae_classical_off_support i (atomRep_integrable hS hfin hA i)
      (atomRep_measurable hS (A i)) (atomRep_memLp hA i)
    rw [atomRep_toLp hA i] at H
    filter_upwards [H] with x h hx
    have hsep:∀ y,atomRep S (A i) y≠0→R≤‖x-y‖:=by
      intro y hy
      have hs:y∈S:=by by_contra h';exact hy (indicator_of_notMem h' _)
      have hdist:‖y-c‖≤ R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hcover hs
      have hh:=norm_add_le (x-y) (y-c)
      rw [show x-y+(y-c)=x-c by abel] at hh
      linarith
    rw [h ⟨R,hR,hsep⟩]
    exact fixedDim_atom_far_convolution hS hpos hfin hA c x hR hcover hx i
  have hAll:∀ᵐ x ∂volume,∀ i:Fin d,2*R<‖x-c‖→
    ‖riesz i (A i) x‖≤ kernelDecayConstant d*fixedFarMajorant c R x:=ae_all_iff.2 hAi
  have hEq:=finite_lp_sum_ae Finset.univ (fun i:Fin d=>riesz i (A i))
  filter_upwards [hAll,hEq] with x h he hx
  unfold rieszDivergence
  rw [he]
  calc
    _≤∑ i:Fin d,‖riesz i (A i) x‖:=norm_sum_le _ _
    _≤∑ i:Fin d,kernelDecayConstant d*fixedFarMajorant c R x:=Finset.sum_le_sum fun i _=>h i hx
    _=_:=by simp [mul_assoc]

theorem fixedDim_atom_L1_of_cover {d:ℕ} (hd:0< d) {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0< volume S) (hfin:volume S<∞) {A:Fin d→L2Space d} (hA:IsBMOAtom S A)
    (c:Space d) {R:ℝ} (hR:0< R) (hcover:S⊆closedBall c R):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤ Real.sqrt (regionVolume (closedBall c (2*R))/regionVolume S)+
        ((d:ℝ)*kernelDecayConstant d)*(∫ x:Space d,radialTail d ‖x‖):=by
  let T:=closedBall c (2*R)
  let v:=rieszDivergence A
  have hT:MeasurableSet T:=isClosed_closedBall.measurableSet
  have hTpos:0< volume T:=(measure_ball_pos volume c (by positivity : 0<2*R)).trans_le (measure_mono ball_subset_closedBall)
  have hTfin:volume T<∞:=(isCompact_closedBall c (2*R)).measure_lt_top
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by simp [hTfin]⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hG:=fixedFarMajorant_integrable hd c hR
  have hFar:IntegrableOn (v:Space d→ℂ) Tᶜ:=by
    apply ((hG.const_mul ((d:ℝ)*kernelDecayConstant d)).restrict (s:=Tᶜ)).mono' (Lp.aestronglyMeasurable v).restrict
    have hAE:∀ᵐ x ∂volume.restrict Tᶜ,2*R<‖x-c‖→‖v x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=
      ae_restrict_of_ae (fixedDim_atom_far_ae hS hpos hfin hA c hR hcover)
    filter_upwards [hAE,ae_restrict_mem hT.compl] with x h hx
    exact h (by simpa [T,Metric.mem_closedBall,dist_eq_norm,not_le] using hx)
  have hI:Integrable (v:Space d→ℂ):=by
    simpa [IntegrableOn,Measure.restrict_univ] using hNear.union hFar
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  apply add_le_add (atom_near_receiver hpos hfin hTpos hTfin hA)
  have hB:0≤(d:ℝ)*kernelDecayConstant d:=mul_nonneg (Nat.cast_nonneg _) (fixedKernelDecayConstant_nonneg d)
  calc
    _≤∫ x in Tᶜ,((d:ℝ)*kernelDecayConstant d)*fixedFarMajorant c R x:=by
      apply integral_mono_ae hFar.norm ((hG.const_mul _).restrict)
      have hAE:∀ᵐ x ∂volume.restrict Tᶜ,2*R<‖x-c‖→‖v x‖≤(d:ℝ)*kernelDecayConstant d*fixedFarMajorant c R x:=
        ae_restrict_of_ae (fixedDim_atom_far_ae hS hpos hfin hA c hR hcover)
      filter_upwards [hAE,ae_restrict_mem hT.compl] with x h hx
      exact h (by simpa [T,Metric.mem_closedBall,dist_eq_norm,not_le] using hx)
    _≤∫ x,((d:ℝ)*kernelDecayConstant d)*fixedFarMajorant c R x:=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x=>mul_nonneg hB (fixedFarMajorant_nonneg c x hR))
        (hG.const_mul _)
    _=_:=by rw [integral_const_mul,fixedFarMajorant_integral c hR]


def fixedDimRieszBound (d:ℕ):ℝ:=
    Real.sqrt ((2*Real.sqrt d)^d)+((d:ℝ)*kernelDecayConstant d)*(∫ x:Space d,radialTail d ‖x‖)

theorem fixedDim_near_volume_ratio {d:ℕ} (hd:0< d) (b:GeometricBasis) (c:Space d) {r:ℝ} (hr:0< r):
    regionVolume (closedBall c (2*(r*Real.sqrt d)))/regionVolume (geometricRegion b c r)≤(2*Real.sqrt d)^d:=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  have hp:=region_volume_pos_finite b c r hr
  have hS:=regionVolume_pos _ hp.1 hp.2
  have hB:regionVolume (ball c r)≤ regionVolume (geometricRegion b c r):=
    ENNReal.toReal_mono hp.2.ne (measure_mono (geometricRegion_contains_ball b c r))
  have hV:regionVolume (ball c r)=r^d*regionVolume (ball (0:Space d) 1):=by
    unfold regionVolume
    rw [Measure.addHaar_ball volume c hr.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hR:0≤2*(r*Real.sqrt d):=by positivity
  have hT:regionVolume (closedBall c (2*(r*Real.sqrt d)))=(2*(r*Real.sqrt d))^d*regionVolume (ball (0:Space d) 1):=by
    unfold regionVolume
    rw [Measure.addHaar_closedBall volume c hR,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hR _)]
  apply (div_le_iff₀ hS).mpr
  rw [hT]
  have H:=mul_le_mul_of_nonneg_left hB (by positivity : 0≤(2*Real.sqrt d)^d)
  rw [hV] at H
  exact (show (2*(r*Real.sqrt d))^d*regionVolume (ball (0:Space d) 1)=
      (2*Real.sqrt d)^d*(r^d*regionVolume (ball (0:Space d) 1)) by rw [show 2*(r*Real.sqrt d)=(2*Real.sqrt d)*r by ring,mul_pow];ring).trans_le H

theorem fixedDim_truncated_vector_bound {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent):
    truncatedRieszVectorNorm d b p≤ ENNReal.ofReal (fixedDimRieszBound d):=by
  apply truncated_vector_of_actual_atoms b p
  intro c r hr A hA
  have hS:MeasurableSet (geometricRegion b c r):=(geometricRegion_closed b c r).measurableSet
  have hp:=region_volume_pos_finite b c r hr
  have hR:0< r*Real.sqrt d:=by positivity
  have h:=fixedDim_atom_L1_of_cover hd hS hp.1 hp.2 hA c hR (geometricRegion_bounded b c hr.le)
  exact ⟨h.1,h.2.trans (add_le_add_left (Real.sqrt_le_sqrt (fixedDim_near_volume_ratio hd b c hr)) _)⟩

end
end R248.Actual

end

/-! ## R248.ActualCubeAffine -/

@[expose] public section

/-! Actual affine normalization of geometric cube atoms. All volume and
kernel homogeneity factors are explicit and derived from genuine Haar
Lebesgue measure. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeRegion_volume_formula {d:ℕ} (c:Space d) {r:ℝ} (hr:0< r):
    volume (geometricRegion .cube c r)=ENNReal.ofReal ((2*r)^d):=by
  let E:=heatCoordEquiv d
  let T:Set (R245.HeatSpace d):=Set.pi Set.univ (fun i=>Icc (c i-r) (c i+r))
  have hTm:MeasurableSet T:=MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Icc)
  have he:geometricRegion .cube c r=E⁻¹' T:=by
    ext x
    unfold geometricRegion T
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc]
    constructor
    · intro h i
      have H:=abs_le.mp (h i)
      exact ⟨by change c i-r≤ x i;linarith [H.1],by change x i≤ c i+r;linarith [H.2]⟩
    · intro h i
      have H:=h i
      change c i-r≤ x i ∧ x i≤ c i+r at H
      exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  rw [he,(heatCoord_preserving d).measure_preimage hTm.nullMeasurableSet]
  unfold T
  rw [volume_pi,Measure.pi_pi]
  simp_rw [Real.volume_Icc,show ∀ i:Fin d,c i+r-(c i-r)=2*r from fun i=>by ring]
  simp [ENNReal.ofReal_pow (by positivity : 0≤2*r)]

theorem cubeRegion_volume_real {d:ℕ} (c:Space d) {r:ℝ} (hr:0< r):
    regionVolume (geometricRegion .cube c r)=(2*r)^d:=by
  unfold regionVolume
  rw [cubeRegion_volume_formula c hr,ENNReal.toReal_ofReal (by positivity)]

theorem affine_integral {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:Space d→F) (c:Space d) {r:ℝ} (hr:0< r):
    ∫ x,f (c+r • x)=(r^d)⁻¹ • ∫ y,f y:=by
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (Space d)) (fun y=>f (c+y)) r (hR:=hr.le)
  rw [finrank_euclideanSpace_fin,integral_add_left_eq_self] at H
  exact H

theorem affine_integrable {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:Space d→F} (hf:Integrable f) (c:Space d) {r:ℝ} (hr:0< r):
    Integrable (fun x=>f (c+r • x)):=by
  exact (hf.comp_add_left c).comp_smul hr.ne'

theorem affine_cube_membership {d:ℕ} (c:Space d) {r:ℝ} (hr:0< r) (x:Space d):
    c+r • x∈geometricRegion .cube c r ↔heatCoordEquiv d x∈unitCube d:=by
  unfold geometricRegion unitCube
  change (∀ i:Fin d,|(c+r • x) i-c i| ≤ r) ↔∀ i:Fin d,heatCoordEquiv d x i∈intervalI
  simp only [PiLp.add_apply,PiLp.smul_apply,add_sub_cancel_left,smul_eq_mul,abs_mul,abs_of_pos hr]
  constructor
  · intro h i
    change -1≤ x i ∧ x i≤1
    exact abs_le.mp ((mul_le_iff_le_one_right hr).mp (h i))
  · intro h i
    exact mul_le_of_le_one_right hr.le (abs_le.mpr (h i))

theorem classicalKernel_smul {d:ℕ} (i:Fin d) {r:ℝ} (hr:0< r) (x:Space d):
    classicalKernel i (r • x)=((r^d)⁻¹:ℝ) • classicalKernel i x:=by
  by_cases hx:x=0
  · subst x;simp [classicalKernel]
  · have hn:‖x‖≠0:=norm_ne_zero_iff.mpr hx
    unfold classicalKernel
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,PiLp.smul_apply,smul_eq_mul,mul_pow,pow_succ r d]
    rw [Complex.real_smul,←Complex.ofReal_mul]
    congr 1
    field_simp [hr.ne',hn] <;> ring

def normalizedAffineDatum {d:ℕ} (f:Space d→ℝ) (c:Space d) (r:ℝ) (y:R245.HeatSpace d):ℝ:=
    (2*r)^d*f (c+r • (heatCoordEquiv d).symm y)

theorem normalizedAffineDatum_measurable {d:ℕ} {f:Space d→ℝ} (hf:Measurable f) (c:Space d) (r:ℝ):
    Measurable (normalizedAffineDatum f c r):=
  measurable_const.mul (hf.comp (((heatCoordEquiv d).symm.measurable.const_smul r).const_add c))

theorem normalizedAffineDatum_input_eq {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0< r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0) (x:Space d):
    cubeInput (normalizedAffineDatum f c r) (heatCoordEquiv d x)=r^d*f (c+r • x):=by
  unfold cubeInput normalizedAffineDatum
  rw [MeasurableEquiv.symm_apply_apply,cubeUniform_indicator]
  by_cases hx:heatCoordEquiv d x∈unitCube d
  · rw [indicator_of_mem hx]
    rw [mul_pow]
    have H:(1/2:ℝ)^d*2^d=1:=by rw [←mul_pow];norm_num
    calc
      _=((1/2:ℝ)^d*2^d)*r^d*f (c+r • x):=by ring
      _=_:=by rw [H,one_mul]
  · rw [indicator_of_notMem hx,hS _ (fun h=>hx ((affine_cube_membership c hr x).mp h))]
    simp

theorem normalizedAffineDatum_mean {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0< r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    ∫ y,normalizedAffineDatum f c r y ∂cubeProb d=∫ x,f x:=by
  rw [cubeProb_integral_eq]
  have H:∫ y,cubeInput (normalizedAffineDatum f c r) y=∫ x,cubeInput (normalizedAffineDatum f c r) (heatCoordEquiv d x):=
    ((heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding _).symm
  change (∫ y,cubeInput (normalizedAffineDatum f c r) y)=_
  rw [H]
  simp_rw [normalizedAffineDatum_input_eq c hr hS,integral_const_mul,affine_integral f c hr,smul_eq_mul]
  field_simp [hr.ne']

theorem normalizedAffineDatum_square {d:ℕ} {f:Space d→ℝ} (c:Space d) {r:ℝ} (hr:0< r)
    (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    ∫ y,(normalizedAffineDatum f c r y)^2 ∂cubeProb d=(2*r)^d*∫ x,(f x)^2:=by
  rw [cubeProb_integral_eq]
  have H:(∫ y,cubeUniform y*(normalizedAffineDatum f c r y)^2)=
      ∫ x,cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2:=
    ((heatCoord_preserving d).integral_comp (heatCoordEquiv d).measurableEmbedding _).symm
  rw [H]
  have he:∀ x:Space d,cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2=
      (2*r)^d*r^d*(f (c+r • x))^2:=by
    intro x
    have H:=normalizedAffineDatum_input_eq c hr hS x
    change cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x)=_ at H
    rw [pow_two,←mul_assoc,H]
    unfold normalizedAffineDatum
    rw [MeasurableEquiv.symm_apply_apply]
    ring
  simp_rw [he,integral_const_mul,affine_integral (fun x=>(f x)^2) c hr,smul_eq_mul]
  field_simp [hr.ne'] <;> ring

theorem normalizedAffineDatum_integrable {d:ℕ} {f:Space d→ℝ} (hf:Integrable f) (hfm:Measurable f)
    (c:Space d) {r:ℝ} (hr:0< r) (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    Integrable (normalizedAffineDatum f c r) (cubeProb d):=by
  unfold cubeProb
  apply (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  apply ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mp
  apply ((affine_integrable hf c hr).const_mul (r^d)).congr
  exact Eventually.of_forall fun x=>by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul]
    exact (normalizedAffineDatum_input_eq c hr hS x).symm

theorem normalizedAffineDatum_sq_integrable {d:ℕ} {f:Space d→ℝ} (hf:Integrable (fun x=>(f x)^2)) (hfm:Measurable f)
    (c:Space d) {r:ℝ} (hr:0< r) (hS:∀ y,y∉geometricRegion .cube c r→f y=0):
    Integrable (fun y=>(normalizedAffineDatum f c r y)^2) (cubeProb d):=by
  unfold cubeProb
  apply (integrable_withDensity_iff_integrable_smul' ((cubeUniform_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  apply ((heatCoord_preserving d).integrable_comp_emb (heatCoordEquiv d).measurableEmbedding).mp
  apply ((affine_integrable hf c hr).const_mul ((2*r)^d*r^d)).congr
  exact Eventually.of_forall fun x=>by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (cubeUniform_nonneg _),smul_eq_mul]
    have H:=normalizedAffineDatum_input_eq c hr hS x
    change cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x)=_ at H
    change _=cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2
    rw [show cubeUniform (heatCoordEquiv d x)*(normalizedAffineDatum f c r (heatCoordEquiv d x))^2=
      (cubeUniform (heatCoordEquiv d x)*normalizedAffineDatum f c r (heatCoordEquiv d x))*normalizedAffineDatum f c r (heatCoordEquiv d x) by ring,H]
    unfold normalizedAffineDatum
    rw [MeasurableEquiv.symm_apply_apply]
    ring


def affineScaled {d:ℕ} (f:Space d→ℂ) (c:Space d) (r:ℝ) (x:Space d):ℂ:=(r^d:ℝ) • f (c+r • x)

theorem convolution_affine_scaled {d:ℕ} (i:Fin d) (f:Space d→ℂ) (c x:Space d) {r:ℝ} (hr:0< r):
    convolution (classicalKernel i) (affineScaled f c r) x=(r^d:ℝ) • convolution (classicalKernel i) f (c+r • x):=by
  simp_rw [convolution_commute_source]
  have H:∀ y:Space d,classicalKernel i (x-y)*affineScaled f c r y=
      ((r^d)^2:ℝ) • (classicalKernel i ((c+r • x)-(c+r • y))*f (c+r • y)):=by
    intro y
    unfold affineScaled
    rw [show c+r • x-(c+r • y)=r • (x-y) by rw [smul_sub];abel,classicalKernel_smul i hr]
    simp only [Complex.real_smul]
    push_cast
    field_simp [hr.ne'] <;> ring
  simp_rw [H,integral_smul,affine_integral (fun y=>classicalKernel i ((c+r • x)-y)*f y) c hr]
  rw [←mul_smul]
  congr 1
  field_simp [hr.ne'] <;> ring

theorem affine_lintegral {d:ℕ} (f:Space d→ℝ≥0∞) (hf:Measurable f) (c:Space d) {r:ℝ} (hr:0< r):
    ∫⁻ x,f (c+r • x)=ENNReal.ofReal ((r^d)⁻¹)*∫⁻ y,f y:=by
  have hTm:Measurable (fun x:Space d=>r • x):=measurable_id.const_smul r
  have hMap:Measure.map (fun x:Space d=>r • x) volume=ENNReal.ofReal ((r^d)⁻¹) • volume:=by
    rw [Measure.map_addHaar_smul _ hr.ne',finrank_euclideanSpace_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  have hG:Measurable (fun y:Space d=>f (c+y)):=hf.comp (measurable_const.add measurable_id)
  rw [←lintegral_map hG hTm,hMap,lintegral_smul_measure]
  rw [←(measurePreserving_add_left volume c).lintegral_comp (f:=f) hf]
  rfl

theorem affine_exterior_membership {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0< r) (x:Space (n+1)):
    c+r • x∉geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ)))↔x∈physicalCubeExterior (n+1):=by
  unfold geometricRegion physicalCubeExterior cubeExterior
  simp only [Set.mem_preimage,Set.mem_setOf_eq,not_forall,not_le,PiLp.add_apply,PiLp.smul_apply,
    add_sub_cancel_left,smul_eq_mul,abs_mul,abs_of_pos hr,mul_lt_mul_iff_of_pos_left hr]
  rfl

theorem normalized_affine_exterior_lintegral {n:ℕ}
    (f:Fin (n+1)→Space (n+1)→ℂ) (hf:∀ i,Measurable (f i)) (c:Space (n+1)) {r:ℝ} (hr:0< r):
    ∫⁻ x in (geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ))))ᶜ,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (f i) x‖=
      ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (affineScaled (f i) c r) x‖:=by
  let T:=geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ)))
  let H:=fun x:Space (n+1)=>ENNReal.ofReal ‖∑ i:Fin (n+1),convolution (classicalKernel i) (f i) x‖
  have hm:Measurable H:=(Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (hf i))).norm.ennreal_ofReal
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have Hm:Measurable (Tᶜ.indicator H):=hm.indicator hT.compl
  have hAff:=affine_lintegral (Tᶜ.indicator H) Hm c hr
  have hEq:∀ x:Space (n+1),
       (physicalCubeExterior (n+1)).indicator
        (fun y=>ENNReal.ofReal ‖∑ i:Fin (n+1),convolution (classicalKernel i) (affineScaled (f i) c r) y‖) x=
      ENNReal.ofReal (r^(n+1))*((Tᶜ.indicator H) (c+r • x)):=by
    intro x
    have Ht:=affine_exterior_membership c hr x
    by_cases hx:x∈physicalCubeExterior (n+1)
    · have hx':c+r • x∈Tᶜ:=Ht.mpr hx
      simp only [indicator_of_mem hx,indicator_of_mem hx']
      have he:∀ i:Fin (n+1),convolution (classicalKernel i) (affineScaled (f i) c r) x=
          (r^(n+1):ℝ) • convolution (classicalKernel i) (f i) (c+r • x):=fun i=>convolution_affine_scaled i (f i) c x hr
      simp_rw [he,←Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _),ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      rfl
    · have hx':c+r • x∉Tᶜ:=fun h=>hx (Ht.mp h)
      simp [hx,hx']
  rw [←lintegral_indicator hT.compl,←lintegral_indicator (physicalCubeExterior_measurable (n+1))]
  change (∫⁻ x,Tᶜ.indicator H x)=_
  have Hcomp:Measurable (fun x:Space (n+1)=>(Tᶜ.indicator H) (c+r • x)):=Hm.comp ((measurable_id.const_smul r).const_add c)
  simp_rw [hEq]
  rw [lintegral_const_mul _ Hcomp,hAff,←mul_assoc]
  rw [←ENNReal.ofReal_mul (pow_nonneg hr.le _),mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),ENNReal.ofReal_one,one_mul]

end
end R248.Actual

end

/-! ## R248.ActualLowerFallback -/

@[expose] public section

/-! Positive actual scalar lower bound in each fixed dimension. This is
only used on a finite initial segment; no asymptotic estimate is hidden. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem geometricOriginRegion_mono {d:ℕ} (b:GeometricBasis) {s t:ℝ} (h:s≤ t):
    geometricRegion (d:=d) b 0 s⊆geometricRegion b 0 t:=by
  cases b with
  | ball=>exact closedBall_subset_closedBall h
  | cube=>exact fun x hx j=>(hx j).trans h

theorem localScalar_osc_one_zero {d:ℕ} {S:Set (Space d)} (hS:MeasurableSet S)
    (hpos:0< volume S) (hfin:volume S<∞) (g:L2Space d)
    (h:localOscillation .one S (fun _:Fin 1=>g)=0):
    ∀ᵐ x ∂volume.restrict S,g x=localMean S g:=by
  have hv:0< regionVolume S:=regionVolume_pos S hpos hfin
  have H:(fun x=>Real.sqrt (oscillationSq S (fun _:Fin 1=>g) x))=fun x=>‖centeredCoord S g x‖:=by
    funext x
    unfold oscillationSq
    rw [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
  change (regionVolume S)⁻¹ * (∫ x in S,Real.sqrt (oscillationSq S (fun _:Fin 1=>g) x))=0 at h
  rw [H] at h
  have hI:Integrable (fun x=>‖centeredCoord S g x‖) (volume.restrict S):=(centeredCoord_integrable_restrict S hfin g).norm
  have hZ:∫ x in S,‖centeredCoord S g x‖=0:=(mul_eq_zero.mp h).resolve_left (inv_ne_zero hv.ne')
  have hAE:∀ᵐ x∂volume.restrict S,‖centeredCoord S g x‖=0:=(integral_eq_zero_iff_of_nonneg (fun x=>norm_nonneg _) hI).mp hZ
  filter_upwards [hAE] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem global_constant_of_zero_local {d:ℕ} (b:GeometricBasis) (g:L2Space d)
    (h:∀ n:ℕ,localOscillation .one (geometricRegion b 0 ((n:ℝ)+1)) (fun _:Fin 1=>g)=0):
    ∃ z:ℂ,∀ᵐ x ∂volume,g x=z:=by
  let S:=fun n:ℕ=>geometricRegion b (0:Space d) ((n:ℝ)+1)
  have hm:∀ n,MeasurableSet (S n):=fun n=>(geometricRegion_closed b 0 _).measurableSet
  have hp:∀ n,0< volume (S n) ∧ volume (S n)<∞:=fun n=>region_volume_pos_finite b 0 _ (by positivity)
  have hAE:∀ n:ℕ,∀ᵐ x∂volume.restrict (S n),g x=localMean (S n) g:=fun n=>localScalar_osc_one_zero (hm n) (hp n).1 (hp n).2 g (h n)
  have hSame:∀ n,localMean (S n) g=localMean (S 0) g:=by
    intro n
    have hsub:S 0⊆S n:=geometricOriginRegion_mono (d:=d) b (by push_cast;linarith [show (0:ℝ)≤ n from Nat.cast_nonneg n])
    have hmi:((volume:Measure (Space d)).restrict (S 0))≤ volume.restrict (S n):=Measure.restrict_mono hsub le_rfl
    have H:∀ᵐ x∂volume.restrict (S 0),g x=localMean (S n) g:=ae_mono hmi (hAE n)
    have H2:∀ᵐ x∂volume.restrict (S 0),localMean (S n) g=localMean (S 0) g:=
      (H.and (hAE 0)).mono fun _ hx=>hx.1.symm.trans hx.2
    letI:NeZero (volume.restrict (S 0):Measure (Space d)):=⟨by intro hh;have Hh:=congrArg (fun μ:Measure (Space d)=>μ univ) hh;change (volume:Measure (Space d)).restrict (S 0) univ=(0:Measure (Space d)) univ at Hh;rw [Measure.restrict_apply_univ] at Hh;simp only [Pi.zero_apply,Measure.coe_zero] at Hh;exact (hp 0).1.ne' Hh⟩
    exact H2.exists.choose_spec
  refine ⟨localMean (S 0) g,?_⟩
  have H:∀ n:ℕ,∀ᵐ x∂volume,x∈S n→ g x=localMean (S 0) g:=by
    intro n
    rw [←ae_restrict_iff' (hm n)]
    exact (hAE n).mono fun x hx=>hx.trans (hSame n)
  filter_upwards [ae_all_iff.mpr H] with x hx
  obtain ⟨n,hn⟩:=exists_nat_gt ‖x‖
  have hB:x∈ball (0:Space d) ((n:ℝ)+1):=by
    rw [mem_ball,dist_zero_right]
    linarith
  exact hx n (geometricRegion_contains_ball b 0 _ hB)

theorem L2_constant_eq_zero {d:ℕ} (hd:0< d) (g:L2Space d) {z:ℂ} (h:∀ᵐ x∂volume,g x=z):
    g=0:=by
  have hz:z=0:=by
    by_contra hz
    have hz2:0<‖z‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hz)
    obtain ⟨N,hN⟩:=exists_nat_gt (‖g‖^2/‖z‖^2)
    let S:=geometricRegion .cube (0:Space d) ((N:ℝ)+1)
    have hp:=region_volume_pos_finite .cube (0:Space d) ((N:ℝ)+1) (by positivity)
    have hI:∫ x in S,‖g x‖^2≤‖g‖^2:=by
      rw [l2_norm_sq_integral]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x=>sq_nonneg _) (l2_norm_sq_integrable g)
    have hE:∫ x in S,‖g x‖^2=regionVolume S*‖z‖^2:=by
      rw [integral_congr_ae ((ae_restrict_of_ae (s:=S) h).mono (fun x hx=>congrArg (fun z:ℂ=>‖z‖^2) hx)),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      rfl
    rw [hE,cubeRegion_volume_real (0:Space d) (by positivity)] at hI
    have hP:(N:ℝ)≤(2*((N:ℝ)+1))^d:=by
      have H:1≤2*((N:ℝ)+1):=by linarith [show (0:ℝ)≤ N from Nat.cast_nonneg N]
      have H2:=pow_le_pow_right₀ H (Nat.succ_le_of_lt hd)
      simp only [pow_one] at H2
      linarith
    have H:=mul_le_mul_of_nonneg_right hP hz2.le
    have H2:‖g‖^2<(N:ℝ)*‖z‖^2:=(div_lt_iff₀ hz2).mp hN
    linarith
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx h0
  rw [hx,h0,hz]
  rfl

theorem riesz_multiplier_ae_nonzero {d:ℕ} (j:Fin d):∀ᵐ x∂volume,multiplier j x≠0:=by
  let E:=heatCoordEquiv d
  have hNull:volume {x:Space d|x j=0}=0:=by
    have hS:MeasurableSet {y:R245.HeatSpace d|y j=0}:=measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have he:{x:Space d|x j=0}=E⁻¹' {y:R245.HeatSpace d|y j=0}:=rfl
    rw [he,(heatCoord_preserving d).measure_preimage hS.nullMeasurableSet,volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin d=>(volume:Measure ℝ)) j 0
  have hAE:∀ᵐ x:Space d ∂volume,x j≠0:=by
    rw [ae_iff]
    simpa only [not_ne_iff] using hNull
  filter_upwards [hAE] with x hx
  have hX:x≠0:=by intro he;subst x;exact hx (by simp)
  intro h
  have H:=congrArg norm h
  rw [multiplier_norm,norm_zero] at H
  have H2:=div_eq_zero_iff.mp H
  rcases H2 with h1|h2
  · exact hx (norm_eq_zero.mp h1)
  · exact hX (norm_eq_zero.mp h2)

theorem riesz_injective_at_zero {d:ℕ} (j:Fin d) (g:L2Space d) (h:riesz j g=0):g=0:=by
  have H:=riesz_fourier j g
  rw [h,map_zero] at H
  have Hf:frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) (R493.actualFourierL2 d g)=0:=H.symm
  have Hae:=frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) (R493.actualFourierL2 d g)
  rw [Hf] at Hae
  have H0:R493.actualFourierL2 d g=0:=by
    apply Lp.ext
    filter_upwards [Hae,riesz_multiplier_ae_nonzero j,Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx hn hx0
    have H':multiplier j x*(R493.actualFourierL2 d g) x=0:=hx.symm.trans hx0
    rw [hx0]
    exact (mul_eq_zero.mp H').resolve_left hn
  exact (R493.actualFourierL2 d).injective (H0.trans (map_zero _).symm)

theorem fixedDim_full_scalar_pos {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    0< fullRieszNorm hd b p j:=by
  let f:=cutoffL2 (d:=d) 1 (f:=fun _=>1) measurable_const (fun x=>by norm_num)
  have hfb:f∈boundedL2Inputs d:=cutoffL2_bounded 1 measurable_const (fun _=>by norm_num)
  have hfSupp:∀ᵐ x∂volume,1<‖x‖→ f x=0:=by
    filter_upwards [cutoffL2_ae (d:=d) 1 (f:=fun _=>1) measurable_const (fun _=>by norm_num)] with x hx H
    rw [hx]
    unfold cutoff
    exact indicator_of_notMem (show x∉cutoffRegion (d:=d) 1 from not_le_of_gt H) _
  have hf0:f≠0:=by
    intro h
    have H:=cutoffL2_ae (d:=d) 1 (f:=fun _=>1) measurable_const (fun _=>by norm_num)
    change f=ᵐ[volume] cutoff 1 (fun _=>1) at H
    rw [h] at H
    let S:=cutoffRegion (d:=d) 1
    have hpos:0< volume S:=by unfold S;rw [cutoffRegion_eq_ball];exact (measure_ball_pos volume (0:Space d) zero_lt_one).trans_le (measure_mono ball_subset_closedBall)
    letI:NeZero (volume.restrict S:Measure (Space d)):=⟨by intro he;have HH:=congrArg (fun μ:Measure (Space d)=>μ univ) he;change (volume:Measure (Space d)).restrict S univ=(0:Measure (Space d)) univ at HH;rw [Measure.restrict_apply_univ] at HH;simp only [Pi.zero_apply,Measure.coe_zero] at HH;exact hpos.ne' HH⟩
    have Hf:∀ᵐ x∂volume.restrict S,(0:ℂ)=1:=by
      filter_upwards [ae_restrict_of_ae (s:=S) H,ae_restrict_of_ae (s:=S) (Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))),
        ae_restrict_mem (cutoffRegion_measurable (d:=d) 1)] with x hx hz hs
      rw [hz,cutoff,indicator_of_mem hs] at hx
      exact hx
    exact zero_ne_one Hf.exists.choose_spec
  classical
  by_cases hn:0< fullRieszNorm hd b p j
  · exact hn
  exfalso
  have h:fullRieszNorm hd b p j≤0:=le_of_not_gt hn
  have hOsc:∀ n:ℕ,localOscillation .one (geometricRegion b 0 ((n:ℝ)+1)) (fun _:Fin 1=>riesz j f)=0:=by
    intro n
    let r:{r:ℝ // 0< r}:=⟨(n:ℝ)+1,by positivity⟩
    have H:=supported_L2_actual_extension hd b p j 0 r f hfb hfSupp
    have H0:ENNReal.ofReal (localOscillation p (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f))≤0:=H.trans h
    have Hle:=ENNReal.ofReal_eq_zero.mp (le_antisymm H0 bot_le)
    have H1:localOscillation .one (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f)≤
        localOscillation p (geometricRegion b 0 r.val) (fun _:Fin 1=>riesz j f):=by
      cases p
      · exact le_rfl
      · exact finite_local_osc_one_le_two _ (region_volume_pos_finite b 0 _ r.property).1 (region_volume_pos_finite b 0 _ r.property).2 _
    exact le_antisymm (H1.trans Hle) (localOscillation_nonneg .one _ _)
  obtain ⟨z,hz⟩:=global_constant_of_zero_local b (riesz j f) hOsc
  exact hf0 (riesz_injective_at_zero j f (L2_constant_eq_zero hd _ hz))

end
end R248.Actual

end

/-! ## R248.ActualCubeConstants -/

@[expose] public section

/-! Pure explicit uniform constants: the logarithmic square root does not
hide dependence on d. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem intervalHardyConstant_ne_top:intervalHardyConstant≠∞:=by
  unfold intervalHardyConstant
  finiteness

def cubeTimeCoeff:ℝ:=((1/2:ℝ≥0∞)+intervalHardyConstant).toReal

theorem cubeTimeCoeff_nonneg:0≤ cubeTimeCoeff:=ENNReal.toReal_nonneg

theorem cubeTimeCoeff_eq:ENNReal.ofReal cubeTimeCoeff=(1/2:ℝ≥0∞)+intervalHardyConstant:=by
  unfold cubeTimeCoeff
  rw [ENNReal.ofReal_toReal]
  exact ENNReal.add_ne_top.mpr ⟨by norm_num,intervalHardyConstant_ne_top⟩

def cubeExteriorUniversal:ℝ:=
    (Real.sqrt Real.pi)⁻¹*((4*48^3+4)/Real.sqrt (Real.log 3)+Real.sqrt 3*Real.sqrt cubeTimeCoeff)

theorem cubeExteriorUniversal_nonneg:0≤ cubeExteriorUniversal:=by
  unfold cubeExteriorUniversal
  positivity

theorem cubeExteriorUniversal_bound {d:ℕ} (hd:0< d):
    ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d≤
       ENNReal.ofReal (cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hD:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
  have hL:0≤ Real.log ((d:ℝ)^3):=Real.log_nonneg (one_le_pow₀ hD)
  have hLog:Real.log ((d:ℝ)^3)≤3*Real.log ((d:ℝ)+2):=by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hD) (by linarith)) (by norm_num)
  have hS:Real.sqrt (Real.log ((d:ℝ)^3))≤ Real.sqrt 3*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    exact Real.sqrt_le_sqrt hLog
  have h3:0< Real.log 3:=Real.log_pos (by norm_num)
  have hB:Real.sqrt (Real.log 3)≤ Real.sqrt (Real.log ((d:ℝ)+2)):=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have hK:0≤(4*48^3+4:ℝ)/Real.sqrt (Real.log 3):=by positivity
  have hC:(4*48^3+4:ℝ)≤((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    calc
      _=((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log 3):=by field_simp [(Real.sqrt_pos.2 h3).ne']
      _≤_:=mul_le_mul_of_nonneg_left hB hK
  have hF:∀ u:ℝ,0≤ u→(ENNReal.ofReal u)^((1:ℝ)/2)=ENNReal.ofReal (Real.sqrt u):=by
    intro u hu
    rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hu (by norm_num)]
  unfold cubeWholeTimeBound cubeExteriorUniversal
  rw [←cubeTimeCoeff_eq,hF _ hL,hF _ cubeTimeCoeff_nonneg,
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_add (by norm_num) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _=(4*48^3+4)+Real.sqrt (Real.log ((d:ℝ)^3))*Real.sqrt cubeTimeCoeff:=by ring
    _≤((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log ((d:ℝ)+2))+
         (Real.sqrt 3*Real.sqrt (Real.log ((d:ℝ)+2)))*Real.sqrt cubeTimeCoeff:=
      add_le_add hC (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _))
    _=_:=by ring

theorem cube_near_ratio_bound {d:ℕ} (hd:0< d):
    (1+1/(d:ℝ))^d≤ Real.exp 1:=by
  have hD:0<(d:ℝ):=Nat.cast_pos.2 hd
  calc
    _≤(Real.exp (1/(d:ℝ)))^d:=pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) d
    _=Real.exp 1:=by
      rw [←Real.exp_nat_mul]
      congr 1
      field_simp [hD.ne']

def cubeUpperUniversal:ℝ:=Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)+2*cubeExteriorUniversal

theorem cube_near_plus_exterior_bound {d:ℕ} (hd:0< d):
    Real.sqrt (Real.exp 1)+2*cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))≤
       cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2)):=by
  have hD:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
  have h3:0< Real.log 3:=Real.log_pos (by norm_num)
  have hS:Real.sqrt (Real.log 3)≤ Real.sqrt (Real.log ((d:ℝ)+2)):=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have H:Real.sqrt (Real.exp 1)≤ Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    calc
      _=Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)*Real.sqrt (Real.log 3):=by field_simp [(Real.sqrt_pos.2 h3).ne']
      _≤_:=mul_le_mul_of_nonneg_left hS (by positivity)
  unfold cubeUpperUniversal
  linarith

end
end R248.Actual

end

/-! ## R248.ActualCubeEndpoint -/

@[expose] public section

/-! Actual full cube atom endpoint and sharp-order upper bound on the
genuine bounded L² truncation class. The arbitrary bounded-data local
extension is handled separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

def normalizedAtomComponent {d:ℕ} (S:Set (Space d)) (A:Fin d→L2Space d) (c:Space d) (r:ℝ)
    (L:ℂ→L[ℝ]ℝ) (i:Fin d):R245.HeatSpace d→ℝ:=
    normalizedAffineDatum (fun x=>L (atomRep S (A i) x)) c r

theorem normalizedAtomComponent_actual {d:ℕ} (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .cube c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z|≤‖z‖):
    (∀ i,Measurable (normalizedAtomComponent (geometricRegion .cube c r) A c r L i)) ∧
    (∀ i,Integrable (normalizedAtomComponent (geometricRegion .cube c r) A c r L i) (cubeProb d)) ∧
    (∀ i,Integrable (fun y=>(normalizedAtomComponent (geometricRegion .cube c r) A c r L i y)^2) (cubeProb d)) ∧
    (∀ i,∫ y,normalizedAtomComponent (geometricRegion .cube c r) A c r L i y ∂cubeProb d=0) ∧
    (∑ i:Fin d,∫ y,(normalizedAtomComponent (geometricRegion .cube c r) A c r L i y)^2 ∂cubeProb d)≤1:=by
  let S:=geometricRegion .cube c r
  let f:=fun i:Fin d=>fun x=>L (atomRep S (A i) x)
  let q:=normalizedAtomComponent S A c r L
  have hS:MeasurableSet S:=(geometricRegion_closed .cube c r).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have hf:∀ i:Fin d,Measurable (f i):=fun i=>L.continuous.measurable.comp (atomRep_measurable hS (A i))
  have hI (i:Fin d):Integrable (f i):=
    L.integrable_comp (atomRep_integrable hS hp.2 hA i)
  have hA2 (i:Fin d):Integrable (fun x=>‖atomRep S (A i) x‖^2):=
    (l2_norm_sq_integrable (A i)).congr ((atomRep_ae hA i).symm.mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
  have hf2 (i:Fin d):Integrable (fun x=>(f i x)^2):=by
    apply (hA2 i).mono' ((hf i).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (f i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
  have hs:∀ i:Fin d,∀ y,y∉S→f i y=0:=by
    intro i y hy
    unfold f atomRep
    rw [indicator_of_notMem hy,map_zero]
  have hZ:∀ i:Fin d,∫ x,f i x=0:=by
    intro i
    unfold f
    rw [L.integral_comp_comm (atomRep_integrable hS hp.2 hA i),atomRep_integral_zero hS hA i,map_zero]
  refine ⟨(fun i=>normalizedAffineDatum_measurable (hf i) c r),
    (fun i=>normalizedAffineDatum_integrable (hI i) (hf i) c hr (hs i)),
    (fun i=>normalizedAffineDatum_sq_integrable (hf2 i) (hf i) c hr (hs i)),?_,?_⟩
  · intro i
    exact (normalizedAffineDatum_mean c hr (hs i)).trans (hZ i)
  · have H:∀ i:Fin d,(∫ y,(q i y)^2 ∂cubeProb d)=(2*r)^d*∫ x,(f i x)^2:=fun i=>normalizedAffineDatum_square c hr (hs i)
    have hEn:∀ i:Fin d,(∫ x,(f i x)^2)≤‖A i‖^2:=by
      intro i
      rw [l2_norm_sq_integral]
      calc
        _≤∫ x,‖atomRep S (A i) x‖^2:=integral_mono (hf2 i) (hA2 i)
          (fun x=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL (atomRep S (A i) x)) 2)
        _=_:=integral_congr_ae ((atomRep_ae hA i).mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
    change (∑ i,∫ y,(q i y)^2 ∂cubeProb d)≤_
    simp_rw [H,←Finset.mul_sum]
    have hVol:0<(2*r)^d:=by positivity
    have hSum:=hA.2.2
    rw [cubeRegion_volume_real c hr] at hSum
    calc
      _≤(2*r)^d*∑ i,‖A i‖^2:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hEn i) hVol.le
      _≤(2*r)^d*((2*r)^d)⁻¹:=mul_le_mul_of_nonneg_left hSum hVol.le
      _=_:=mul_inv_cancel₀ hVol.ne'

theorem classical_convolution_integrand {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hfm:Measurable f)
    (i:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (hsep:∀ y,f y≠0→δ≤‖x-y‖):
    Integrable (fun y=>classicalKernel i (x-y)*f y):=by
  apply (hf.norm.const_mul (rieszConstant d/δ^d)).mono' ((classicalKernel_measurable i).comp (measurable_const.sub measurable_id) |>.mul hfm).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    change ‖classicalKernel i (x-y)*f y‖≤_
    by_cases hy:f y=0
    · simp [hy]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (classicalKernel_far_norm i _ hδ (hsep y hy)) (norm_nonneg _)

theorem complex_normalized_atom_exterior {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0< r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    ∫⁻ x in physicalCubeExterior (n+1),ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .cube c r) (A i)) c r) x‖≤
      2*(ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound (n+1)):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let Qr:=normalizedAtomComponent S A c r Complex.reCLM
  let Qi:=normalizedAtomComponent S A c r Complex.imCLM
  obtain ⟨hrm,hri,hri2,hrz,hrE⟩:=normalizedAtomComponent_actual c hr hA Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him,hii,hii2,hiz,hiE⟩:=normalizedAtomComponent_actual c hr hA Complex.imCLM Complex.abs_im_le_norm
  have Hr:=normalized_cube_unbounded_classical_exterior Qr hrm hri hri2 hrz hrE
  have Hi:=normalized_cube_unbounded_classical_exterior Qi him hii hii2 hiz hiE
  have hS:∀ i:Fin d,∀ y,y∉S→atomRep S (A i) y=0:=fun i y hy=>indicator_of_notMem hy _
  have he:∀ i:Fin d,∀ x:Space d,affineScaled (atomRep S (A i)) c r x=
      euclideanCubeInput (Qr i) x+Complex.I*euclideanCubeInput (Qi i) x:=by
    intro i x
    have hR:=normalizedAffineDatum_input_eq (f:=fun z=>(atomRep S (A i) z).re) c hr (fun y hy=>by rw [hS i y hy];rfl) x
    have hI:=normalizedAffineDatum_input_eq (f:=fun z=>(atomRep S (A i) z).im) c hr (fun y hy=>by rw [hS i y hy];rfl) x
    unfold affineScaled euclideanCubeInput Qr Qi normalizedAtomComponent
    change (r^d:ℝ) • atomRep S (A i) (c+r • x)=
      (↑(cubeInput (normalizedAffineDatum (fun y=>(atomRep S (A i) y).re) c r) (heatCoordEquiv d x)):ℂ)+
        Complex.I*(↑(cubeInput (normalizedAffineDatum (fun y=>(atomRep S (A i) y).im) c r) (heatCoordEquiv d x)):ℂ)
    rw [hR,hI]
    apply Complex.ext <;> simp [d,Complex.mul_re,Complex.mul_im,Complex.real_smul] <;> ring
  have hPair:∀ x∈physicalCubeExterior d,
      ‖∑ i:Fin d,convolution (classicalKernel i) (affineScaled (atomRep S (A i)) c r) x‖≤
        ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖+
        ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖:=by
    intro x hx
    have hEq:∀ i:Fin d,convolution (classicalKernel i) (affineScaled (atomRep S (A i)) c r) x=
        convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x+
        Complex.I*convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x:=by
      intro i
      simp_rw [convolution_commute_source,he,mul_add,show ∀ y:Space d,
        classicalKernel i (x-y)*(Complex.I*euclideanCubeInput (Qi i) y)=
        Complex.I*(classicalKernel i (x-y)*euclideanCubeInput (Qi i) y) from fun y=>by ring]
      have hIR:=classical_convolution_integrand (euclideanCubeInput_integrable_of_prob (hrm i) (hri i))
        (euclideanCubeInput_measurable (hrm i)) i x (by positivity : 0<1/(d:ℝ)) (euclideanCubeInput_separated (Qr i) hx)
      have hII:=classical_convolution_integrand (euclideanCubeInput_integrable_of_prob (him i) (hii i))
        (euclideanCubeInput_measurable (him i)) i x (by positivity : 0<1/(d:ℝ)) (euclideanCubeInput_separated (Qi i) hx)
      rw [integral_add hIR (hII.const_mul _),integral_const_mul]
    simp_rw [hEq,Finset.sum_add_distrib,←Finset.mul_sum]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul])
  have hMR:Measurable (fun x=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖):=
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (hrm i)))).norm.ennreal_ofReal
  have hMI:Measurable (fun x=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖):=
    (Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (euclideanCubeInput_measurable (him i)))).norm.ennreal_ofReal
  calc
    _≤∫⁻ x in physicalCubeExterior d,ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qr i)) x‖+
      ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (euclideanCubeInput (Qi i)) x‖:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (physicalCubeExterior_measurable d)] with x hx
      exact (ENNReal.ofReal_le_ofReal (hPair x hx)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
    _≤_:=by
      rw [lintegral_add_right _ hMI,two_mul]
      exact add_le_add Hr Hi

theorem cubeAtom_actual_exterior {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0< r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    ∫⁻ x in (geometricRegion .cube c (r*(1+1/((n+1:ℕ):ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤
      ENNReal.ofReal (2*cubeExteriorUniversal*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2))):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let T:=geometricRegion .cube c (r*(1+1/(d:ℝ)))
  let f:=fun i:Fin d=>atomRep S (A i)
  have hS:MeasurableSet S:=(geometricRegion_closed .cube c r).measurableSet
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have hsep:∀ x∈Tᶜ,∀ i:Fin d,∀ y,f i y≠0 → r/(d:ℝ) ≤ ‖x-y‖:=by
    intro x hx i y hy
    have hyS:y∈S:=Classical.byContradiction (fun h=>hy (indicator_of_notMem h _))
    change ¬ (∀ j:Fin d,|x j-c j|≤ r*(1+1/(d:ℝ))) at hx
    push_neg at hx
    obtain ⟨j,hj⟩:=hx
    have hY:|y j-c j|≤ r:=hyS j
    have H:=abs_sub_abs_le_abs_sub (x j-c j) (y j-c j)
    rw [show x j-c j-(y j-c j)=x j-y j by ring] at H
    have hD:|x j-y j|≤‖x-y‖:=by simpa [Real.norm_eq_abs,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) j
    have hj' : r+r/(d:ℝ) < |x j-c j| := by
      rw [show r+r/(d:ℝ)=r*(1+1/(d:ℝ)) by ring]
      exact hj
    linarith
  have hEq (i:Fin d):∀ᵐ x ∂volume.restrict Tᶜ,riesz i (A i) x=convolution (classicalKernel i) (f i) x:=by
    have H:=riesz_ae_classical_off_support i (atomRep_integrable hS hp.2 hA i)
        (atomRep_measurable hS (A i)) (atomRep_memLp hA i)
    rw [atomRep_toLp hA i] at H
    filter_upwards [ae_restrict_of_ae (s:=Tᶜ) H,ae_restrict_mem hT.compl] with x hx hxt
    exact hx ⟨r/(d:ℝ),by positivity,hsep x hxt i⟩
  have hAll:=ae_all_iff.mpr hEq
  have hsum:=ae_restrict_of_ae (s:=Tᶜ) (finite_lp_sum_ae Finset.univ (fun i:Fin d=>riesz i (A i)))
  have hAE:∀ᵐ x ∂volume.restrict Tᶜ,ENNReal.ofReal ‖rieszDivergence A x‖=
    ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖:=by
    filter_upwards [hAll,hsum] with x he hs
    unfold rieszDivergence
    rw [hs]
    congr 2
    exact Finset.sum_congr rfl fun i _=>he i
  rw [lintegral_congr_ae hAE,normalized_affine_exterior_lintegral f (fun i=>atomRep_measurable hS (A i)) c hr]
  have H:=complex_normalized_atom_exterior c hr hA
  refine H.trans ?_
  have hc:=cubeExteriorUniversal_bound (d:=d) (by omega)
  calc
    _≤2*ENNReal.ofReal (cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=mul_le_mul_right hc _
    _=_:=by rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];congr 1;ring

theorem cubeAtom_actual_L1 {n:ℕ} (c:Space (n+1)) {r:ℝ} (hr:0< r)
    {A:Fin (n+1)→L2Space (n+1)} (hA:IsBMOAtom (geometricRegion .cube c r) A):
    Integrable (rieszDivergence A:Space (n+1)→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤ cubeUpperUniversal*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2)):=by
  let d:=n+1
  let S:=geometricRegion .cube c r
  let T:=geometricRegion .cube c (r*(1+1/(d:ℝ)))
  let v:=rieszDivergence A
  have hR:0< r*(1+1/(d:ℝ)):=by positivity
  have hT:MeasurableSet T:=(geometricRegion_closed .cube c _).measurableSet
  have hp:=region_volume_pos_finite .cube c r hr
  have htp:=region_volume_pos_finite .cube c _ hR
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact htp.2⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hExt:=cubeAtom_actual_exterior c hr hA
  let B:=2*cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))
  have hB:0≤ B:=by unfold B;have:=cubeExteriorUniversal_nonneg;positivity
  change (∫⁻ x in Tᶜ,ENNReal.ofReal ‖v x‖)≤ ENNReal.ofReal B at hExt
  have hFar:IntegrableOn (v:Space d→ℂ) Tᶜ:=by
    constructor
    · exact (Lp.aestronglyMeasurable v).restrict
    · unfold HasFiniteIntegral
      simp_rw [←ofReal_norm]
      exact hExt.trans_lt ENNReal.ofReal_lt_top
  have hI:Integrable (v:Space d→ℂ):=by
    simpa [IntegrableOn,Measure.restrict_univ] using hNear.union hFar
  have hFarB:∫ x in Tᶜ,‖v x‖≤ B:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hFar.norm (Eventually.of_forall fun _=>norm_nonneg _)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hExt
  have hRatio:regionVolume T/regionVolume S=(1+1/(d:ℝ))^d:=by
    unfold T S
    rw [cubeRegion_volume_real c hR,cubeRegion_volume_real c hr]
    rw [show 2*(r*(1+1/(d:ℝ)))=(2*r)*(1+1/(d:ℝ)) by ring,mul_pow]
    change ((2*r)^d*(1+1/(d:ℝ))^d)/(2*r)^d=(1+1/(d:ℝ))^d
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by positivity : (2*r:ℝ)≠0))
  have hNearB:∫ x in T,‖v x‖≤ Real.sqrt (Real.exp 1):=by
    have H:=atom_near_receiver hp.1 hp.2 htp.1 htp.2 hA
    exact H.trans (Real.sqrt_le_sqrt (hRatio.trans_le (cube_near_ratio_bound (d:=d) (by omega))))
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  exact (add_le_add hNearB hFarB).trans (cube_near_plus_exterior_bound (d:=d) (by omega))

theorem cube_truncated_vector_sharp_upper {d:ℕ} (hd:0< d) (p:OscExponent):
    truncatedRieszVectorNorm d .cube p≤ ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  cases d with
  | zero=>omega
  | succ n=>
    apply truncated_vector_of_actual_atoms .cube p
    intro c r hr A hA
    exact cubeAtom_actual_L1 c hr hA

end
end R248.Actual

end

/-! ## R248.ActualCubeFull -/

@[expose] public section

namespace R248.Actual
open MeasureTheory Real
open scoped ENNReal
noncomputable section

theorem cube_full_vector_sharp_upper {d:ℕ} (hd:0< d) (p:OscExponent):
    fullRieszVectorNorm hd .cube p≤ ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hc:0≤ cubeUpperUniversal:=by
    unfold cubeUpperUniversal
    have H:=cubeExteriorUniversal_nonneg
    positivity
  exact full_vector_of_truncated_two_bound hd .cube p (mul_nonneg hc (Real.sqrt_nonneg _))
    (cube_truncated_vector_sharp_upper hd .two)

theorem cube_full_scalar_sharp_upper {d:ℕ} (hd:0< d) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd .cube p j≤ ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=
  (full_scalar_le_vector hd .cube p j).trans (cube_full_vector_sharp_upper hd p)

end
end R248.Actual

end

/-! ## R248.ActualShellInput -/

@[expose] public section

/-! The actual compact bounded scalar exterior-shell test of §5. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def shellFrequency (b:GeometricBasis) (k:ℕ):ℝ:=
  (match b with | .ball=>1 | .cube=>Real.pi)*(8:ℝ)^(k+1)

def shellInterval (wfreq:ℝ):Set ℝ:=Icc (1+ (1/1000:ℝ)/wfreq^2) (1+(2/1000:ℝ)/wfreq^2)

def shellTest {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):ℂ:=
  ∑ k∈range K, (shellInterval (shellFrequency b k)).indicator
    (fun _=> (Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)) (‖x‖/r₀)

theorem shellFrequency_pos (b:GeometricBasis) (k:ℕ):0< shellFrequency b k:=by
  unfold shellFrequency
  cases b <;> positivity

theorem shellFrequency_ge_one (b:GeometricBasis) (k:ℕ):1≤ shellFrequency b k:=by
  unfold shellFrequency
  have H:1≤(8:ℝ)^(k+1):=one_le_pow₀ (by norm_num)
  cases b
  · simpa using H
  · exact (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) H)

theorem shellIntervals_disjoint (b:GeometricBasis) {k j:ℕ} (hkj:k< j):
    Disjoint (shellInterval (shellFrequency b k)) (shellInterval (shellFrequency b j)):=by
  have hF:8*shellFrequency b k≤ shellFrequency b j:=by
    unfold shellFrequency
    let c:ℝ:=match b with | .ball=>1 | .cube=>Real.pi
    have hc:0≤ c:=by cases b <;> positivity
    calc
      8*(c*8^(k+1))=c*8^(k+2):=by rw [show k+2=k+1+1 by omega,pow_succ];ring
      _≤ c*8^(j+1):=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc
  have hK:=shellFrequency_pos b k
  have hJ:=shellFrequency_pos b j
  have H: (2/1000:ℝ)/(shellFrequency b j)^2 < (1/1000:ℝ)/(shellFrequency b k)^2:=by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hSq:=pow_le_pow_left₀ (by positivity : 0≤8*shellFrequency b k) hF 2
    nlinarith
  apply Set.disjoint_left.mpr
  intro t ht hs
  exact (not_lt_of_ge (ht.1.trans hs.2)) (by linarith)

theorem shellTest_measurable {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ):
    Measurable (shellTest (n:=n) b r₀ K):=by
  unfold shellTest
  apply Finset.measurable_sum
  intro k hk
  let P:Space (n+1)→ℂ:=fun x=>(Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)
  have hP:Measurable P:=Complex.continuous_ofReal.measurable.comp
    (Real.continuous_cos.measurable.comp ((measurable_const.mul (EuclideanSpace.proj (0:Fin (n+1))).continuous.measurable).div continuous_norm.measurable))
  have hR:Measurable (fun x:Space (n+1)=>‖x‖/r₀):=continuous_norm.measurable.div_const _
  have hS:MeasurableSet ((fun x:Space (n+1)=>‖x‖/r₀)⁻¹' shellInterval (shellFrequency b k)):=hR (show MeasurableSet (shellInterval _) from measurableSet_Icc)
  exact hP.indicator hS

theorem shellTest_bounded {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    ‖shellTest b r₀ K x‖≤1:=by
  classical
  let H:=‖x‖/r₀
  by_cases h:∃ k∈Finset.range K,H∈shellInterval (shellFrequency b k)
  · obtain ⟨k,hk,hI⟩:=h
    unfold shellTest
    rw [Finset.sum_eq_single k]
    · rw [indicator_of_mem hI,Complex.norm_real,Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · intro j hj hjk
      apply indicator_of_notMem
      intro hJ
      rcases lt_or_gt_of_ne hjk with hlt|hgt
      · exact Set.disjoint_left.mp (shellIntervals_disjoint b hlt) hJ hI
      · exact Set.disjoint_left.mp (shellIntervals_disjoint b hgt) hI hJ
    · exact fun h=>False.elim (h hk)
  · unfold shellTest
    have he:∀ k∈range K,(shellInterval (shellFrequency b k)).indicator
        (fun _=>(Real.cos (shellFrequency b k*Real.sqrt (n+1:ℕ)*x 0/‖x‖):ℂ)) H=0:=by
      intro k hk
      exact indicator_of_notMem (fun ht=>h ⟨k,hk,ht⟩) _
    rw [Finset.sum_eq_zero he,norm_zero]
    norm_num

theorem shellTest_even {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    shellTest b r₀ K (-x)=shellTest b r₀ K x:=by
  unfold shellTest
  simp only [norm_neg,PiLp.neg_apply,mul_neg,neg_div,Real.cos_neg]

theorem shellTest_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀)
    (x:Space (n+1)) (hx:2*r₀<‖x‖):
    shellTest b r₀ K x=0:=by
  unfold shellTest
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  intro h
  have hK:=shellFrequency_ge_one b k
  have hSq:1≤(shellFrequency b k)^2:=one_le_pow₀ hK
  have hU: (2/1000:ℝ)/(shellFrequency b k)^2 ≤ 2/1000:=
    div_le_self (by norm_num) hSq
  have hR:2<‖x‖/r₀:=(lt_div_iff₀ hr).mpr hx
  linarith [h.2]

theorem shellTest_lower_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀)
    {L:ℝ} (hL:0< L) (hfreq:∀ k∈range K,shellFrequency b k≤ L)
    (x:Space (n+1)) (hx:‖x‖< r₀*(1+(1/1000:ℝ)/L^2)):
    shellTest b r₀ K x=0:=by
  unfold shellTest
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  intro h
  have hf:=shellFrequency_pos b k
  have hD: (1/1000:ℝ)/L^2≤(1/1000:ℝ)/(shellFrequency b k)^2:=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hf.le (hfreq k hk) 2)
  have hR:‖x‖/r₀<1+(1/1000:ℝ)/L^2:=(div_lt_iff₀ hr).2 (by nlinarith)
  linarith [h.1]

theorem shellTest_memLp {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀):
    MemLp (shellTest (n:=n) b r₀ K) 2 volume:=by
  have hf:=shellTest_measurable (n:=n) b r₀ K
  have hB:=shellTest_bounded (n:=n) b r₀ K
  have H:=cutoff_memLp (2*r₀) hf hB 2
  apply (memLp_congr_ae ?_).mp H
  exact Eventually.of_forall fun x=>by
    unfold cutoff
    by_cases hx:‖x‖≤2*r₀
    · exact indicator_of_mem (show x∈cutoffRegion (2*r₀) from hx) _
    · rw [indicator_of_notMem (show x∉cutoffRegion (2*r₀) from hx),shellTest_support b K hr x (lt_of_not_ge hx)]

def shellInput {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀):L2Space (n+1):=
  (shellTest_memLp (n:=n) b K hr).toLp _

theorem shellInput_bounded {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀):
    shellInput (n:=n) b K hr∈boundedL2Inputs (n+1):=by
  filter_upwards [(shellTest_memLp (n:=n) b K hr).coeFn_toLp] with x hx
  unfold shellInput
  rw [hx]
  exact shellTest_bounded b r₀ K x

theorem shellInput_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀):
    ∀ᵐ x ∂volume,2*r₀<‖x‖→shellInput (n:=n) b K hr x=0:=by
  filter_upwards [(shellTest_memLp (n:=n) b K hr).coeFn_toLp] with x hx h
  unfold shellInput
  rw [hx]
  exact shellTest_support b K hr x h

theorem shellTest_integrable {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀):
    Integrable (shellTest (n:=n) b r₀ K):=by
  have H:=cutoff_memLp (2*r₀) (shellTest_measurable (n:=n) b r₀ K) (shellTest_bounded b r₀ K) 1
  apply (memLp_one_iff_integrable.mp H).congr
  exact Eventually.of_forall fun x=>by
    unfold cutoff
    by_cases hx:‖x‖≤2*r₀
    · exact indicator_of_mem (show x∈cutoffRegion (2*r₀) from hx) _
    · rw [indicator_of_notMem (show x∉cutoffRegion (2*r₀) from hx),shellTest_support b K hr x (lt_of_not_ge hx)]

theorem shellInput_off_support {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀:ℝ} (hr:0< r₀)
    {L:ℝ} (hL:0< L) (hfreq:∀ k∈range K,shellFrequency b k≤ L) {S:ℝ}
    (hsep:S<1+(1/1000:ℝ)/L^2):
    ∀ᵐ x∂volume,‖x‖/r₀≤ S → riesz (0:Fin (n+1)) (shellInput b K hr) x=
      convolution (classicalKernel (0:Fin (n+1))) (shellTest b r₀ K) x:=by
  have H:=riesz_ae_classical_off_support (0:Fin (n+1)) (shellTest_integrable (n:=n) b K hr)
    (shellTest_measurable b r₀ K) (shellTest_memLp b K hr)
  let δ:=r₀*(1+(1/1000:ℝ)/L^2-S)
  have hδ:0<δ:=mul_pos hr (sub_pos.mpr hsep)
  filter_upwards [H] with x hx hS
  apply hx
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hY:r₀*(1+(1/1000:ℝ)/L^2)≤‖y‖:=le_of_not_gt fun h=>hy (shellTest_lower_support b K hr hL hfreq y h)
  have hX:‖x‖≤ r₀*S:=(div_le_iff₀ hr).mp hS |>.trans_eq (mul_comm _ _)
  have H:=norm_sub_norm_le y x
  rw [norm_sub_rev] at H
  unfold δ
  nlinarith

end
end R248.Actual

end
