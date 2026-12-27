module

public import R248.ActualCubeFiber

/-! ## R248.ActualCubeCurvature -/

@[expose] public section

/-! True product-measure conditional Jensen receiver for the cube
posterior. It integrates away the transverse receiver using the actual
Gaussian mass, then applies the established one-dimensional curvature
budget to each actual source fiber. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem transverse_heat_mass {d:ℕ} {t:ℝ} (ht:0< t) (y:R245.HeatSpace d):
    ∫⁻ x:R245.HeatSpace d,ENNReal.ofReal (R245.heatKernel d t x y)=1:=by
  calc
    _=∫⁻ x:R245.HeatSpace d,ENNReal.ofReal (R245.heatKernel d t y x):=lintegral_congr (fun x=>congrArg ENNReal.ofReal (R245.heatKernel_symm t x y))
    _=1:=by rw [←ofReal_integral_eq_lintegral_ofReal (R245.heatKernel_integrable t y ht)
    (Eventually.of_forall fun x=>R245.heatKernel_nonneg t y x),R245.heatKernel_mass t y ht,ENNReal.ofReal_one]

theorem cubeDensity_mul_law {d:ℕ} {t:ℝ} (ht:0< t) (x y:R245.HeatSpace d):
    cubeDensity t x*cubeLaw t x y=R245.heatKernel d t x y*cubeUniform y:=by
  unfold cubeLaw
  field_simp [(cubeDensity_pos ht x).ne']

theorem cubeFiber_Jensen_integral {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    ∫⁻ x:R245.HeatSpace n,ENNReal.ofReal (cubeDensity t x*(cubePosterior t q ((splitCoord i).symm (s,x)))^2)≤
      ∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v*(fiberMean i t s q v)^2):=by
  let m:=fiberMean i t s q
  let G:R245.HeatSpace n→R245.HeatSpace n→ℝ≥0∞:=fun x v=>
    ENNReal.ofReal (R245.heatKernel n t x v)*(ENNReal.ofReal (cubeUniform v)*ENNReal.ofReal (m v^2))
  have hm:=fiberMean_measurable i ht s hq
  have hmb:=fiberMean_abs_le i ht s hq hM hb
  have hG:Measurable (Function.uncurry G):=by
    unfold G Function.uncurry
    apply Measurable.fun_mul
    · exact ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
    · exact (((cubeUniform_measurable n).comp measurable_snd).ennreal_ofReal).fun_mul
        (((hm.comp measurable_snd).pow_const (2:ℕ)).ennreal_ofReal)
  calc
    _≤∫⁻ x:R245.HeatSpace n,∫⁻ v:R245.HeatSpace n,G x v:=by
      apply lintegral_mono
      intro x
      have H:=cubePosterior_fiber_Jensen i ht s x hq hM hb
      apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (cubeDensity_pos ht x).le)).trans
      have hI:Integrable (fun v=>cubeLaw t x v*m v^2):=
        cubePosterior_integrable_source ht x (hm.pow_const (2:ℕ)) (sq_nonneg M) (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hmb v) 2)
      have hF:Integrable (fun v=>R245.heatKernel n t x v*cubeUniform v*m v^2):=by
        apply (hI.const_mul (cubeDensity t x)).congr
        exact Eventually.of_forall fun v=>by dsimp only;rw [←cubeDensity_mul_law ht x v];ring
      have he:cubeDensity t x*(∫ v,cubeLaw t x v*m v^2)=∫ v,R245.heatKernel n t x v*cubeUniform v*m v^2:=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun v=>by dsimp only;rw [←cubeDensity_mul_law ht x v];ring
      change ENNReal.ofReal (cubeDensity t x*(∫ v,cubeLaw t x v*m v^2))≤_
      rw [he,ofReal_integral_eq_lintegral_ofReal hF
        (Eventually.of_forall fun v=>mul_nonneg (mul_nonneg (R245.heatKernel_nonneg t x v) (cubeUniform_nonneg _)) (sq_nonneg _))]
      apply le_of_eq
      apply lintegral_congr
      intro v
      unfold G
      rw [ENNReal.ofReal_mul (mul_nonneg (R245.heatKernel_nonneg t x v) (cubeUniform_nonneg _)),
        ENNReal.ofReal_mul (R245.heatKernel_nonneg t x v),mul_assoc]
    _=∫⁻ v:R245.HeatSpace n,∫⁻ x:R245.HeatSpace n,G x v:=lintegral_lintegral_swap hG.aemeasurable
    _=_:=by
      apply lintegral_congr
      intro v
      unfold G
      let E:R245.HeatSpace n→ℝ×(R245.HeatSpace n×R245.HeatSpace n):=fun x=>(t,(x,v))
      have hE:Measurable E:=measurable_const.prodMk (measurable_id.prodMk measurable_const)
      have hK:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (R245.heatKernel n t x v)):=by
        simpa only [E,Function.comp_def] using (R245.heatKernel_measurable.comp hE).ennreal_ofReal
      rw [lintegral_mul_const _ hK,
        transverse_heat_mass ht,one_mul,←ENNReal.ofReal_mul (cubeUniform_nonneg _)]

def cubeCurvatureDensity {d:ℕ} (t:ℝ) (i:Fin d) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ≥0∞:=
  ENNReal.ofReal (cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t q x)^2)

theorem cubeCurvature_factor {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ) (x:R245.HeatSpace n) (q:R245.HeatSpace (n+1)→ℝ):
    cubeCurvatureDensity t i q ((splitCoord i).symm (s,x))=
      ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s)*
      ENNReal.ofReal (cubeDensity t x*(cubePosterior t q ((splitCoord i).symm (s,x)))^2):=by
  unfold cubeCurvatureDensity
  rw [cubeDensity_split,splitCoord_symm_same,←ENNReal.ofReal_mul
    (mul_nonneg (intervalDensity_pos ht s).le (posteriorCurvature_nonneg ht s))]
  congr 1;ring

theorem intervalCurvature_positive_time_measurable:
    Measurable (fun p:ℝ×ℝ=>if 0< p.1 then posteriorCurvature p.1 p.2 else 0):=by
  have hM (k:ℕ):Measurable (fun p:ℝ×ℝ=>postMoment p.1 k p.2):=by
    have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>z.2^k*rawGaussian z.1.1 z.1.2 z.2):=by
      unfold rawGaussian;fun_prop
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
  unfold posteriorCurvature postVariance postMean
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · have h1:Measurable (fun p:ℝ×ℝ=>1/(2*p.1)):=by fun_prop
    have h2:Measurable (fun p:ℝ×ℝ=>4*p.1^2):=by fun_prop
    exact h1.sub ((((hM 2).div (hM 0)).sub (((hM 1).div (hM 0)).pow_const (2:ℕ))).div h2)
  · exact measurable_const

theorem normalizedCurvatureDensity_measurable {n:ℕ} (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ×R245.HeatSpace n=>
      if 0< p.1 then ENNReal.ofReal (intervalDensity p.1 p.2.1*posteriorCurvature p.1 p.2.1*(fiberMean i p.1 p.2.1 q p.2.2)^2) else 0):=by
  let E:ℝ×ℝ×R245.HeatSpace n→ℝ×ℝ:=fun p=>(p.1,p.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hD:Measurable (fun z:ℝ×ℝ=>intervalDensity z.1 z.2):=by
    have H:(fun z:ℝ×ℝ=>intervalDensity z.1 z.2)=fun z=>intervalW z.1 z.2/2:=funext fun z=>by rw [intervalW_eq_density];ring
    rw [H];exact intervalW_joint_measurable.div_const _
  have H:=(((hD.comp hE).mul (intervalCurvature_positive_time_measurable.comp hE)).mul
    ((fiberMean_positive_time_measurable i hq).pow_const (2:ℕ))).ennreal_ofReal
  convert! H using 1
  funext p
  dsimp [E,Function.comp_def]
  by_cases ht:0< p.1 <;> simp [ht]

theorem cubeCurvature_fixedTime_le {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    ∫⁻ x:R245.HeatSpace (n+1),cubeCurvatureDensity t i q x≤
      ∫⁻ s:ℝ,∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v)*
        ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2):=by
  let E:=splitCoord i
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  rw [←hE.lintegral_comp_emb E.symm.measurableEmbedding (cubeCurvatureDensity t i q)]
  have hM':Measurable (fun p:ℝ×R245.HeatSpace n=>cubeCurvatureDensity t i q (E.symm p)):=by
    let F:R245.HeatSpace (n+1)→ℝ×R245.HeatSpace (n+1):=fun x=>(t,x)
    have hF:Measurable F:=measurable_const.prodMk measurable_id
    have hκ:Measurable (fun x:R245.HeatSpace (n+1)=>posteriorCurvature t (x i)):=by
      have H:=intervalCurvature_positive_time_measurable.comp
        (show Measurable (fun x:R245.HeatSpace (n+1)=>(t,x i)) from measurable_const.prodMk (measurable_pi_apply i))
      simpa [Function.comp_def,ht] using H
    have hK:Measurable (cubeDensity t : R245.HeatSpace (n+1)→ℝ):=by
      simpa only [F,Function.comp_def] using (cubeDensity_joint_measurable (n+1)).comp hF
    have hm:Measurable (cubePosterior t q):=by simpa only [F,Function.comp_def] using (cubePosterior_joint_measurable hq).comp hF
    have hC:Measurable (cubeCurvatureDensity t i q):=((hK.mul hκ).mul (hm.pow_const (2:ℕ))).ennreal_ofReal
    exact hC.comp E.symm.measurable
  rw [lintegral_prod _ hM'.aemeasurable]
  apply lintegral_mono
  intro s
  simp_rw [show ∀ x:R245.HeatSpace n,cubeCurvatureDensity t i q (E.symm (s,x))=_
    from fun x=>cubeCurvature_factor i ht s x q]
  -- Factor the nonnegative pinned weight.
  have hm:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (cubeDensity t x*(cubePosterior t q (E.symm (s,x)))^2)):=by
    let A:R245.HeatSpace n→ℝ×R245.HeatSpace (n+1):=fun x=>(t,E.symm (s,x))
    have hA:Measurable A:=measurable_const.prodMk (E.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hP:Measurable (fun x=>cubePosterior t q (E.symm (s,x))):=by
      simpa only [Function.comp_def,A] using (cubePosterior_joint_measurable hq).comp hA
    have hD:Measurable (cubeDensity t : R245.HeatSpace n→ℝ):=by
      simpa only [Function.comp_def] using (cubeDensity_joint_measurable n).comp
        (show Measurable (fun x:R245.HeatSpace n=>(t,x)) from measurable_const.prodMk measurable_id)
    exact (hD.mul (hP.pow_const (2:ℕ))).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  have H:=cubeFiber_Jensen_integral i ht s hq hM hb
  apply (mul_le_mul_right H _).trans
  have hm2:Measurable (fun v=>ENNReal.ofReal (cubeUniform v*(fiberMean i t s q v)^2)):=
    ((cubeUniform_measurable n).mul ((fiberMean_measurable i ht s hq).pow_const (2:ℕ))).ennreal_ofReal
  rw [←lintegral_const_mul _ hm2]
  apply le_of_eq
  apply lintegral_congr
  intro v
  rw [ENNReal.ofReal_mul (cubeUniform_nonneg _),ENNReal.ofReal_mul
    (mul_nonneg (intervalDensity_pos ht s).le (posteriorCurvature_nonneg ht s))]
  ring

end
end R248.Actual

end

/-! ## R248.ActualCubeGrowth -/

@[expose] public section

/-! A reusable fixed-time polynomial envelope. All weighted products in the
cube integration by parts are controlled by the true product heat density,
not by an integrability hypothesis on the claimed energy. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def cubePoly {d:ℕ} (x:R245.HeatSpace d):ℝ:=∏ i:Fin d,(1+|x i|)

theorem cubePoly_ge_one {d:ℕ} (x:R245.HeatSpace d):1≤ cubePoly x:=by
  unfold cubePoly
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun i:Fin d=>(1:ℝ)) (g:=fun i=>1+|x i|) (fun _ _=>zero_le_one) (fun i _=>le_add_of_nonneg_right (abs_nonneg _)))

theorem cubePoly_coordinate {d:ℕ} (x:R245.HeatSpace d) (i:Fin d):1+|x i|≤ cubePoly x:=by
  unfold cubePoly
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (by positivity) (by simpa using (Finset.prod_le_prod₀ (s:=Finset.univ.erase i) (f:=fun j:Fin d=>(1:ℝ)) (g:=fun j=>1+|x j|) (fun _ _=>zero_le_one) (fun j _=>le_add_of_nonneg_right (abs_nonneg _))))

theorem cubePoly_measurable {d:ℕ}:Measurable (cubePoly (d:=d)):=by
  unfold cubePoly
  exact Finset.measurable_prod _ (fun i _=>measurable_const.add (continuous_abs.measurable.comp (measurable_pi_apply i)))

theorem cubeDensity_fixed_measurable {d:ℕ} (t:ℝ):Measurable (cubeDensity (d:=d) t):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  simpa only [E,Function.comp_def] using (cubeDensity_joint_measurable d).comp hE

theorem cubePosterior_fixed_measurable {d:ℕ} (t:ℝ) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePosterior t q):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  simpa [E,Function.comp_def] using (cubePosterior_joint_measurable hq).comp hE

theorem cubeCurvature_measurable {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):Measurable (fun x:R245.HeatSpace d=>posteriorCurvature t (x i)):=by
  let E:R245.HeatSpace d→ℝ×ℝ:=fun x=>(t,x i)
  have hE:Measurable E:=measurable_const.prodMk (measurable_pi_apply i)
  simpa [E,Function.comp_def,ht] using intervalCurvature_positive_time_measurable.comp hE

theorem cubeScore_measurable {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):Measurable (cubeScore (d:=d) t i):=by
  have H:Continuous (intervalScore t):=continuous_iff_continuousAt.mpr fun x=>(intervalScore_hasDerivAt ht x).continuousAt
  exact H.measurable.comp (measurable_pi_apply i)

theorem cubeDensity_poly_integrable {d:ℕ} {t:ℝ} (ht:0< t):
    Integrable (fun x:R245.HeatSpace d=>cubeDensity t x*cubePoly x^2):=by
  have hI:Integrable (fun x:ℝ=>intervalDensity t x*(1+|x|)^2):=by
    have H:=(intervalW_poly_integrable ht).const_mul (1/2:ℝ)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
  have hP:Integrable (fun x:R245.HeatSpace d=>∏ i:Fin d,intervalDensity t (x i)*(1+|x i|)^2):=by
    exact (Integrable.fin_nat_prod (fun i:Fin d=>hI))
  apply hP.congr
  exact Eventually.of_forall fun x=>by dsimp only;unfold cubeDensity cubePoly;rw [Finset.prod_mul_distrib,Finset.prod_pow]

def CubeGrowth {d:ℕ} (k:ℕ) (f:R245.HeatSpace d→ℝ):Prop:=
    Measurable f ∧ ∃ C:ℝ,0≤ C ∧ ∀ x,|f x|≤ C*cubePoly x^k

theorem cubeGrowth_bounded {d:ℕ} {f:R245.HeatSpace d→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):CubeGrowth 0 f:=by
  exact ⟨hf,M,hM,fun x=>by simpa using hb x⟩

theorem CubeGrowth.mono {d:ℕ} {a b:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hab:a≤ b):CubeGrowth b f:=by
  rcases hf with ⟨hM,C,hC,hb⟩
  exact ⟨hM,C,hC,fun x=>(hb x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (cubePoly_ge_one x) hab) hC)⟩

theorem CubeGrowth.add {d:ℕ} {a:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth a g):CubeGrowth a (fun x=>f x+g x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  rcases hg with ⟨hg,D,hD,hgB⟩
  refine ⟨hf.add hg,C+D,add_nonneg hC hD,fun x=>?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (hfB x) (hgB x)).trans_eq (by ring))

theorem CubeGrowth.neg {d:ℕ} {a:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f):CubeGrowth a (fun x=> -f x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  exact ⟨hf.neg,C,hC,fun x=>by simpa using hfB x⟩

theorem CubeGrowth.sub {d:ℕ} {a:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth a g):CubeGrowth a (fun x=>f x-g x):=by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem CubeGrowth.mul {d:ℕ} {a b:ℕ} {f g:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (hg:CubeGrowth b g):CubeGrowth (a+b) (fun x=>f x*g x):=by
  rcases hf with ⟨hf,C,hC,hfB⟩
  rcases hg with ⟨hg,D,hD,hgB⟩
  refine ⟨hf.mul hg,C*D,mul_nonneg hC hD,fun x=>?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hfB x) (hgB x) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (le_trans zero_le_one (cubePoly_ge_one x)) _))).trans_eq ?_
  rw [pow_add];ring

theorem CubeGrowth.integrable {d:ℕ} {a:ℕ} {f:R245.HeatSpace d→ℝ} (hf:CubeGrowth a f) (ha:a≤2) {t:ℝ} (ht:0< t):
    Integrable (fun x=>cubeDensity t x*f x):=by
  rcases hf.mono ha with ⟨hf,C,hC,hfB⟩
  apply ((cubeDensity_poly_integrable (d:=d) ht).const_mul C).mono'
  · exact ((cubeDensity_fixed_measurable t).mul hf).aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeDensity_pos ht x).le]
      exact (mul_le_mul_of_nonneg_left (hfB x) (cubeDensity_pos ht x).le).trans_eq (by ring)

theorem cubeScore_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):CubeGrowth 1 (cubeScore (d:=d) t i):=by
  refine ⟨cubeScore_measurable ht i,1/(2*t),by positivity,fun x=>?_⟩
  have H:=intervalScore_abs_le ht (x i)
  unfold cubeScore
  rw [pow_one]
  exact H.trans (by rw [div_eq_mul_inv,one_div,mul_comm (1+|x i|)];exact mul_le_mul_of_nonneg_left (cubePoly_coordinate x i) (by positivity))

theorem cubeCurvature_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):
    CubeGrowth 0 (fun x:R245.HeatSpace d=>posteriorCurvature t (x i)):=by
  apply cubeGrowth_bounded (cubeCurvature_measurable ht i) (M:=1/(2*t)) (by positivity)
  intro x
  rw [abs_of_nonneg (posteriorCurvature_nonneg ht _)]
  exact posteriorCurvature_le ht _

theorem cubePostD_measurable {d:ℕ} (t:ℝ) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePostD t q i):=by
  exact ((cubePosterior_fixed_measurable t ((clippedCoord_measurable i).mul hq)).sub
    ((cubePosterior_fixed_measurable t (clippedCoord_measurable i)).mul (cubePosterior_fixed_measurable t hq))).div_const _

theorem cubePostD2_measurable {d:ℕ} (t:ℝ) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubePostD2 t q i j):=by
  exact (((cubePostD_measurable t j ((clippedCoord_measurable i).mul hq)).sub
    ((cubePostD_measurable t j (clippedCoord_measurable i)).mul (cubePosterior_fixed_measurable t hq))).sub
    ((cubePosterior_fixed_measurable t (clippedCoord_measurable i)).mul (cubePostD_measurable t j hq))).div_const _

theorem cubePosterior_growth {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):CubeGrowth 0 (cubePosterior t q):=
  cubeGrowth_bounded (cubePosterior_fixed_measurable t hq) hM (fun x=>cubePosterior_abs_le ht x hq hM hb)

theorem cubePostD_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):CubeGrowth 0 (cubePostD t q i):=
  cubeGrowth_bounded (cubePostD_measurable t i hq) (by positivity) (cubePostD_abs_le ht i hq hM hb)

theorem cubePostD2_growth {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):CubeGrowth 0 (cubePostD2 t q i j):=
  cubeGrowth_bounded (cubePostD2_measurable t i j hq) (by positivity) (cubePostD2_abs_le ht i j hq hM hb)

end
end R248.Actual

end

/-! ## R248.ActualWeightedDivergence -/

@[expose] public section

/-! The fixed-time true weighted Bochner identity for coordinate divergence.
All integrations by parts have verified coordinate derivatives and integrable
Gaussian envelopes. Mixed derivatives are the covariance derivatives of the
actual posterior, and the curvature tensor is diagonal for the true cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem weighted_adjoint {n:ℕ} {t:ℝ} (ht:0< t) (i:Fin (n+1))
    {f f1 g g1:R245.HeatSpace (n+1)→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1)
    (hF:CubeGrowth 0 f) (hF1:CubeGrowth 0 f1) (hG:CubeGrowth 1 g) (hG1:CubeGrowth 1 g1):
    ∫ x,cubeDensity t x*f x*g1 x=
      ∫ x,cubeDensity t x*(-f1 x-cubeScore t i x*f x)*g x:=by
  let w:R245.HeatSpace (n+1)→ℝ:=cubeDensity t
  let sc:=cubeScore (d:=n+1) t i
  have hsc:=cubeScore_growth (d:=n+1) ht i
  have hB:CubeGrowth 1 (fun x=>sc x*f x+f1 x):=
    (hsc.mul hF).add (hF1.mono (by decide))
  have hA:Integrable (fun x=>w x*f x*g1 x):=by
    have H:=((hF.mul hG1).integrable (by decide) ht)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hC:Integrable (fun x=>w x*f x*g x):=by
    have H:=((hF.mul hG).integrable (by decide) ht)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hD:Integrable (fun x=>(w x*sc x*f x+w x*f1 x)*g x):=by
    have HH:=((hB.mul hG).integrable (by decide) ht)
    apply HH.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hW:CoordDeriv i w (fun x=>w x*sc x):=cubeDensity_coord_deriv ht i
  have H:=coord_global_IBP i (coordDeriv_mul hW hf) hg hA hD hC
  rw [←integral_neg] at H
  apply H.trans
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by dsimp [w,sc];ring

def cubeAdjoint {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -cubePostD t q i x-cubeScore t i x*cubePosterior t q x

def cubeAdjointDerivative {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (j i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -cubePostD2 t q j i x-cubeScore t j x*cubePostD t q i x+
      (if i=j then posteriorCurvature t (x j)*cubePosterior t q x else 0)

theorem cubeAdjoint_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CoordDeriv i (cubeAdjoint t q j) (cubeAdjointDerivative t q j i):=by
  intro x
  have hD:=(cubePostD_coord_deriv ht j i hq hM hb) x
  have hF:=(cubePosterior_coord_deriv ht i hq hM hb) x
  have hS:=cubeScore_coord_deriv ht x i j
  have H:=hD.neg.sub (hS.mul hF)
  simp only [R245.coordLine_zero] at H
  convert! H using 1
  unfold cubeAdjointDerivative
  by_cases hij:i=j <;> simp [hij] <;> ring

theorem cubeAdjoint_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CubeGrowth 1 (cubeAdjoint t q i):=by
  have hd:=cubePostD_growth ht i hq hM hb
  exact (hd.neg.mono (by decide)).sub ((cubeScore_growth ht i).mul (cubePosterior_growth ht hq hM hb))

theorem cubeAdjointDerivative_growth {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CubeGrowth 1 (cubeAdjointDerivative t q j i):=by
  have hd:=cubePostD2_growth ht j i hq hM hb
  have hg:=cubePostD_growth ht i hq hM hb
  have hF:=cubePosterior_growth ht hq hM hb
  have hκ:CubeGrowth 0 (fun x=>if i=j then posteriorCurvature t (x j)*cubePosterior t q x else 0):=by
    by_cases hij:i=j
    · simpa only [if_pos hij] using (cubeCurvature_growth ht j).mul hF
    · simp only [if_neg hij]
      exact cubeGrowth_bounded (M:=0) measurable_const le_rfl (fun _=>by simp)
  exact ((hd.neg.mono (by decide)).sub ((cubeScore_growth ht j).mul hg)).add (hκ.mono (by decide))

theorem cubeAdjoint_pair_identity {n:ℕ} {t:ℝ} (ht:0< t) (i j:Fin (n+1))
    {f g:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f) (hg:Measurable g)
    {M:ℝ} (hM:0≤ M) (hfb:∀ x,|f x|≤ M) (hgb:∀ x,|g x|≤ M):
    ∫ x,cubeDensity t x*cubeAdjoint t f i x*cubeAdjoint t g j x=
      (∫ x,cubeDensity t x*cubePostD t f j x*cubePostD t g i x)+
      (if i=j then ∫ x,cubeDensity t x*posteriorCurvature t (x j)*cubePosterior t f x*cubePosterior t g x else 0):=by
  let w:=cubeDensity (d:=n+1) t
  let P:=cubePosterior t f
  let Q:=cubePosterior t g
  let H:=cubePostD t g i
  let HP:=cubePostD t f j
  let K:R245.HeatSpace (n+1)→ℝ:=fun x=> -cubePostD2 t g i j x-cubeScore t j x*H x
  let D:R245.HeatSpace (n+1)→ℝ:=fun x=>if i=j then posteriorCurvature t (x j)*Q x else 0
  have H1:=weighted_adjoint ht i (cubePosterior_coord_deriv ht i hf hM hfb)
    (cubeAdjoint_coord_deriv ht i j hg hM hgb)
    (cubePosterior_growth ht hf hM hfb)
    (cubePostD_growth ht i hf hM hfb)
    (cubeAdjoint_growth ht j hg hM hgb)
    (cubeAdjointDerivative_growth ht i j hg hM hgb)
  have H2:=weighted_adjoint ht j (cubePostD_coord_deriv ht i j hg hM hgb)
    (cubePosterior_coord_deriv ht j hf hM hfb)
    (cubePostD_growth ht i hg hM hgb)
    (cubePostD2_growth ht i j hg hM hgb)
    ((cubePosterior_growth ht hf hM hfb).mono (by decide))
    ((cubePostD_growth ht j hf hM hfb).mono (by decide))
  have hK:CubeGrowth 1 K:=
    ((cubePostD2_growth ht i j hg hM hgb).neg.mono (by decide)).sub
      ((cubeScore_growth ht j).mul (cubePostD_growth ht i hg hM hgb))
  have hD:CubeGrowth 0 D:=by
    by_cases hij:i=j
    · simpa only [D,if_pos hij] using (cubeCurvature_growth ht j).mul (cubePosterior_growth ht hg hM hgb)
    · simpa only [D,if_neg hij] using (cubeGrowth_bounded (d:=n+1) (f:=fun _=>0) measurable_const (M:=0) le_rfl (fun _=>by simp))
  have hI:Integrable (fun x=>w x*P x*K x):=by
    apply (((cubePosterior_growth ht hf hM hfb).mul hK).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w,P];ring
  have hJ:Integrable (fun x=>w x*P x*D x):=by
    apply (((cubePosterior_growth ht hf hM hfb).mul hD).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w,P];ring
  have hSplit:(∫ x,w x*P x*cubeAdjointDerivative t g j i x)=
      (∫ x,w x*P x*K x)+(∫ x,w x*P x*D x):=by
    rw [←integral_add hI hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      unfold K D cubeAdjointDerivative
      dsimp only
      rw [cubePostD2_symmetric t j i g x]
      ring
  calc
    _=(∫ x,w x*P x*cubeAdjointDerivative t g j i x):=H1.symm
    _=_:=hSplit
    _=_:=by
      have h2:(∫ x,w x*P x*K x)=(∫ x,w x*HP x*H x):=by
        apply Eq.trans _ (Eq.trans H2.symm _)
        · apply integral_congr_ae
          exact Eventually.of_forall fun x=>by dsimp [w,P,K,H];ring
        · apply integral_congr_ae
          exact Eventually.of_forall fun x=>by dsimp [w,HP,H];ring
      rw [h2]
      congr 1
      by_cases hij:i=j
      · simp only [D,if_pos hij]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp [w,P,Q];ring
      · simp [D,hij]

end
end R248.Actual

end

/-! ## R248.ActualCubeFlux -/

@[expose] public section

/-! Real physical flux and derivatives. The normalized density and numerator
are exactly the actual heat semigroup applied to the uniform cube and its
bounded datum. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def cubeFlux {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    cubeScore t i x*cubePosterior t q x+cubePostD t q i x

def cubeFluxD {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -posteriorCurvature t (x i)*cubePosterior t q x+
      cubeScore t i x*cubePostD t q i x+cubePostD2 t q i i x

theorem cubeFlux_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CubeGrowth 1 (cubeFlux t q i):=
    ((cubeScore_growth ht i).mul (cubePosterior_growth ht hq hM hb)).add
      ((cubePostD_growth ht i hq hM hb).mono (by decide))

theorem cubeFluxD_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CubeGrowth 1 (cubeFluxD t q i):=by
  have H:=((cubeCurvature_growth ht i).neg.mul (cubePosterior_growth ht hq hM hb)).mono (b:=1) (by decide)
  exact (H.add ((cubeScore_growth ht i).mul (cubePostD_growth ht i hq hM hb))).add
    ((cubePostD2_growth ht i i hq hM hb).mono (by decide))

theorem cubeFlux_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CoordDeriv i (cubeFlux t q i) (cubeFluxD t q i):=by
  intro x
  have hS:=cubeScore_coord_deriv ht x i i
  have hP:=(cubePosterior_coord_deriv ht i hq hM hb) x
  have hD:=(cubePostD_coord_deriv ht i i hq hM hb) x
  have H:=(hS.fun_mul hP).fun_add hD
  simpa only [↓reduceIte,R245.coordLine_zero,cubeFlux,cubeFluxD] using H

theorem cubeNumerator_heat {d:ℕ} {t:ℝ} (ht:0< t) (q:R245.HeatSpace d→ℝ) :
    R245.heatR t (cubeInput q)=(fun x=>cubeDensity t x*cubePosterior t q x):=by
  funext x
  rw [cubePosterior_eq_heat_div ht]
  field_simp [(cubeDensity_pos ht x).ne']; rfl

theorem cubeNumerator_DK {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    R245.heatR_DK t (cubeInput q) i=(fun x=>cubeDensity t x*cubeFlux t q i x):=by
  have hG:CoordDeriv i (R245.heatR t (cubeInput q)) (R245.heatR_DK t (cubeInput q) i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  rw [cubeNumerator_heat ht] at hG
  have he:=coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) (cubePosterior_coord_deriv ht i hq hM hb))
  rw [he]
  funext x
  unfold cubeFlux
  ring

theorem cubeNumerator_D2 {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    R245.heatR_D2 t (cubeInput q) i=(fun x=>cubeDensity t x*(cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x)):=by
  have hG:CoordDeriv i (R245.heatR_DK t (cubeInput q) i) (R245.heatR_D2 t (cubeInput q) i):=
    fun x=>R245.heatR_second_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  rw [cubeNumerator_DK ht i hq hM hb] at hG
  have he:=coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) (cubeFlux_coord_deriv ht i hq hM hb))
  rw [he];funext x;ring

theorem cubeUniform_DK {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):
    R245.heatR_DK t (cubeUniform (d:=d)) i=(fun x=>cubeDensity t x*cubeScore t i x):=by
  have hb:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:CoordDeriv i (R245.heatR t (cubeUniform (d:=d))) (R245.heatR_DK t cubeUniform i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hb x i
  have he:(R245.heatR t (cubeUniform (d:=d)))=cubeDensity t:=funext fun x=>cubeDensity_heatR t ht x
  rw [he] at hG
  exact coordDeriv_unique hG (cubeDensity_coord_deriv ht i)

theorem cubeUniform_D2 {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):
    R245.heatR_D2 t (cubeUniform (d:=d)) i=(fun x=>cubeDensity t x*(cubeScore t i x^2-posteriorCurvature t (x i))):=by
  have hb:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:CoordDeriv i (R245.heatR_DK t (cubeUniform (d:=d)) i) (R245.heatR_D2 t cubeUniform i):=
    fun x=>R245.heatR_second_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hb x i
  rw [cubeUniform_DK ht i] at hG
  have hS:CoordDeriv i (cubeScore (d:=d) t i) (fun x=> -posteriorCurvature t (x i)):=fun x=>by
    simpa only [↓reduceIte] using cubeScore_coord_deriv ht x i i
  rw [coordDeriv_unique hG (coordDeriv_mul (cubeDensity_coord_deriv ht i) hS)]
  funext x;ring

theorem cubeNumerator_D2_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    CubeGrowth 2 (fun x=>cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x):=
    ((cubeScore_growth ht i).mul (cubeFlux_growth ht i hq hM hb)).add
      ((cubeFluxD_growth ht i hq hM hb).mono (by decide))

theorem cubeUniform_D2_growth {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):
    CubeGrowth 2 (fun x:R245.HeatSpace d=>cubeScore t i x^2-posteriorCurvature t (x i)):=by
  simpa only [pow_two] using (((cubeScore_growth ht i).mul (cubeScore_growth ht i)).sub
    ((cubeCurvature_growth ht i).mono (by decide)))

theorem cubeNumerator_DK_neg_adjoint {n:ℕ} {t:ℝ} (ht:0< t) (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M) (x:R245.HeatSpace (n+1)):
    R245.heatR_DK t (cubeInput q) i x= -cubeDensity t x*cubeAdjoint t q i x:=by
  rw [cubeNumerator_DK ht i hq hM hb]
  unfold cubeAdjoint cubeFlux
  ring

end
end R248.Actual

end

/-! ## R248.ActualCubeEnergyIBP -/

@[expose] public section

/-! Physical heat energy identity at each positive time, with actual
coordinate integrations by parts and bounds justified by the Gaussian
weight. The time integration is handled separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeEnergy_IBP_coordinate {n:ℕ} {t:ℝ} (ht:0< t) (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ∫ x,2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
      (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x=
        -2*(∫ x,cubeDensity t x*(cubePostD t q i x)^2):=by
  let m:=cubePosterior t q
  let w:=cubeDensity (d:=n+1) t
  let f1:=R245.heatR_DK t (cubeInput q) i
  let f2:=R245.heatR_D2 t (cubeInput q) i
  let w1:=R245.heatR_DK t (cubeUniform (d:=n+1)) i
  let w2:=R245.heatR_D2 t (cubeUniform (d:=n+1)) i
  let md:=cubePostD t q i
  have h1:CoordDeriv i f1 f2:=fun x=>R245.heatR_second_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  have hU:∀ y:R245.HeatSpace (n+1),|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have h2:CoordDeriv i w1 w2:=fun x=>R245.heatR_second_kernel_deriv t ht (cubeUniform_measurable _) 1 zero_le_one hU x i
  have hm:=cubePosterior_coord_deriv ht i hq hM hb
  have hmg:=cubePosterior_growth ht hq hM hb
  have hdg:=cubePostD_growth ht i hq hM hb
  have hF:=cubeFlux_growth ht i hq hM hb
  have hS:=cubeScore_growth (d:=n+1) ht i
  have hf1:f1=fun x=>w x*cubeFlux t q i x:=cubeNumerator_DK ht i hq hM hb
  have hf2:f2=fun x=>w x*(cubeScore t i x*cubeFlux t q i x+cubeFluxD t q i x):=cubeNumerator_D2 ht i hq hM hb
  have hw1:w1=fun x=>w x*cubeScore t i x:=cubeUniform_DK ht i
  have hw2:w2=fun x=>w x*(cubeScore t i x^2-posteriorCurvature t (x i)):=cubeUniform_D2 ht i
  have hIA:Integrable (fun x=>m x*f2 x):=by
    rw [hf2]
    apply ((hmg.mul (cubeNumerator_D2_growth ht i hq hM hb)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hIB:Integrable (fun x=>md x*f1 x):=by
    rw [hf1]
    apply ((hdg.mul hF).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [md,w];ring
  have hIC:Integrable (fun x=>m x*f1 x):=by
    rw [hf1]
    apply ((hmg.mul hF).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hJA:Integrable (fun x=>m x^2*w2 x):=by
    rw [hw2]
    apply (((hmg.mul hmg).mul (cubeUniform_D2_growth ht i)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have hJB:Integrable (fun x=>2*m x*md x*w1 x):=by
    rw [hw1]
    apply ((((hmg.mul hdg).mul hS).integrable (by decide) ht).const_mul 2).congr
    exact Eventually.of_forall fun x=>by dsimp [m,md,w];ring
  have hJC:Integrable (fun x=>m x^2*w1 x):=by
    rw [hw1]
    apply (((hmg.mul hmg).mul hS).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [m,w];ring
  have H1:=coord_global_IBP i hm h1 hIA hIB hIC
  have H2:=coord_global_IBP i (coordDeriv_sq hm) h2 hJA hJB hJC
  change (∫ x,2*m x*f2 x-m x^2*w2 x)=_
  have hIA2:Integrable (fun x=>2*m x*f2 x):=by
    apply (hIA.const_mul 2).congr
    exact Eventually.of_forall fun x=>by dsimp only;ring
  change (∫ x,m x*f2 x)= -∫ x,md x*f1 x at H1
  change (∫ x,m x^2*w2 x)= -∫ x,2*m x*md x*w1 x at H2
  rw [integral_sub hIA2 hJA,show (∫ x,2*m x*f2 x)=2*∫ x,m x*f2 x by
    rw [←integral_const_mul];apply integral_congr_ae;exact Eventually.of_forall fun x=>by dsimp only;ring,H1,H2]
  have H3:(2*(-∫ x,md x*f1 x))-(-∫ x,2*m x*md x*w1 x)=
      ∫ x,-2*(md x*f1 x)+2*m x*md x*w1 x:=by
    rw [integral_add (hIB.const_mul (-2)) hJB,integral_const_mul]
    ring
  rw [H3,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    rw [hf1,hw1]
    unfold cubeFlux
    dsimp [m,md,w]
    ring

def cubeEnergyTimeDerivative {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
    2*cubePosterior t q x*R245.heatR_Dt t (cubeInput q) x-
      (cubePosterior t q x)^2*R245.heatR_Dt t cubeUniform x

theorem cubeEnergy_derivative_integral {n:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ∫ x,cubeEnergyTimeDerivative t q x=
       -2*∑ i:Fin (n+1),∫ x,cubeDensity t x*(cubePostD t q i x)^2:=by
  have hU:∀ y:R245.HeatSpace (n+1),|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hq' :=cubeInput_abs_le hM hb
  have hqD:∀ x:R245.HeatSpace (n+1),R245.heatR_Dt t (cubeInput q) x=∑ i,R245.heatR_D2 t (cubeInput q) i x:=
    fun x=>R245.heatR_Dt_sum_D2 t ht (cubeInput_measurable hq) M hM hq' x
  have hUD:∀ x:R245.HeatSpace (n+1),R245.heatR_Dt t cubeUniform x=∑ i,R245.heatR_D2 t cubeUniform i x:=
    fun x=>R245.heatR_Dt_sum_D2 t ht (cubeUniform_measurable _) 1 zero_le_one hU x
  have hF:∀ x:R245.HeatSpace (n+1),cubeEnergyTimeDerivative t q x=
      ∑ i:Fin (n+1),(2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
        (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
    intro x
    unfold cubeEnergyTimeDerivative
    rw [hqD,hUD,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hm:=cubePosterior_growth ht hq hM hb
  have hI (i:Fin (n+1)):Integrable (fun x=>2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x-
        (cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
    have h1:Integrable (fun x=>2*cubePosterior t q x*R245.heatR_D2 t (cubeInput q) i x):=by
      rw [cubeNumerator_D2 ht i hq hM hb]
      apply (((hm.mul (cubeNumerator_D2_growth ht i hq hM hb)).integrable (by decide) ht).const_mul 2).congr
      exact Eventually.of_forall fun x=>by dsimp only;ring
    have h2:Integrable (fun x=>(cubePosterior t q x)^2*R245.heatR_D2 t cubeUniform i x):=by
      rw [cubeUniform_D2 ht i]
      apply (((hm.mul hm).mul (cubeUniform_D2_growth ht i)).integrable (by decide) ht).congr
      exact Eventually.of_forall fun x=>by dsimp only;ring
    exact h1.sub h2
  simp_rw [hF]
  rw [integral_finsetSum _ (fun i _=>hI i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact cubeEnergy_IBP_coordinate ht i hq hM hb

end
end R248.Actual

end

/-! ## R248.ActualCubeCurvatureBudget -/

@[expose] public section

/-! Entire true cube curvature budget over all coordinates and all
positive times up to one, by actual source fiber Fubini. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def cubeUniformEnergy {d:ℕ} (q:R245.HeatSpace d→ℝ):ℝ≥0∞:=
  ∫⁻ y,ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2)
def intervalHardyConstant:ℝ≥0∞:=
  ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2

theorem uniformInterval_energy_eq (q:ℝ→ℝ) (hq:Measurable q):
    ∫⁻ y,ENNReal.ofReal (uniformInterval y)*ENNReal.ofReal (q y^2)=
      (1/2:ℝ≥0∞)*intervalInputEnergy (fun y=>(q y:ℂ)):=by
  have H:(fun y=>ENNReal.ofReal (uniformInterval y)*ENNReal.ofReal (q y^2))=
    intervalI.indicator (fun y=>(1/2:ℝ≥0∞)*ENNReal.ofReal ‖(q y:ℂ)‖^2):=by
    funext y
    unfold uniformInterval
    by_cases hy:y∈intervalI
    · simp only [indicator_of_mem hy,Complex.norm_real,Real.norm_eq_abs]
      rw [←ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
        show ENNReal.ofReal (1/2)= (1/2:ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num]
    · simp [hy]
  rw [H,lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc),lintegral_const_mul]
  · exact rfl
  · exact ((Complex.measurable_ofReal.comp hq).norm.ennreal_ofReal.pow_const (2:ℕ))

theorem cubeUniformEnergy_split {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):
    cubeUniformEnergy q=(1/2:ℝ≥0∞)*
      ∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v)*
        intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ)):=by
  let E:=splitCoord i
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  unfold cubeUniformEnergy
  rw [←hE.lintegral_comp_emb E.symm.measurableEmbedding
    (fun y=>ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2))]
  have hF:Measurable (fun p:ℝ×R245.HeatSpace n=>ENNReal.ofReal (cubeUniform (E.symm p))*ENNReal.ofReal (q (E.symm p)^2)):=
    (((cubeUniform_measurable _).comp E.symm.measurable).ennreal_ofReal).mul
      (((hq.comp E.symm.measurable).pow_const (2:ℕ)).ennreal_ofReal)
  rw [lintegral_prod_symm _ hF.aemeasurable]
  have hEq:∀ v:R245.HeatSpace n,(∫⁻ u:ℝ,ENNReal.ofReal (cubeUniform (E.symm (u,v)))*ENNReal.ofReal (q (E.symm (u,v))^2))=
      (1/2:ℝ≥0∞)*(ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=by
    intro v
    have he:∀ u:ℝ,cubeUniform (E.symm (u,v))=uniformInterval u*cubeUniform v:=fun u=>cubeUniform_split i u v
    simp_rw [he,ENNReal.ofReal_mul (uniformInterval_nonneg _)]
    have H:∀ u:ℝ,(ENNReal.ofReal (uniformInterval u)*ENNReal.ofReal (cubeUniform v))*ENNReal.ofReal (q (E.symm (u,v))^2)=
      ENNReal.ofReal (cubeUniform v)*(ENNReal.ofReal (uniformInterval u)*ENNReal.ofReal ((fiberInput i q v u)^2)):=by
      intro u;unfold fiberInput E;ring
    simp_rw [H]
    rw [lintegral_const_mul _ ((uniformInterval_measurable.ennreal_ofReal).fun_mul (((fiberInput_measurable i hq v).pow_const (2:ℕ)).ennreal_ofReal)),
      uniformInterval_energy_eq _ (fiberInput_measurable i hq v)]
    ring
  simp_rw [hEq]
  apply lintegral_const_mul
  have hf:Measurable (fun p:R245.HeatSpace n×ℝ=>ENNReal.ofReal (cubeUniform p.1)*
      ENNReal.ofReal ‖(fiberInput i q p.1 p.2:ℂ)‖^2):=by
    let F:R245.HeatSpace n×ℝ→R245.HeatSpace (n+1):=fun p=>(splitCoord i).symm (p.2,p.1)
    have hF:Measurable F:=(splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst)
    have hm:Measurable (fun p:R245.HeatSpace n×ℝ=>fiberInput i q p.1 p.2):=hq.comp hF
    exact (((cubeUniform_measurable n).comp measurable_fst).ennreal_ofReal).mul
      ((Complex.measurable_ofReal.comp hm).norm.ennreal_ofReal.pow_const (2:ℕ))
  have hInt:Measurable (fun v:R245.HeatSpace n=>∫⁻ u in intervalI,ENNReal.ofReal (cubeUniform v)*
      ENNReal.ofReal ‖(fiberInput i q v u:ℂ)‖^2):=hf.lintegral_prod_right' (ν:=volume.restrict intervalI)
  have hEq2:∀ v:R245.HeatSpace n,(∫⁻ u in intervalI,ENNReal.ofReal (cubeUniform v)*
      ENNReal.ofReal ‖(fiberInput i q v u:ℂ)‖^2)=ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ)):=by
    intro v
    unfold intervalInputEnergy
    exact lintegral_const_mul _ ((Complex.measurable_ofReal.comp (fiberInput_measurable i hq v)).norm.ennreal_ofReal.pow_const (2:ℕ))
  simpa only [hEq2] using hInt

theorem cubeCurvature_budget {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    ∫⁻ t in Ioc 0 1,∫⁻ x:R245.HeatSpace (n+1),cubeCurvatureDensity t i q x≤
      intervalHardyConstant*cubeUniformEnergy q:=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  let V:=R245.HeatSpace n
  let F:ℝ→ℝ→V→ℝ≥0∞:=fun t s v=>if 0< t then
    ENNReal.ofReal (cubeUniform v)*ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0
  have hFm:Measurable (fun p:ℝ×ℝ×V=>F p.1 p.2.1 p.2.2):=by
    have H:=(((cubeUniform_measurable n).comp (measurable_snd.comp measurable_snd)).ennreal_ofReal).mul
      (normalizedCurvatureDensity_measurable i hq)
    convert! H using 1
    funext p
    unfold F
    by_cases ht:0< p.1 <;> simp [ht]
  calc
    _≤∫⁻ t,∫⁻ s:ℝ,∫⁻ v:V,F t s v ∂volume ∂volume ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have H:=cubeCurvature_fixedTime_le i ht.1 hq hM hb
      simpa [F,ht.1] using H
    _=∫⁻ v:V,∫⁻ t,∫⁻ s:ℝ,F t s v ∂volume ∂μ:=by
      have hInner:∀ t:ℝ,(∫⁻ s:ℝ,∫⁻ v:V,F t s v)=∫⁻ v:V,∫⁻ s:ℝ,F t s v:=by
        intro t
        exact lintegral_lintegral_swap (hFm.comp (show Measurable (fun p:ℝ×V=>(t,p)) from measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hInner]
      have hmap:Measurable (fun p:(ℝ×V)×ℝ=>(p.1.1,(p.2,p.1.2))):=
        (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have hG:Measurable (fun p:(ℝ×V)×ℝ=>F p.1.1 p.2 p.1.2):=hFm.comp hmap
      exact lintegral_lintegral_swap (hG.lintegral_prod_right' (ν:=volume)).aemeasurable
    _≤∫⁻ v:V,ENNReal.ofReal (cubeUniform v)*((intervalHardyConstant/2)*
        intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=by
      apply lintegral_mono
      intro v
      have hM' := normalized_interval_curvature_budget (fiberInput_measurable i hq v) hM (fun u=>hb _)
      have hMeas:Measurable (fun p:ℝ×ℝ=>if 0< p.1 then ENNReal.ofReal (intervalDensity p.1 p.2*posteriorCurvature p.1 p.2*(fiberMean i p.1 p.2 q v)^2) else 0):=
        (normalizedCurvatureDensity_measurable i hq).comp (show Measurable (fun p:ℝ×ℝ=>(p.1,(p.2,v))) from measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have he:∀ t s,F t s v=ENNReal.ofReal (cubeUniform v)*
        (if 0< t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=by
        intro t s;unfold F;by_cases ht:0< t <;> simp [ht]
      have hInner:∀ t:ℝ,(∫⁻ s:ℝ,F t s v)=ENNReal.ofReal (cubeUniform v)*
          (∫⁻ s:ℝ,if 0< t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=by
        intro t
        rw [show (fun s:ℝ=>F t s v)=fun s=>ENNReal.ofReal (cubeUniform v)*
          (if 0< t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0) from funext (he t)]
        have hS:Measurable (fun s:ℝ=>if 0< t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=
          hMeas.comp (show Measurable (fun s:ℝ=>(t,s)) from measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hS
      simp_rw [hInner]
      rw [lintegral_const_mul _ (hMeas.lintegral_prod_right' (ν:=volume))]
      apply mul_le_mul_right
      apply le_trans _ hM'
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [if_pos ht.1,fiberMean]; exact le_rfl
    _=_:=by
      rw [cubeUniformEnergy_split i hq]
      -- Reassociate the fixed scalar and pull it outside the integral.
      have H:(fun v:V=>ENNReal.ofReal (cubeUniform v)*((intervalHardyConstant/2)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))))=
        fun v=>(intervalHardyConstant/2)*(ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=funext fun v=>by ring
      rw [H,lintegral_const_mul]
      · simp only [div_eq_mul_inv,one_mul,mul_assoc]; rfl
      · have hqM:Measurable (fun p:V×ℝ=>fiberInput i q p.1 p.2):=hq.comp
          ((splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst))
        have hM:Measurable (fun v:V=>intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=
          ((Complex.measurable_ofReal.comp hqM).norm.ennreal_ofReal.pow_const (2:ℕ)).lintegral_prod_right' (ν:=volume.restrict intervalI)
        exact (cubeUniform_measurable n).ennreal_ofReal.mul hM

end
end R248.Actual

end

/-! ## R248.ActualCubeEnergyMass -/

@[expose] public section

/-! Actual conditional expectation energy contraction with the exact source
norm, valid without a separate bound per coordinate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def cubeEnergy {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ):ℝ:=
    ∫ x,cubeDensity t x*(cubePosterior t q x)^2

theorem cubeEnergy_integrable {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    Integrable (fun x=>cubeDensity t x*(cubePosterior t q x)^2):=by
  have hm:=cubePosterior_growth ht hq hM hb
  simpa only [pow_two] using (hm.mul hm).integrable (by decide) ht

theorem cubeEnergy_nonneg {d:ℕ} {t:ℝ} (ht:0< t) (q:R245.HeatSpace d→ℝ):0≤ cubeEnergy t q:=
    integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)

theorem cubeEnergy_contract_lintegral {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ENNReal.ofReal (cubeEnergy t q)≤ cubeUniformEnergy q:=by
  let K:R245.HeatSpace d→R245.HeatSpace d→ℝ≥0∞:=fun x y=>
    ENNReal.ofReal (R245.heatKernel d t x y)*(ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2))
  have hK:Measurable (Function.uncurry K):=by
    unfold K Function.uncurry
    exact ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
      (((cubeUniform_measurable d).comp measurable_snd).ennreal_ofReal.mul
        (((hq.comp measurable_snd).pow_const (2:ℕ)).ennreal_ofReal))
  unfold cubeEnergy
  rw [ofReal_integral_eq_lintegral_ofReal (cubeEnergy_integrable ht hq hM hb)
    (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _))]
  calc
    _≤∫⁻ x:R245.HeatSpace d,∫⁻ y:R245.HeatSpace d,K x y:=by
      apply lintegral_mono
      intro x
      have hI:=cubePosterior_integrable_source ht x hq hM hb
      have hI2:=cubePosterior_integrable_source ht x (hq.pow_const (2:ℕ)) (sq_nonneg M)
        (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
      have H:=weightedJensen_square (cubeLaw_nonneg ht x) (cubeLaw_mass ht x) (cubeLaw_integrable ht x) hI hI2
      apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (cubeDensity_pos ht x).le)).trans
      have hF:Integrable (fun y=>R245.heatKernel d t x y*cubeUniform y*q y^2):=by
        apply (hI2.const_mul (cubeDensity t x)).congr
        exact Eventually.of_forall fun y=>by dsimp only;rw [←cubeDensity_mul_law ht x y];ring
      have he:cubeDensity t x*(∫ y,cubeLaw t x y*q y^2)=
          ∫ y,R245.heatKernel d t x y*cubeUniform y*q y^2:=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y=>by dsimp only;rw [←cubeDensity_mul_law ht x y];ring
      rw [he,ofReal_integral_eq_lintegral_ofReal hF
        (Eventually.of_forall fun y=>mul_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _)) (sq_nonneg _))]
      apply le_of_eq
      apply lintegral_congr
      intro y
      unfold K
      rw [ENNReal.ofReal_mul (mul_nonneg (R245.heatKernel_nonneg t x y) (cubeUniform_nonneg _)),
        ENNReal.ofReal_mul (R245.heatKernel_nonneg t x y),mul_assoc]
    _=∫⁻ y:R245.HeatSpace d,∫⁻ x:R245.HeatSpace d,K x y:=lintegral_lintegral_swap hK.aemeasurable
    _=_:=by
      unfold cubeUniformEnergy
      apply lintegral_congr
      intro y
      unfold K
      let E:R245.HeatSpace d→ℝ×(R245.HeatSpace d×R245.HeatSpace d):=fun x=>(t,(x,y))
      have hE:Measurable E:=measurable_const.prodMk (measurable_id.prodMk measurable_const)
      have hM':Measurable (fun x:R245.HeatSpace d=>ENNReal.ofReal (R245.heatKernel d t x y)):=by
        simpa only [E,Function.comp_def] using (R245.heatKernel_measurable.comp hE).ennreal_ofReal
      rw [lintegral_mul_const _ hM',transverse_heat_mass ht,one_mul]

end
end R248.Actual

end

/-! ## R248.ActualCubeEnergyTime -/

@[expose] public section

/-! Differentiation of the actual cube energy under the integral sign on
every positive compact time neighborhood. The derivative is dominated by
a single wider genuine Gaussian convolution of the cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeEnergy_pointwise_time_deriv {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M) (x:R245.HeatSpace d):
    HasDerivAt (fun u=>cubeDensity u x*(cubePosterior u q x)^2) (cubeEnergyTimeDerivative t q x) t:=by
  have hU:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:=R245.heatR_time_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x
  have hW:=R245.heatR_time_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hU x
  have hpos:R245.heatR t (cubeUniform (d:=d)) x≠0:=by rw [cubeDensity_heatR t ht x];exact (cubeDensity_pos ht x).ne'
  have H:HasDerivAt (fun u=>(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x)
      ((2*R245.heatR t (cubeInput q) x*R245.heatR_Dt t (cubeInput q) x*R245.heatR t cubeUniform x-
        (R245.heatR t (cubeInput q) x)^2*R245.heatR_Dt t cubeUniform x)/(R245.heatR t cubeUniform x)^2) t:=by
    convert! (hG.pow 2).div hW hpos using 1
    norm_num
  have he:∀ᶠ u in 𝓝 t,(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x=cubeDensity u x*(cubePosterior u q x)^2:=by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hp:0< u:=hu
    rw [cubeNumerator_heat hp,cubeDensity_heatR u hp x]
    dsimp only
    field_simp [(cubeDensity_pos hp x).ne'] <;> ring
  have he':(fun u=>cubeDensity u x*(cubePosterior u q x)^2)=ᶠ[𝓝 t](fun u=>(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x):=he.mono (fun _ h=>h.symm)
  have H':=H.congr_of_eventuallyEq he'
  convert! H' using 1
  unfold cubeEnergyTimeDerivative
  rw [cubeNumerator_heat ht,cubeDensity_heatR t ht x]
  dsimp only
  field_simp [(cubeDensity_pos ht x).ne'] <;> ring

theorem cubeHeatDt_uniform_dom {d:ℕ} {a b:ℝ} (ha:0< a) (hab:a≤ b):
    ∃ C:ℝ,0< C∧∀ t∈Icc a b,∀ x:R245.HeatSpace d,∀ q:R245.HeatSpace d→ℝ,
      ∀ M:ℝ,0≤ M→(∀ y,|q y|≤ M)→Measurable q→
      |R245.heatR_Dt t (cubeInput q) x|≤ C*M*cubeDensity (2*b) x:=by
  obtain ⟨C,hC,hD⟩:=R245.heatKernel_all_envelopes (d:=d) ha hab
  refine ⟨C,hC,?_⟩
  intro t ht x q M hM hb hq
  have htp:0< t:=ha.trans_le ht.1
  have hb':0<2*b:=by linarith
  have hm:Measurable (fun y=>R245.heatDtK t x y*cubeInput q y):=by
    have H:Measurable (R245.heatDtK t x):=by unfold R245.heatDtK R245.heatKernel R245.heat1 R245.radiusSq;fun_prop
    exact H.mul (cubeInput_measurable hq)
  have hM0:∀ y:R245.HeatSpace d,|R245.heatDtK t x y*cubeInput q y|≤
      C*M*(R245.heatKernel d (2*b) x y*cubeUniform y):=by
    intro y
    rw [abs_mul,cubeInput,abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
    calc
      _≤(C*R245.heatKernel d (2*b) x y)*(cubeUniform y*M):=
        mul_le_mul (hD t ht x y).2.1 (mul_le_mul_of_nonneg_left (hb y) (cubeUniform_nonneg _))
          (mul_nonneg (cubeUniform_nonneg _) (abs_nonneg _)) (mul_nonneg hC.le (R245.heatKernel_nonneg _ _ _))
      _=_:=by ring
  have hI:=R245.heatR_bounded_integrable (2*b) hb' (cubeUniform_measurable d) 1 zero_le_one
    (fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg _)];exact cubeUniform_le_one _) x
  have hJ:Integrable (fun y=>R245.heatDtK t x y*cubeInput q y):=
    (hI.const_mul (C*M)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hM0 y)
  unfold R245.heatR_Dt
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ y,‖R245.heatDtK t x y*cubeInput q y‖:=norm_integral_le_integral_norm _
    _≤∫ y,C*M*(R245.heatKernel d (2*b) x y*cubeUniform y):=
      integral_mono hJ.norm (hI.const_mul _) (fun y=>by rw [Real.norm_eq_abs];exact hM0 y)
    _=_:=by
      rw [integral_const_mul,←cubeDensity_heatR (2*b) hb' x,R245.heatR,if_neg hb'.ne']

theorem cubeEnergyTimeDerivative_dom {d:ℕ} {a b:ℝ} (ha:0< a) (hab:a≤ b):
    ∃ C:ℝ,0< C∧∀ t∈Icc a b,∀ x:R245.HeatSpace d,∀ q:R245.HeatSpace d→ℝ,
      ∀ M:ℝ,0≤ M→(∀ y,|q y|≤ M)→Measurable q→
        |cubeEnergyTimeDerivative t q x|≤ C*M^2*cubeDensity (2*b) x:=by
  obtain ⟨C,hC,hD⟩:=cubeHeatDt_uniform_dom (d:=d) ha hab
  refine ⟨3*C,by positivity,?_⟩
  intro t ht x q M hM hb hq
  have hp:=ha.trans_le ht.1
  have hP:=cubePosterior_abs_le hp x hq hM hb
  have hqD:=hD t ht x q M hM hb hq
  have hWD:=hD t ht x (fun _=>1) 1 zero_le_one (fun _=>by norm_num) measurable_const
  have hI:cubeInput (d:=d) (fun _=>1)=cubeUniform:=funext fun y=>by simp [cubeInput]
  rw [hI,mul_one] at hWD
  unfold cubeEnergyTimeDerivative
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_mul,abs_pow]
  calc
    _≤2*M*(C*M*cubeDensity (2*b) x)+M^2*(C*cubeDensity (2*b) x):=by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hqD (abs_nonneg _) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hP 2) hWD (abs_nonneg _) (sq_nonneg _))
    _=_:=by ring

theorem cubeHeatDt_measurable {d:ℕ} (t:ℝ) {f:R245.HeatSpace d→ℝ} (hf:Measurable f):
    Measurable (R245.heatR_Dt t f):=by
  have hK:Measurable (fun z:R245.HeatSpace d×R245.HeatSpace d=>R245.heatDtK t z.1 z.2):=by
    unfold R245.heatDtK R245.heatKernel R245.heat1 R245.radiusSq;fun_prop
  exact (hK.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeEnergyTimeDerivative_measurable {d:ℕ} (t:ℝ) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (cubeEnergyTimeDerivative t q):=by
  have hm:=cubePosterior_fixed_measurable t hq
  exact ((measurable_const.mul hm).mul (cubeHeatDt_measurable t (cubeInput_measurable hq))).sub
    ((hm.pow_const (2:ℕ)).mul (cubeHeatDt_measurable t (cubeUniform_measurable d)))

theorem cubeEnergy_hasDerivAt {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    HasDerivAt (fun u=>cubeEnergy u q) (∫ x,cubeEnergyTimeDerivative t q x) t:=by
  obtain ⟨C,hC,hD⟩:=cubeEnergyTimeDerivative_dom (d:=d) (a:=t/2) (b:=3*t/2) (by positivity) (by linarith)
  have hball:∀ u∈Metric.ball t (t/2),u∈Icc (t/2) (3*t/2):=by
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  obtain ⟨_,H⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u (x:R245.HeatSpace d)=>cubeDensity u x*(cubePosterior u q x)^2)
    (F':=fun u x=>cubeEnergyTimeDerivative u q x)
    (x₀:=t) (bound:=fun x=>C*M^2*cubeDensity (2*(3*t/2)) x)
    (s:=Metric.ball t (t/2)) (Metric.ball_mem_nhds t (by positivity : 0<t/2))
    (Eventually.of_forall fun u=>((cubeDensity_fixed_measurable u).mul ((cubePosterior_fixed_measurable u hq).pow_const (2:ℕ))).aestronglyMeasurable)
    (cubeEnergy_integrable ht hq hM hb)
    (cubeEnergyTimeDerivative_measurable t hq).aestronglyMeasurable
    (Eventually.of_forall fun x u hu=>by rw [Real.norm_eq_abs];exact hD u (hball u hu) x q M hM hb hq)
    ((cubeDensity_integrable (d:=d) (by positivity : 0<2*(3*t/2))).const_mul (C*M^2))
    (Eventually.of_forall fun x u hu=>cubeEnergy_pointwise_time_deriv (show 0< u from lt_of_lt_of_le (by positivity) (hball u hu).1) hq hM hb x)
  exact H

theorem cubeEnergy_dissipation_hasDerivAt {n:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    HasDerivAt (fun u=>cubeEnergy u q)
      (-2*∑ i:Fin (n+1),∫ x,cubeDensity t x*(cubePostD t q i x)^2) t:=by
  rw [←cubeEnergy_derivative_integral ht hq hM hb]
  exact cubeEnergy_hasDerivAt ht hq hM hb

end
end R248.Actual

end

/-! ## R248.ActualCubeDivBudget -/

@[expose] public section

/-! The true finite-dimensional real vector divergence inequality, derived
from the verified pairwise weighted adjoint identities and the elementary
matrix contraction. Complexification is separate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem matrix_swap_le_square {d:ℕ} (a:Fin d→Fin d→ℝ):
    ∑ i,∑ j,a i j*a j i≤∑ i,∑ j,(a i j)^2:=by
  have H:∀ i j,2*(a i j*a j i)≤(a i j)^2+(a j i)^2:=fun i j=>by nlinarith [sq_nonneg (a i j-a j i)]
  have hS:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin d) _=>
    Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin d) _=>H i j))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hS
  have hEq:(∑ i,∑ j,(a j i)^2)=(∑ i,∑ j,(a i j)^2):=Finset.sum_comm
  rw [hEq] at hS
  linarith

theorem CubeGrowth.sum {d k:ℕ} {α:Type*} (s:Finset α) (f:α→R245.HeatSpace d→ℝ)
    (h:∀ i∈s,CubeGrowth k (f i)):CubeGrowth k (fun x=>∑ i∈s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (cubeGrowth_bounded (M:=0) (f:=fun (_:R245.HeatSpace d)=>0)
      measurable_const le_rfl (fun _=>by norm_num)).mono (Nat.zero_le k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

def cubeDivergence {d:ℕ} (t:ℝ) (q:Fin d→R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
    ∑ i,R245.heatR_DK t (cubeInput (q i)) i x

def cubeDivDensity {d:ℕ} (t:ℝ) (q:Fin d→R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ≥0∞:=
    ENNReal.ofReal ((cubeDivergence t q x)^2/cubeDensity t x)

def cubeGradDensity {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ≥0∞:=
    ENNReal.ofReal (cubeDensity t x*(cubePostD t q i x)^2)

theorem cubeDivergence_weighted_eq {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M) (x:R245.HeatSpace (n+1)):
    (cubeDivergence t q x)^2/cubeDensity t x=
      cubeDensity t x*(∑ i,cubeAdjoint t (q i) i x)^2:=by
  unfold cubeDivergence
  have H:∀ i:Fin (n+1),R245.heatR_DK t (cubeInput (q i)) i x= -cubeDensity t x*cubeAdjoint t (q i) i x:=fun i=>cubeNumerator_DK_neg_adjoint ht i (hq i) hM (hb i) x
  simp_rw [H]
  rw [←Finset.mul_sum]
  field_simp [(cubeDensity_pos ht x).ne'] <;> ring

theorem cubeDivergence_weighted_integral {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M):
    ∫ x,(cubeDivergence t q x)^2/cubeDensity t x=
      (∑ i,∑ j,∫ x,cubeDensity t x*cubePostD t (q i) j x*cubePostD t (q j) i x)+
      (∑ i,∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
  let w:=cubeDensity (d:=n+1) t
  let a:=fun i:Fin (n+1)=>cubeAdjoint t (q i) i
  let b:=fun i j:Fin (n+1)=>cubePostD t (q i) j
  let c:=fun i:Fin (n+1)=>cubePosterior t (q i)
  have hA (i:Fin (n+1)):CubeGrowth 1 (a i):=cubeAdjoint_growth ht i (hq i) hM (hb i)
  have hB (i j:Fin (n+1)):CubeGrowth 0 (b i j):=cubePostD_growth ht j (hq i) hM (hb i)
  have hI (i j:Fin (n+1)):Integrable (fun x=>w x*a i x*a j x):=by
    apply (((hA i).mul (hA j)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hSI (i:Fin (n+1)):Integrable (fun x=>∑ j,w x*a i x*a j x):=
    integrable_finsetSum _ (fun j _=>hI i j)
  have hEq:∀ x:R245.HeatSpace (n+1),w x*(∑ i,a i x)^2=∑ i,∑ j,w x*a i x*a j x:=by
    intro x
    rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _;ring
  calc
    _=∫ x,w x*(∑ i,a i x)^2:=integral_congr_ae (Eventually.of_forall (cubeDivergence_weighted_eq ht q hq hM hb))
    _=∑ i,∑ j,∫ x,w x*a i x*a j x:=by
      simp_rw [hEq]
      rw [integral_finsetSum _ (fun i _=>hSI i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _=>hI i j)
    _=_:=by
      have hP:∀ i j:Fin (n+1),(∫ x,w x*a i x*a j x)=
          (∫ x,w x*b i j x*b j i x)+(if i=j then ∫ x,w x*posteriorCurvature t (x j)*c i x*c j x else 0):=
        fun i j=>cubeAdjoint_pair_identity ht i j (hq i) (hq j) hM (hb i) (hb j)
      simp_rw [hP,Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [if_pos rfl]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp [w,c];ring
      · intro j hj hji
        simp [Ne.symm hji]
      · intro hi;exact (hi (Finset.mem_univ i)).elim

theorem cubeDivergence_weighted_real_le {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M):
    ∫ x,(cubeDivergence t q x)^2/cubeDensity t x≤
      (∑ i,∑ j,∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2)+
      (∑ i,∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
  rw [cubeDivergence_weighted_integral ht q hq hM hb]
  apply add_le_add_left
  let w:=cubeDensity (d:=n+1) t
  let b:=fun i j:Fin (n+1)=>cubePostD t (q i) j
  have hB (i j:Fin (n+1)):CubeGrowth 0 (b i j):=cubePostD_growth ht j (hq i) hM (hb i)
  have hI (i j:Fin (n+1)):Integrable (fun x=>w x*b i j x*b j i x):=by
    apply (((hB i j).mul (hB j i)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hJ (i j:Fin (n+1)):Integrable (fun x=>w x*(b i j x)^2):=by
    simpa only [pow_two] using ((hB i j).mul (hB i j)).integrable (by decide) ht
  change (∑ i,∑ j,∫ x,w x*b i j x*b j i x)≤(∑ i,∑ j,∫ x,w x*(b i j x)^2)
  have hL:∀ i:Fin (n+1),(∑ j,∫ x,w x*b i j x*b j i x)=∫ x,∑ j,w x*b i j x*b j i x:=fun i=>(integral_finsetSum _ (fun j _=>hI i j)).symm
  have hR:∀ i:Fin (n+1),(∑ j,∫ x,w x*(b i j x)^2)=∫ x,∑ j,w x*(b i j x)^2:=fun i=>(integral_finsetSum _ (fun j _=>hJ i j)).symm
  -- Use the pointwise matrix estimate after moving the finite sums.
  have eL:(∑ i,∑ j,∫ x,w x*b i j x*b j i x)=∫ x,∑ i,∑ j,w x*b i j x*b j i x:=by
    simp_rw [hL]
    exact (integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))).symm
  have eR:(∑ i,∑ j,∫ x,w x*(b i j x)^2)=∫ x,∑ i,∑ j,w x*(b i j x)^2:=by
    simp_rw [hR]
    exact (integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hJ i j))).symm
  have H: (∫ x,∑ i,∑ j,w x*b i j x*b j i x)≤(∫ x,∑ i,∑ j,w x*(b i j x)^2):=by
    apply integral_mono (integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j)))
      (integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hJ i j)))
    intro x
    have e:∀ i j:Fin (n+1),w x*b i j x*b j i x=w x*(b i j x*b j i x):=fun i j=>by ring
    simp_rw [e,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (matrix_swap_le_square (fun i j=>b i j x)) (cubeDensity_pos ht x).le
  -- The preceding rewritten goal is equivalent to the displayed sum inequality.
  exact eL.trans_le (H.trans_eq eR.symm)

theorem cubeDivergence_weighted_lintegral_le {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M):
    ∫⁻ x,cubeDivDensity t q x≤
      (∑ i,∑ j,∫⁻ x,cubeGradDensity t (q i) j x)+
      (∑ i,∫⁻ x,cubeCurvatureDensity t i (q i) x):=by
  let a:=fun i:Fin (n+1)=>cubeAdjoint t (q i) i
  have hAa:CubeGrowth 1 (fun x=>∑ i,a i x):=CubeGrowth.sum _ a (fun i _=>cubeAdjoint_growth ht i (hq i) hM (hb i))
  have hDI:Integrable (fun x=>(cubeDivergence t q x)^2/cubeDensity t x):=by
    apply ((hAa.mul hAa).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp only; rw [cubeDivergence_weighted_eq ht q hq hM hb];dsimp [a];ring
  have hI (i j:Fin (n+1)):Integrable (fun x=>cubeDensity t x*(cubePostD t (q i) j x)^2):=by
    have H:=cubePostD_growth ht j (hq i) hM (hb i)
    simpa only [pow_two] using (H.mul H).integrable (by decide) ht
  have hJ (i:Fin (n+1)):Integrable (fun x=>cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=by
    have H:=cubePosterior_growth ht (hq i) hM (hb i)
    apply (((cubeCurvature_growth ht i).mul (H.mul H)).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp only;ring
  unfold cubeDivDensity cubeGradDensity cubeCurvatureDensity
  rw [←ofReal_integral_eq_lintegral_ofReal hDI (Eventually.of_forall fun x=>div_nonneg (sq_nonneg _) (cubeDensity_pos ht x).le)]
  have hEI:∀ i j:Fin (n+1),(∫⁻ x,ENNReal.ofReal (cubeDensity t x*(cubePostD t (q i) j x)^2))=
      ENNReal.ofReal (∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2):=fun i j=>
    (ofReal_integral_eq_lintegral_ofReal (hI i j) (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _))).symm
  have hEJ:∀ i:Fin (n+1),(∫⁻ x,ENNReal.ofReal (cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2))=
      ENNReal.ofReal (∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2):=fun i=>
    (ofReal_integral_eq_lintegral_ofReal (hJ i) (Eventually.of_forall fun x=>mul_nonneg (mul_nonneg (cubeDensity_pos ht x).le (posteriorCurvature_nonneg ht _)) (sq_nonneg _))).symm
  simp_rw [hEI,hEJ]
  have hNi:∀ i j:Fin (n+1),0≤ ∫ x,cubeDensity t x*(cubePostD t (q i) j x)^2:=fun i j=>
    integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)
  have hNj:∀ i:Fin (n+1),0≤ ∫ x,cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t (q i) x)^2:=fun i=>
    integral_nonneg fun x=>mul_nonneg (mul_nonneg (cubeDensity_pos ht x).le (posteriorCurvature_nonneg ht _)) (sq_nonneg _)
  simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>hNi _ j)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hNj i),←ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hNi i j)),
    ←ENNReal.ofReal_add (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hNi i j))) (Finset.sum_nonneg (fun i _=>hNj i))]
  exact ENNReal.ofReal_le_ofReal (cubeDivergence_weighted_real_le ht q hq hM hb)

end
end R248.Actual

end

/-! ## R248.ActualCubeDissipationBudget -/

@[expose] public section

/-! Integrate the actual dissipation equality over finite positive time
intervals and exhaust (0,1]. The finite total source energy is never
replaced by d separate L∞ bounds. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubePostD_joint_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubePostD p.1 q i p.2):=by
  unfold cubePostD
  exact ((cubePosterior_joint_measurable ((clippedCoord_measurable i).mul hq)).sub
    ((cubePosterior_joint_measurable (clippedCoord_measurable i)).mul (cubePosterior_joint_measurable hq))).div
      (measurable_const.mul measurable_fst)

theorem cubeGradDensity_joint_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeGradDensity p.1 q i p.2):=
  ((cubeDensity_joint_measurable d).mul ((cubePostD_joint_measurable i hq).pow_const (2:ℕ))).ennreal_ofReal

theorem cubeGrad_real_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun t=>∫ x,cubeDensity t x*(cubePostD t q i x)^2):=
  ((cubeDensity_joint_measurable d).mul ((cubePostD_joint_measurable i hq).pow_const (2:ℕ))).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeGrad_real_integrable {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    Integrable (fun x=>cubeDensity t x*(cubePostD t q i x)^2):=by
  have H:=cubePostD_growth ht i hq hM hb
  simpa only [pow_two] using (H.mul H).integrable (by decide) ht

theorem cubeGrad_real_le {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    0≤ ∫ x,cubeDensity t x*(cubePostD t q i x)^2 ∧
      (∫ x,cubeDensity t x*(cubePostD t q i x)^2)≤(M/t)^2:=by
  constructor
  · exact integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)
  · calc
      _≤∫ x:R245.HeatSpace d,cubeDensity t x*(M/t)^2:=by
        apply integral_mono (cubeGrad_real_integrable ht i hq hM hb)
          ((cubeDensity_integrable ht).mul_const _)
        intro x
        apply mul_le_mul_of_nonneg_left _ (cubeDensity_pos ht x).le
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cubePostD_abs_le ht i hq hM hb x) 2
      _=_:=by rw [integral_mul_const,cubeDensity_mass ht,one_mul]

def cubeGradTime {d:ℕ} (q:R245.HeatSpace d→ℝ) (t:ℝ):ℝ:=
    ∑ i:Fin d,∫ x,cubeDensity t x*(cubePostD t q i x)^2

theorem cubeGradTime_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (cubeGradTime q):=Finset.measurable_sum _ (fun i _=>cubeGrad_real_measurable i hq)

theorem cubeGradTime_nonneg {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    0≤ cubeGradTime q t:=Finset.sum_nonneg fun i _=>(cubeGrad_real_le ht i hq hM hb).1

theorem cubeGradTime_Ioc_integrable {d:ℕ} {a b:ℝ} (ha:0< a) (hab:a≤ b)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    IntegrableOn (cubeGradTime q) (Ioc a b):=by
  let C:ℝ:=d*(M/a)^2
  have hI:IntegrableOn (fun _=>C) (Ioc a b):=integrableOn_const (by simp [Real.volume_Ioc])
  apply hI.mono' (cubeGradTime_measurable hq).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp:0< t:=ha.trans ht.1
  rw [Real.norm_eq_abs,abs_of_nonneg (cubeGradTime_nonneg hp hq hM hb)]
  unfold cubeGradTime C
  have hB:(M/t)^2≤(M/a)^2:=pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hM ha ht.1.le) 2
  calc
    _≤∑ i:Fin d,(M/a)^2:=Finset.sum_le_sum fun i _=>((cubeGrad_real_le hp i hq hM hb).2.trans hB)
    _=_:=by simp

theorem cubeGradTime_finite_budget {n:ℕ} {a b:ℝ} (ha:0< a) (hab:a≤ b)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ∫⁻ t in Ioc a b,ENNReal.ofReal (cubeGradTime q t)≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  have hI:=cubeGradTime_Ioc_integrable ha hab hq hM hb
  have hII:IntervalIntegrable (cubeGradTime q) volume a b:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hI
  have hDeriv:∀ t∈Set.uIcc a b,HasDerivAt (fun u=>cubeEnergy u q) (-2*cubeGradTime q t) t:=by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact cubeEnergy_dissipation_hasDerivAt (ha.trans_le ht.1) hq hM hb
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hII.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at H
  have he:(∫ t in a..b,cubeGradTime q t)≤ cubeEnergy a q/2:=by
    linarith [cubeEnergy_nonneg (ha.trans_le hab) q]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact cubeGradTime_nonneg (ha.trans ht.1) hq hM hb),
    ←intervalIntegral.integral_of_le hab]
  calc
    _≤ ENNReal.ofReal (cubeEnergy a q/2):=ENNReal.ofReal_le_ofReal he
    _=(1/2:ℝ≥0∞)*ENNReal.ofReal (cubeEnergy a q):=by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (cubeEnergy_nonneg ha q),mul_comm]
      congr 1
      rw [show (2:ℝ)⁻¹=1/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _≤_:=mul_le_mul_right (cubeEnergy_contract_lintegral ha hq hM hb) _

theorem cubeGradTime_full_budget {n:ℕ}
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal (cubeGradTime q t)≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  let s:ℕ→Set ℝ:=fun j=>Ioc (1/((j:ℝ)+1)) 1
  have hs:Monotone s:=by
    intro a b hab x hx
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)) hx.1,hx.2⟩
  have he:(⋃ j,s j)=Set.Ioc (0:ℝ) 1:=by
    ext x
    simp only [s,Set.mem_iUnion,Set.mem_Ioc]
    constructor
    · intro ⟨j,h⟩
      exact ⟨lt_trans (by positivity : (0:ℝ)<1/((j:ℝ)+1)) h.1,h.2⟩
    · intro h
      obtain ⟨j,hj⟩:=exists_nat_one_div_lt h.1
      exact ⟨j,hj,h.2⟩
  rw [←he,setLIntegral_iUnion_of_directed _ hs.directed_le]
  apply iSup_le
  intro j
  exact cubeGradTime_finite_budget (by positivity : (0:ℝ)<1/((j:ℝ)+1)) (by
    exact div_le_one_of_le₀ (by linarith [(show (0:ℝ)≤(j:ℝ) from Nat.cast_nonneg j)]) (by positivity)) hq hM hb

theorem cubeGrad_full_budget {n:ℕ}
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ x,|q x|≤ M):
    ∑ i:Fin (n+1),∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,cubeGradDensity t q i x≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  rw [←lintegral_finsetSum]
  · apply le_trans _ (cubeGradTime_full_budget hq hM hb)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H:∀ i:Fin (n+1),(∫⁻ x,cubeGradDensity t q i x)=
        ENNReal.ofReal (∫ x,cubeDensity t x*(cubePostD t q i x)^2):=fun i=>
      (ofReal_integral_eq_lintegral_ofReal (cubeGrad_real_integrable ht.1 i hq hM hb)
        (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht.1 x).le (sq_nonneg _))).symm
    simp_rw [H,←ENNReal.ofReal_sum_of_nonneg (fun i _=>(cubeGrad_real_le ht.1 i hq hM hb).1)]
    exact le_rfl
  · intro i _
    exact (cubeGradDensity_joint_measurable i hq).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))

end
end R248.Actual

end

/-! ## R248.ActualCubeMiddle -/

@[expose] public section

/-! Dimension-free true square integral and logarithmic middle-time loss.
The source norm is the actual normalized cube L2 energy. No global endpoint
conclusion is an input to these statements. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem cubeDiv_full_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M):
    ∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,cubeDivDensity t q x≤
      ((1/2:ℝ≥0∞)+intervalHardyConstant)*∑ i,cubeUniformEnergy (q i):=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  let G:=fun i j:Fin (n+1)=>fun t:ℝ=>∫⁻ x,cubeGradDensity t (q i) j x
  let K:=fun i:Fin (n+1)=>fun t:ℝ=>∫⁻ x,cubeCurvatureDensity t i (q i) x
  have hG:∀ i j:Fin (n+1),Measurable (G i j):=fun i j=>(cubeGradDensity_joint_measurable j (hq i)).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  have hκ0:Measurable (fun p:ℝ×ℝ=>posteriorCurvature p.1 p.2):=by
    have hM (k:ℕ):Measurable (fun p:ℝ×ℝ=>postMoment p.1 k p.2):=by
      have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>z.2^k*rawGaussian z.1.1 z.1.2 z.2):=by unfold rawGaussian;fun_prop
      exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
    unfold posteriorCurvature postVariance postMean
    have h1:Measurable (fun p:ℝ×ℝ=>1/(2*p.1)):=by fun_prop
    have h2:Measurable (fun p:ℝ×ℝ=>4*p.1^2):=by fun_prop
    exact h1.sub ((((hM 2).div (hM 0)).sub (((hM 1).div (hM 0)).pow_const (2:ℕ))).div h2)
  have hK:∀ i:Fin (n+1),Measurable (K i):=by
    intro i
    have hκ:Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>posteriorCurvature p.1 (p.2 i)):=
      hκ0.comp (show Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>(p.1,p.2 i)) from measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have H:Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>cubeCurvatureDensity p.1 i (q i) p.2):=
      (((cubeDensity_joint_measurable _).mul hκ).mul ((cubePosterior_joint_measurable (hq i)).pow_const (2:ℕ))).ennreal_ofReal
    exact H.lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  calc
    _≤∫⁻ t,((∑ i,∑ j,G i j t)+∑ i,K i t) ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact cubeDivergence_weighted_lintegral_le ht.1 q hq hM hb
    _=(∑ i,∑ j,∫⁻ t,G i j t ∂μ)+(∑ i,∫⁻ t,K i t ∂μ):=by
      rw [lintegral_add_right _ (Finset.measurable_sum _ (fun i _=>hK i))]
      · congr 1
        · rw [lintegral_finsetSum _ (fun i _=>Finset.measurable_sum _ (fun j _=>hG i j))]
          apply Finset.sum_congr rfl
          intro i _
          exact lintegral_finsetSum _ (fun j _=>hG i j)
        · exact lintegral_finsetSum _ (fun i _=>hK i)
    _≤(∑ i,(1/2:ℝ≥0∞)*cubeUniformEnergy (q i))+(∑ i,intervalHardyConstant*cubeUniformEnergy (q i)):=by
      exact add_le_add (Finset.sum_le_sum fun i _=>cubeGrad_full_budget (hq i) hM (hb i))
        (Finset.sum_le_sum fun i _=>cubeCurvature_budget i (hq i) hM (hb i))
    _=_:=by rw [←Finset.mul_sum,←Finset.mul_sum,add_mul]

theorem lintegral_Cauchy {α:Type*} [MeasurableSpace α] (μ:Measure α)
    {f g:α→ℝ≥0∞} (hf:AEMeasurable f μ) (hg:AEMeasurable g μ):
    ∫⁻ x,f x*g x ∂μ≤
      (∫⁻ x,(f x)^2 ∂μ)^((1:ℝ)/2)*(∫⁻ x,(g x)^2 ∂μ)^((1:ℝ)/2):=by
  simpa only [Pi.mul_apply,ENNReal.rpow_two] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

theorem cubeDivergence_heat_measurable {d:ℕ} (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2):=by
  unfold cubeDivergence
  apply Finset.measurable_sum
  intro i _
  have H:Measurable (fun z:(ℝ×R245.HeatSpace d)×R245.HeatSpace d=>R245.heatDK z.1.1 i z.1.2 z.2):=by
    unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
  exact (H.mul ((cubeInput_measurable (hq i)).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeDivDensity_joint_measurable {d:ℕ} (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivDensity p.1 q p.2):=
  (((cubeDivergence_heat_measurable q hq).pow_const (2:ℕ)).div (cubeDensity_joint_measurable d)).ennreal_ofReal

theorem cubeDivergence_L1_Cauchy {n:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i)):
    (∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      (∫⁻ x,cubeDivDensity t q x)^((1:ℝ)/2):=by
  let f:=fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal (Real.sqrt (cubeDensity t x))
  let g:=fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal (|cubeDivergence t q x|/Real.sqrt (cubeDensity t x))
  let E:R245.HeatSpace (n+1)→ℝ×R245.HeatSpace (n+1):=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  have hD:Measurable (cubeDivergence t q):=by simpa only [E,Function.comp_def] using (cubeDivergence_heat_measurable q hq).comp hE
  have hfm:Measurable f:=(Real.continuous_sqrt.measurable.comp (cubeDensity_fixed_measurable t)).ennreal_ofReal
  have hgm:Measurable g:=((continuous_abs.measurable.comp hD).div (Real.continuous_sqrt.measurable.comp (cubeDensity_fixed_measurable t))).ennreal_ofReal
  have hfg:∀ x:R245.HeatSpace (n+1),f x*g x=ENNReal.ofReal |cubeDivergence t q x|:=by
    intro x
    unfold f g
    rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    have H:0< Real.sqrt (cubeDensity t x):=Real.sqrt_pos.2 (cubeDensity_pos ht x)
    field_simp [H.ne']
  have hF:∀ x:R245.HeatSpace (n+1),f x^2=ENNReal.ofReal (cubeDensity t x):=fun x=>by
    unfold f
    rw [←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (cubeDensity_pos ht x).le]
  have hG:∀ x:R245.HeatSpace (n+1),g x^2=cubeDivDensity t q x:=fun x=>by
    unfold g cubeDivDensity
    rw [←ENNReal.ofReal_pow (by positivity : 0≤ |cubeDivergence t q x|/Real.sqrt (cubeDensity t x)),div_pow,sq_abs,Real.sq_sqrt (cubeDensity_pos ht x).le]
  have H:=lintegral_Cauchy volume hfm.aemeasurable hgm.aemeasurable
  simp_rw [hfg,hF,hG,←ofReal_integral_eq_lintegral_ofReal (cubeDensity_integrable ht)
    (Eventually.of_forall fun x=> (cubeDensity_pos ht x).le),cubeDensity_mass ht,ENNReal.ofReal_one,ENNReal.one_rpow,one_mul] at H
  exact H

theorem cubeDivergence_middle_budget {n:ℕ} {a:ℝ} (ha:0< a) (ha1:a≤1)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤ M) (hb:∀ i x,|q i x|≤ M):
    ∫⁻ t in Ioc a 1,ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      (ENNReal.ofReal (Real.log (1/a)))^((1:ℝ)/2)*
        (((1/2:ℝ≥0∞)+intervalHardyConstant)*∑ i,cubeUniformEnergy (q i))^((1:ℝ)/2):=by
  let μ:Measure ℝ:=volume.restrict (Ioc a 1)
  let f:=fun t:ℝ=>ENNReal.ofReal ((Real.sqrt t)⁻¹)
  let g:=fun t:ℝ=>(∫⁻ x,cubeDivDensity t q x)^((1:ℝ)/2)
  have hfm:Measurable f:=Real.continuous_sqrt.measurable.inv.ennreal_ofReal
  have hgm:Measurable g:=((cubeDivDensity_joint_measurable q hq).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))).pow_const _
  have hF:(∫⁻ t,f t^2 ∂μ)=ENNReal.ofReal (Real.log (1/a)):=by
    have hI:IntervalIntegrable (fun t:ℝ=>t⁻¹) volume a 1:=
      (continuousOn_inv₀.mono (show Set.uIcc a 1⊆{t:ℝ|t≠0} from fun t ht=>by
        rw [Set.uIcc_of_le ha1] at ht;exact (ha.trans_le ht.1).ne')).intervalIntegrable
    have he:(∫⁻ t,f t^2 ∂μ)=∫⁻ t,ENNReal.ofReal t⁻¹ ∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold f
      rw [←ENNReal.ofReal_pow (by positivity),inv_pow,Real.sq_sqrt (ha.trans ht.1).le]
    rw [he,←ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mp hI)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact inv_nonneg.mpr (ha.trans ht.1).le),
      ←intervalIntegral.integral_of_le ha1,integral_inv_of_pos ha zero_lt_one]
  have hG:∀ t:ℝ,g t^2=∫⁻ x,cubeDivDensity t q x:=by
    intro t
    unfold g
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  calc
    _≤∫⁻ t,f t*g t ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_le_mul_right (cubeDivergence_L1_Cauchy (ha.trans ht.1) q hq) _
    _≤_:=by
      have H:=lintegral_Cauchy μ hfm.aemeasurable hgm.aemeasurable
      simp_rw [hF,hG] at H
      refine H.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
      exact (lintegral_mono_set (show Ioc a 1⊆Ioc 0 1 from fun t ht=>⟨ha.trans ht.1,ht.2⟩)).trans
        (cubeDiv_full_budget q hq hM hb)

end
end R248.Actual

end

/-! ## R248.ActualLargeHeat -/

@[expose] public section

/-! The large-time vector L1 cancellation receiver for mean-zero cube
atoms. Tested against the actual normalized vector direction, then true
Poincare plus Gaussian score Bessel (no d-dependent scalar summation). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def vectorMagnitude {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):ℝ:=
    Real.sqrt (∑ i,(f i x)^2)

def vectorDirection {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (i:Fin k) (x:α):ℝ:=
    f i x/vectorMagnitude f x

theorem vectorMagnitude_measurable {α:Type*} [MeasurableSpace α] {k:ℕ}
    (f:Fin k→α→ℝ) (hf:∀ i,Measurable (f i)):Measurable (vectorMagnitude f):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ)))

theorem vectorDirection_measurable {α:Type*} [MeasurableSpace α] {k:ℕ}
    (f:Fin k→α→ℝ) (hf:∀ i,Measurable (f i)) (i:Fin k):Measurable (vectorDirection f i):=
  (hf i).div (vectorMagnitude_measurable f hf)

theorem vectorMagnitude_nonneg {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):0≤ vectorMagnitude f x:=Real.sqrt_nonneg _

theorem vectorMagnitude_sq {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    (vectorMagnitude f x)^2=∑ i,(f i x)^2:=Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem vectorDirection_energy {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    ∑ i:Fin k,(vectorDirection f i x)^2≤1:=by
  by_cases h:vectorMagnitude f x=0
  · simp [vectorDirection,h]
  · unfold vectorDirection
    simp_rw [div_pow]
    rw [←Finset.sum_div,←vectorMagnitude_sq f x,div_self (pow_ne_zero _ h)]
    
theorem vectorDirection_abs_le {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (i:Fin k) (x:α):|vectorDirection f i x|≤1:=by
  have H:vectorDirection f i x^2≤1:=
    (Finset.single_le_sum (fun j _=>sq_nonneg (vectorDirection f j x)) (Finset.mem_univ i)).trans (vectorDirection_energy f x)
  nlinarith [sq_abs (vectorDirection f i x),abs_nonneg (vectorDirection f i x)]

theorem vectorDirection_pair {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    ∑ i:Fin k,vectorDirection f i x*f i x=vectorMagnitude f x:=by
  by_cases h:vectorMagnitude f x=0
  · simp [vectorDirection,h]
  · unfold vectorDirection
    have H:∀ i:Fin k,f i x/vectorMagnitude f x*f i x=(f i x)^2/vectorMagnitude f x:=fun i=>by ring
    simp_rw [H]
    rw [←Finset.sum_div,←vectorMagnitude_sq f x,pow_two,mul_div_cancel_right₀ _ h]

theorem vectorMagnitude_le_sum {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    vectorMagnitude f x≤∑ i:Fin k,|f i x|:=by
  have H:∑ i:Fin k,(|f i x|)^2≤(∑ i:Fin k,|f i x|)^2:=by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [pow_two] using (Finset.single_le_sum (f:=fun j:Fin k=>|f i x| * |f j x|) (fun j _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _=>abs_nonneg _)
  simpa only [vectorMagnitude_sq,sq_abs] using H

theorem real_heat_measurable {d:ℕ} (t:ℝ) {g:R245.HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (R245.heatR t g):=by
  by_cases ht:t=0
  · subst t
    have H:R245.heatR 0 g=g:=funext fun x=>by simp [R245.heatR]
    rw [H];exact hg
  · have hm:Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d t p.1 p.2):=by
      unfold R245.heatKernel R245.heat1;fun_prop
    have H:R245.heatR t g=fun x=>∫ y,R245.heatKernel d t x y*g y:=funext fun x=>by simp [R245.heatR,ht]
    rw [H]
    exact (hm.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem real_heat_DK_measurable {d:ℕ} (t:ℝ) (i:Fin d) {g:R245.HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (R245.heatR_DK t g i):=
  (((R245.heatDK_measurable i).comp (show Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>(t,p)) from measurable_const.prodMk measurable_id)).mul
    (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeInput_integrable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    Integrable (cubeInput q):=by
  apply ((cubeUniform_integrable d).const_mul M).mono' (cubeInput_measurable hq).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    unfold cubeInput
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeUniform_nonneg _),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb y) (cubeUniform_nonneg _)

theorem cubeNumerator_integrable {d:ℕ} {t:ℝ} (ht:0< t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    Integrable (R245.heatR t (cubeInput q)):=by
  rw [cubeNumerator_heat ht]
  exact (cubePosterior_growth ht hq hM hb).integrable (by decide) ht

theorem cubeHeat_vectorMagnitude_integrable {d k:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin k→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M):
    Integrable (vectorMagnitude (fun i=>R245.heatR t (cubeInput (q i)))):=by
  let b:=fun i=>R245.heatR t (cubeInput (q i))
  have hm:=vectorMagnitude_measurable b (fun i=>cubeInput_heat_measurable (hq i) t)
  have hI:∀ i:Fin k,Integrable (fun x=>|b i x|):=fun i=>(cubeNumerator_integrable ht (hq i) hM (hb i)).abs
  apply (integrable_finsetSum _ (fun i _=>hI i)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (vectorMagnitude_nonneg _ _)];exact vectorMagnitude_le_sum b x

theorem actual_cube_heat_vector_L1 {d k:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin k→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤ M) (hb:∀ i y,|q i y|≤ M)
    (hzero:∀ i:Fin k,∫ y,q i y ∂cubeProb d=0):
    ∫ x,vectorMagnitude (fun i=>R245.heatR t (cubeInput (q i))) x≤
      Real.sqrt (∑ i:Fin k,∫ y,(q i y)^2 ∂cubeProb d)*Real.sqrt (2/t):=by
  let b:=fun i:Fin k=>R245.heatR t (cubeInput (q i))
  let g:=vectorDirection b
  let G:=fun i:Fin k=>R245.heatR t (g i)
  let G1:=fun i:Fin k=>R245.heatR_DK t (g i)
  let m:=fun i:Fin k=>∫ y,G i y ∂cubeProb d
  let H:=fun i y=>G i y-m i
  have hbm:∀ i:Fin k,Measurable (b i):=fun i=>cubeInput_heat_measurable (hq i) t
  have hgm:∀ i:Fin k,Measurable (g i):=vectorDirection_measurable b hbm
  have hgb:∀ i x,|g i x|≤1:=vectorDirection_abs_le b
  have hGm:∀ i:Fin k,Measurable (G i):=fun i=>real_heat_measurable t (hgm i)
  have hGb:∀ i x,|G i x|≤1:=fun i x=>R245.heatR_bounded t ht (hgm i) 1 zero_le_one (hgb i) x
  have hG1m:∀ i j,Measurable (G1 i j):=fun i j=>real_heat_DK_measurable t j (hgm i)
  have hG1b:∀ i j x,|G1 i j x|≤ Real.sqrt (1/(2*t)):=by
    intro i j x
    have H: (G1 i j x)^2≤1/(2*t):=
      (Finset.single_le_sum (fun l _=>sq_nonneg (G1 i l x)) (Finset.mem_univ j)).trans (by
        simpa only [G1,one_pow] using actual_heat_score_bessel_bound ht x (hgm i) zero_le_one (hgb i))
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rwa [sq_abs]
  have hGder:∀ i j,CoordDeriv j (G i) (G1 i j):=fun i j x=>R245.heatR_coord_kernel_deriv t ht (hgm i) 1 zero_le_one (hgb i) x j
  have hP:∀ i:Fin k,realVariance (cubeProb d) (G i)≤4*∑ j,∫ x,(G1 i j x)^2 ∂cubeProb d:=fun i=>
    cube_poincare d (G i) (G1 i) (hGm i) (hG1m i) 1 _ zero_le_one (Real.sqrt_nonneg _) (hGb i) (hG1b i) (hGder i)
  have hMm:∀ i,|m i|≤1:=fun i=>bounded_prob_mean_abs_le (hGm i) zero_le_one (hGb i)
  have hHm:∀ i:Fin k,Measurable (H i):=fun i=>(hGm i).sub_const _
  have hHb:∀ i x,|H i x|≤2:=fun i x=>(abs_sub _ _).trans (by linarith [hGb i x,hMm i])
  have hH2:∀ i:Fin k,(∫ y,(H i y)^2 ∂cubeProb d)=realVariance (cubeProb d) (G i):=fun i=>(realVariance_centered (hGm i) zero_le_one (hGb i)).symm
  have hE:∑ i:Fin k,∫ y,(H i y)^2 ∂cubeProb d≤2/t:=by
    simp_rw [hH2]
    have hI:∀ i j,Integrable (fun x=>(G1 i j x)^2) (cubeProb d):=fun i j=>
      bounded_prob_integrable ((hG1m i j).pow_const (2:ℕ)) (sq_nonneg _)
        (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hG1b i j x) 2)
    calc
      _≤∑ i:Fin k,4*∑ j,∫ y,(G1 i j y)^2 ∂cubeProb d:=Finset.sum_le_sum fun i _=>hP i
      _=4*(∫ y,∑ i:Fin k,∑ j:Fin d,(G1 i j y)^2 ∂cubeProb d):=by
        rw [←Finset.mul_sum,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact (integral_finsetSum _ (fun j _=>hI i j)).symm
      _≤4*(∫ _y:R245.HeatSpace d,1/(2*t) ∂cubeProb d):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply integral_mono (integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))) (integrable_const _)
        intro y
        have H:=actual_heat_score_vector_bessel ht y g hgm zero_le_one (fun x=>by simpa only [one_pow] using vectorDirection_energy b x)
        simpa only [G1,one_pow] using H
      _=_:=by simp;ring
  have hI (i:Fin k):Integrable (fun x=>g i x*b i x):=by
    apply (cubeNumerator_integrable ht (hq i) hM (hb i)).norm.mono' ((hgm i).mul (hbm i)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by change ‖g i x*b i x‖≤_; rw [norm_mul,Real.norm_eq_abs (g i x)];exact mul_le_of_le_one_left (norm_nonneg _) (hgb i x)
  have hPair:(∫ x,vectorMagnitude b x)=∑ i:Fin k,∫ y,q i y*H i y ∂cubeProb d:=by
    simp_rw [←vectorDirection_pair b]
    rw [integral_finsetSum _ (fun i _=>hI i)]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x,g i x*R245.heatR t (cubeInput (q i)) x)=(∫ y,q i y*H i y ∂cubeProb d)
    rw [real_heat_reversible_pair ht (cubeInput_integrable (hq i) hM (hb i)) (cubeInput_measurable (hq i)) (hgm i) zero_le_one (hgb i)]
    have hE:(∫ y,cubeInput (q i) y*R245.heatR t (g i) y)=∫ y,q i y*G i y ∂cubeProb d:=by
      rw [cubeProb_integral_eq]
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by dsimp [cubeInput,G];ring
    rw [hE]
    have hQ:=bounded_prob_integrable (μ:=cubeProb d) ((hq i).fun_mul (hGm i)) (mul_nonneg hM zero_le_one)
      (fun x=>by rw [abs_mul];exact mul_le_mul (hb i x) (hGb i x) (abs_nonneg _) hM)
    have hqi:=bounded_prob_integrable (μ:=cubeProb d) (hq i) hM (hb i)
    unfold H
    simp_rw [mul_sub]
    rw [integral_sub hQ (hqi.mul_const _),integral_mul_const,hzero i,zero_mul,sub_zero]
  rw [hPair]
  apply (le_abs_self _).trans
  refine (finite_probability_CS q H hq hHm hM (by norm_num) hb hHb).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _)


theorem heatDK_receiver_integrable {d:ℕ} {t:ℝ} (ht:0< t) (y:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun x=>∑ i:Fin d,R245.heatDK t i x y*v i):=by
  apply integrable_finsetSum
  intro i _
  have h0:∀ x:R245.HeatSpace d,R245.heatDK t i x y= -R245.heatDK t i y x:=by
    intro x;unfold R245.heatDK
    rw [R245.heatKernel_symm t x y]
    ring
  simp_rw [h0]
  exact ((real_heat_DK_integrable ht i y).neg).mul_const _

theorem cubeDivergence_halfTime_slice {d:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤ M) (hb:∀ j y,|q j y|≤ M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ x,ENNReal.ofReal |cubeDivergence (2*t) q x|≤
      ENNReal.ofReal (Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)/t):=by
  let b:=fun i:Fin d=>R245.heatR t (cubeInput (q i))
  let F:=fun x y:R245.HeatSpace d=>∑ i:Fin d,R245.heatDK t i x y*b i y
  let E:=∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d
  have hE:0≤ E:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hB:∀ i:Fin d,Measurable (b i):=fun i=>cubeInput_heat_measurable (hq i) t
  have hb' (i:Fin d):∀ y,|b i y|≤ M:=fun y=>
    R245.heatR_bounded t ht (cubeInput_measurable (hq i)) M hM (cubeInput_abs_le hM (hb i)) y
  have hF:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry
    apply Finset.measurable_sum
    intro i _
    exact ((R245.heatDK_measurable i).comp (show Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>(t,p)) from measurable_const.prodMk measurable_id)).mul
      ((hB i).comp measurable_snd)
  have hI (i:Fin d) (x:R245.HeatSpace d):Integrable (fun y=>R245.heatDK t i x y*b i y):=by
    have hm:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht i x).norm.const_mul M).mono' (hm.mul (hB i)).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      change ‖R245.heatDK t i x y*b i y‖≤_
      rw [norm_mul,Real.norm_eq_abs (b i y)]
      exact (mul_le_mul_of_nonneg_left (hb' i y) (norm_nonneg _)).trans_eq (by ring)
  have hEq:∀ x:R245.HeatSpace d,cubeDivergence (2*t) q x=∫ y,F x y:=by
    intro x
    unfold cubeDivergence F
    rw [integral_finsetSum _ (fun i _=>hI i x)]
    apply Finset.sum_congr rfl
    intro i _
    exact (real_heat_grad_semigroup ht i (cubeInput_integrable (hq i) hM (hb i)) (cubeInput_measurable (hq i)) x).symm
  have h1:∀ x:R245.HeatSpace d,ENNReal.ofReal |cubeDivergence (2*t) q x|≤∫⁻ y,ENNReal.ofReal |F x y|:=fun x=>by
    rw [hEq,←Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _=>hI i x)).norm
        (Eventually.of_forall fun _=>norm_nonneg _)]
    simp only [Real.norm_eq_abs];exact le_rfl
  have h2:∀ y:R245.HeatSpace d,(∫⁻ x,ENNReal.ofReal |F x y|)≤ ENNReal.ofReal (vectorMagnitude b y/Real.sqrt (2*t)):=by
    intro y
    rw [←ofReal_integral_eq_lintegral_ofReal (heatDK_receiver_integrable ht y (fun i=>b i y)).abs
      (Eventually.of_forall fun _=>abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have H:=actual_heat_directional_L1 ht y (fun i=>b i y)
    refine H.trans_eq ?_
    unfold vectorMagnitude
    rw [←Finset.sum_div,Real.sqrt_div (Finset.sum_nonneg fun i _=>sq_nonneg _)]
  have hBint:=cubeHeat_vectorMagnitude_integrable ht q hq hM hb
  calc
    _≤∫⁻ x,∫⁻ y,ENNReal.ofReal |F x y|:=lintegral_mono h1
    _=∫⁻ y,∫⁻ x,ENNReal.ofReal |F x y|:=lintegral_lintegral_swap ((continuous_abs.measurable.comp hF).ennreal_ofReal).aemeasurable
    _≤∫⁻ y,ENNReal.ofReal (vectorMagnitude b y/Real.sqrt (2*t)):=lintegral_mono h2
    _=ENNReal.ofReal ((∫ y,vectorMagnitude b y)/Real.sqrt (2*t)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal (hBint.div_const _) (Eventually.of_forall fun y=>div_nonneg (vectorMagnitude_nonneg _ _) (Real.sqrt_nonneg _)),integral_div]
    _≤ ENNReal.ofReal ((Real.sqrt E*Real.sqrt (2/t))/Real.sqrt (2*t)):=ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (actual_cube_heat_vector_L1 ht q hq hM hb hzero) (Real.sqrt_nonneg _))
    _=_:=by
      congr 1
      have hS:Real.sqrt (2/t)=Real.sqrt (2*t)/t:=by
        rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
        field_simp [(Real.sqrt_pos.2 ht).ne',ht.ne']
        exact (Real.sq_sqrt ht.le).symm
      rw [hS]
      field_simp [(Real.sqrt_pos.2 (by positivity : 0<2*t)).ne',ht.ne']
      unfold E;ring

theorem cubeDivergence_large_slice {d:ℕ} {t:ℝ} (ht:0< t)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤ M) (hb:∀ j y,|q j y|≤ M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|≤ ENNReal.ofReal (2*Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)/t):=by
  have H:=cubeDivergence_halfTime_slice (by positivity : 0< t/2) q hq hM hb hzero
  rw [show 2*(t/2)=t by ring] at H
  refine H.trans_eq ?_
  congr 1;field_simp [ht.ne'] <;> ring

theorem cubeDivergence_large_budget {d:ℕ}
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤ M) (hb:∀ j y,|q j y|≤ M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ t in Ioi (1:ℝ),ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      ENNReal.ofReal (4*Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)):=by
  let E:=∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d
  let C:=2*Real.sqrt E
  have hC:0≤ C:=by dsimp [C];positivity
  have h1:∀ t:ℝ,1< t→ ENNReal.ofReal ((Real.sqrt t)⁻¹)*ENNReal.ofReal (C/t)=ENNReal.ofReal (C*t^(-(3:ℝ)/2)):=by
    intro t ht
    have hp:0< t:=zero_lt_one.trans ht
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -(3:ℝ)/2= -(1/2:ℝ)+(-1) by ring,Real.rpow_add hp,Real.rpow_neg hp.le,←Real.sqrt_eq_rpow,Real.rpow_neg_one]
    ring
  have hI:IntegrableOn (fun t:ℝ=>t^(-(3:ℝ)/2)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  calc
    _≤∫⁻ t in Ioi (1:ℝ),ENNReal.ofReal (C*t^(-(3:ℝ)/2)):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (mul_le_mul_right (cubeDivergence_large_slice (zero_lt_one.trans ht) q hq hM hb hzero) _).trans_eq (h1 t ht)
    _=ENNReal.ofReal (C*∫ t in Ioi (1:ℝ),t^(-(3:ℝ)/2)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul C)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact mul_nonneg hC (Real.rpow_nonneg (le_of_lt (zero_lt_one.trans ht)) _)),integral_const_mul]
    _=_:=by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      congr 1
      unfold C E
      norm_num;ring

end
end R248.Actual

end

/-! ## R248.ActualGaussianTail -/

@[expose] public section

/-! True one-coordinate Gaussian dilation estimates for the short-time
exterior tail. Dilation is applied only to at most two coordinates, never
to all d coordinates (which would introduce an exponential loss). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem heat1_four_ratio {t:ℝ} (ht:0< t) (x y:ℝ):
    R245.heat1 t x y=2*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  have hS:Real.sqrt (4*Real.pi*(4*t))=2*Real.sqrt (4*Real.pi*t):=by
    rw [show 4*Real.pi*(4*t)=4*(4*Real.pi*t) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hp:0<4*Real.pi*t:=by positivity
  unfold R245.heat1
  rw [hS]
  have he:Real.exp (-(y-x)^2/(4*t))=Real.exp (-3*(y-x)^2/(16*t))*Real.exp (-(y-x)^2/(4*(4*t))):=by
    rw [←Real.exp_add]
    congr 1
    field_simp [ht.ne'] <;> ring
  rw [he]
  field_simp [(Real.sqrt_pos.2 hp).ne'] <;> ring

theorem heat1_four_bound {t:ℝ} (ht:0< t) (x y:ℝ):
    R245.heat1 t x y≤2*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  rw [heat1_four_ratio ht x y]
  have H:Real.exp (-3*(y-x)^2/(16*t))≤ Real.exp (-(y-x)^2/(16*t)):=by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (y-x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) (R245.heat1_nonneg _ _ _)

theorem heat1_deriv_four_bound {t:ℝ} (ht:0< t) (x y:ℝ):
    |(y-x)/(2*t)| *R245.heat1 t x y≤
      (2/Real.sqrt t)*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  let u:=|y-x|/Real.sqrt t
  have hu:0≤ u:=by dsimp [u];positivity
  have hsq:u^2=(y-x)^2/t:=by
    dsimp [u];rw [div_pow,sq_abs,Real.sq_sqrt ht.le]
  have h1:u/2≤1+u^2/8:=by nlinarith [sq_nonneg (u-2)]
  have h2:u/2≤ Real.exp (u^2/8):=h1.trans (by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp (u^2/8))
  -- Avoid dividing by small Gaussian factors: multiply the elementary
  -- exponential inequality by its exact reciprocal.
  have h3:u*Real.exp (-u^2/8)≤2:=by
    have H:=mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u^2/8)).le
    rw [←Real.exp_add,show u^2/8+(-u^2/8)=0 by ring,Real.exp_zero] at H
    linarith
  rw [abs_div,abs_of_pos (show 0<2*t by positivity),heat1_four_ratio ht x y]
  have H:|(y-x)|/(2*t)*(2*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y)=
      (1/Real.sqrt t)*(u*Real.exp (-u^2/8))*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
    rw [hsq]
    have he:Real.exp (-(y-x)^2/t/8)*Real.exp (-(y-x)^2/(16*t))=Real.exp (-3*(y-x)^2/(16*t)):=by
      rw [←Real.exp_add]
      congr 1
      field_simp [ht.ne'] <;> ring
    -- Reassociate the two exponential factors explicitly.
    calc
      _=(|y-x|/t)*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by ring
      _=(|y-x|/t)*(Real.exp (-(y-x)^2/t/8)*Real.exp (-(y-x)^2/(16*t)))*R245.heat1 (4*t) x y:=by rw [he]
      _=_:=by
        dsimp [u]
        field_simp [(Real.sqrt_pos.2 ht).ne',ht.ne']
        ring_nf
        rw [Real.sq_sqrt ht.le]
        ring
  rw [H]
  have hB:(1/Real.sqrt t)*(u*Real.exp (-u^2/8))≤2/Real.sqrt t:=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le) (R245.heat1_nonneg _ _ _)

def heatTwoWidened {d:ℕ} (t:ℝ) (i j:Fin d) (x y:R245.HeatSpace d):ℝ:=
    ∏ k:Fin d,R245.heat1 (if k=i ∨ k=j then 4*t else t) (x k) (y k)

theorem heatTwoWidened_integrable {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d) (y:R245.HeatSpace d):
    Integrable (fun x=>heatTwoWidened t i j x y):=by
  unfold heatTwoWidened
  have H:∀ k:Fin d,Integrable (fun x=>R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k)):=by
    intro k
    have hP:0<(if k=i ∨ k=j then 4*t else t):=by split <;> positivity
    have H:(fun x:ℝ=>R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k))=R245.heat1 (if k=i ∨ k=j then 4*t else t) (y k):=funext fun x=>R245.heat1_symm _ _ _
    rw [H];exact R245.heat1_integrable _ _ hP
  exact (Integrable.fin_nat_prod H)

theorem heatTwoWidened_mass {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d) (y:R245.HeatSpace d):
    ∫ x,heatTwoWidened t i j x y=1:=by
  unfold heatTwoWidened
  have H:∀ (k:Fin d) (x:ℝ),R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k)=
    R245.heat1 (if k=i ∨ k=j then 4*t else t) (y k) x:=fun k x=>R245.heat1_symm _ _ _
  simp_rw [H]
  rw [integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_eq_one
  intro k _
  have hp:0<(if k=i ∨ k=j then 4*t else t):=by split <;> positivity
  exact R245.heat1_mass _ (y k) hp

theorem heatTwoWidened_nonneg {d:ℕ} (t:ℝ) (i j:Fin d) (x y:R245.HeatSpace d):0≤ heatTwoWidened t i j x y:=by
  unfold heatTwoWidened
  exact Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _

theorem heatDK_tail_bound {d:ℕ} {t r:ℝ} (ht:0< t) (hr:0≤ r) (i j:Fin d)
    (x y:R245.HeatSpace d) (hx:r≤|x i-y i|):
    |R245.heatDK t j x y|≤(4/Real.sqrt t)*Real.exp (-r^2/(16*t))*heatTwoWidened t i j x y:=by
  -- Separate the real derivative coordinate from the other normalized
  -- factors, then apply the one-dimensional estimates.
  let e:=Real.exp (-r^2/(16*t))
  have he:Real.exp (-(y i-x i)^2/(16*t))≤ e:=by
    unfold e
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H:=pow_le_pow_left₀ hr hx 2
    rw [sq_abs] at H
    nlinarith
  have hj:=heat1_deriv_four_bound ht (x j) (y j)
  have hE:Real.exp (-(y j-x j)^2/(16*t))≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold R245.heatDK
  rw [abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
  unfold R245.heatKernel heatTwoWidened
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [or_true,if_true]
  by_cases hij:i=j
  · subst i
    have hEq:(∏ k∈Finset.univ.erase j,R245.heat1 (if k=j ∨ k=j then 4*t else t) (x k) (y k))=
        ∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k):=by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk]
    rw [hEq]
    have hP:0≤∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k):=Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _
    have H:=mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (R245.heat1_nonneg _ _ _))) hP
    calc
      _≤((2/Real.sqrt t)*e*R245.heat1 (4*t) (x j) (y j))*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k)):=by
        convert! H using 1 <;> ring
      _≤_:=by
        have h:0≤ e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j):=mul_nonneg (mul_nonneg (Real.exp_pos _).le hP) (R245.heat1_nonneg _ _ _)
        calc
          _=(2/Real.sqrt t)*(e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j)):=by ring
          _≤(4/Real.sqrt t)*(e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j)):=by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) h
          _=_:=by ring
  · have hi: i∈Finset.univ.erase j:=Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩
    rw [←Finset.prod_erase_mul _ _ hi,←Finset.prod_erase_mul _ _ hi]
    simp only [true_or,if_true]
    have hEq:(∏ k∈(Finset.univ.erase j).erase i,R245.heat1 (if k=i ∨ k=j then 4*t else t) (x k) (y k))=
        ∏ k∈(Finset.univ.erase j).erase i,R245.heat1 t (x k) (y k):=by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk,Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
    rw [hEq]
    have hP:0≤∏ k∈(Finset.univ.erase j).erase i,R245.heat1 t (x k) (y k):=Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _
    have hI: R245.heat1 t (x i) (y i)≤2*e*R245.heat1 (4*t) (x i) (y i):=
      (heat1_four_bound ht _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (R245.heat1_nonneg _ _ _))
    have hJ:|( (y j-x j)/(2*t))| *R245.heat1 t (x j) (y j)≤(2/Real.sqrt t)*R245.heat1 (4*t) (x j) (y j):=
      hj.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R245.heat1_nonneg _ _ _) hE) (by positivity))
    have H:=mul_le_mul hI hJ (mul_nonneg (abs_nonneg _) (R245.heat1_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.exp_pos _).le) (R245.heat1_nonneg _ _ _))
    have H':=mul_le_mul_of_nonneg_left H hP
    convert! H' using 1 <;> ring

end
end R248.Actual

end
