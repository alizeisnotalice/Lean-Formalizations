module

public import Gap.Angular.CommonShortProjectedPrimitive
public import Gap.Angular.CommonShortTangentTimeBound
public import Gap.Angular.ShortSampleIntegral
public import Gap.Angular.CommonShortNormalBinBorel
public import Gap.Angular.CommonShortProjectedBorel

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal YauGap.Moving

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

set_option maxHeartbeats 3600000 in
/-- The full sampled primitive score, from zero heat time to any fraction.
The measure is the same central mask times the same common law and
normal sampling. Neither the number of dyadic intervals nor the
number of normal labels appears in the cost. -/
theorem common_short_projected_whole (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    {M h : ℝ} (hM : 0 ≤ M) (hh : h ∈ Ioc 0 1)
    (hAngle : ∀ β ∈ Ioc (0:ℝ) 1, mixedTime T β (RoundNormal.angularIHat n hn ρ A) W W F ≤ ENNReal.ofReal M) :
    let σ := Q.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let V t x i := commonShortProjectedPrimitive Q h t x.val (sphereBivector n x.val (ν x i))
    let b : ℝ := (1/2:ℝ)^(199/800:ℝ)
    let P : ℝ := (3/2)*C*s*h^(199/400:ℝ)
    let K : ℝ≥0∞ := ENNReal.ofReal M+
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*ENNReal.ofReal (∫x,commonRelativeStrain Q x ∂weighted ρ)
    (∫⁻ t,∫⁻ x : PhysicalSphere n,ENNReal.ofReal (F t x.val*(∑ i,r x i*‖V t x i‖^2)) ∂σ ∂logTime T) ≤
      2*ENNReal.ofReal P*K*ENNReal.ofReal ((1-b)⁻¹)^2 := by
  intro σ V b P K
  let S:=PhysicalSphere n
  let τ:=weighted ρ
  let μ:=((logTime T).prod σ).prod (Measure.count : Measure κ)
  let w:=fun q:(ℝ×S)×κ=>max 0 (F q.1.1 q.1.2.val)*r q.1.2 q.2
  let f:=fun t (x:S)=>F t x.val
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet {x : Amb n | ‖x‖ = Real.sqrt n} := isClosed_eq continuous_norm continuous_const |>.measurableSet
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hm Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let e (x:S) i:=sphereBivector n x.val (ν x i)
  have hem (i:κ):Measurable (fun x:S=>e x i):=by
    have hBv:Continuous (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=sphereBivector_continuous continuous_fst continuous_snd
    have harg:Measurable (fun x:S=>(x.val,ν x i)):=measurable_subtypeVal.prodMk (hνm i)
    have hBvm:Measurable (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=hBv.measurable
    change Measurable ((fun z:Amb n×Amb n=>sphereBivector n z.1 z.2) ∘ (fun x:S=>(x.val,ν x i)))
    exact hBvm.comp harg
  have hfm:Measurable (Function.uncurry f):=m.meas.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hrm':Measurable (fun q:S×κ=>r q.1 q.2):=measurable_from_prod_countable_left hrm
  have hw:Measurable w:=(measurable_const.max (hfm.comp measurable_fst)).mul (hrm'.comp (measurable_fst.snd.prodMk measurable_snd))
  have hw₀ (q:(ℝ×S)×κ):0≤w q:=mul_nonneg (le_max_left _ _) ((hr _).1 _)
  have hf₀ (t:ℝ) (ht:t∈Ioc 0 T) (x:S):0≤f t x:=(m.mask t ht).pos x.val x.2
  choose g hg hgE using fun j:ℕ=>common_short_projected_borel Q B.hs (T:=T) (h:=shortDyadicFraction h j) hW hWL ν hνm
  let u (j:ℕ) (q:(ℝ×S)×κ):=g j q-g (j+1) q
  have hu (j:ℕ):Measurable (u j):=(hg j).sub (hg (j+1))
  have hTime : ∀ᵐ q ∂μ,q.1.1∈Ioc 0 T:=by
    unfold μ
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst.fst)).mpr
    have hT' : ∀ᵐ q ∂(logTime T).prod σ,q.1∈Ioc 0 T:=by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
      filter_upwards [ae_time T] with t ht
      exact ae_of_all _ (fun x=>ht)
    filter_upwards [hT'] with q hq
    exact ae_of_all _ (fun i=>hq)
  have hLim : ∀ᵐ q ∂μ,Tendsto (fun N:ℕ=>∑ j∈Finset.range N,u j q) atTop (𝓝 (g 0 q)):=by
    filter_upwards [hTime] with q ht
    have hq := common_short_projected_bins_tendsto Q B.hs ht.1 hh q.1.2.2 (e q.1.2 q.2)
    have he (j:ℕ):g j q=commonShortProjectedPrimitive Q (shortDyadicFraction h j) q.1.1 q.1.2.val (e q.1.2 q.2):=
      hgE j q.1.1 ht q.1.2 q.2
    simpa only [u,he,shortDyadicFraction,pow_zero,mul_one] using hq
  have hb : 0 < b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁ : b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hK (j:ℕ) : ENNReal.ofReal ((3/2)*C*s*(shortDyadicFraction h j)^(199/400:ℝ))=
      ENNReal.ofReal P*ENNReal.ofReal ((b^2)^j):=by
    have hC:=B.hc.trans_le B.hcc
    rw [←ENNReal.ofReal_mul (by unfold P;exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) B.hs.le) (Real.rpow_nonneg hh.1.le _))]
    congr 1
    have hPow : b^2=(1/2:ℝ)^(199/400:ℝ) := by
      unfold b
      rw [←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ))]
      norm_num
    have hEq : (b^2)^j=((1/2:ℝ)^j)^(199/400:ℝ):=by
      rw [hPow,←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ)),mul_comm,
        Real.rpow_natCast_mul (by norm_num:0≤(1/2:ℝ))]
    rw [hEq]
    unfold shortDyadicFraction P
    rw [Real.mul_rpow hh.1.le (pow_nonneg (by norm_num) _)]
    ring
  choose NB hNB hNBE using fun j:ℕ=>common_short_normal_bin_borel Q B.hs (shortDyadicFraction_pos hh.1 j)
  let nB (j:ℕ) (q:(ℝ×S)×κ):=NB j (q.1.1,q.1.2.val,e q.1.2 q.2)
  let vB (j:ℕ) (q:(ℝ×S)×κ):=u j q-nB j q
  have hnB (j:ℕ):Measurable (nB j):=by
    apply measurable_from_prod_countable_left
    intro i
    exact (hNB j).comp (measurable_fst.prodMk
      ((measurable_subtypeVal.comp measurable_snd).prodMk ((hem i).comp measurable_snd)))
  have hvB (j:ℕ):Measurable (vB j):=(hu j).sub (hnB j)
  have hBin (j:ℕ):
      (∫⁻q,ENNReal.ofReal (w q*‖u j q‖^2) ∂μ)≤
        (2*ENNReal.ofReal P*K)*ENNReal.ofReal ((b^2)^j):=by
    have hj:shortDyadicFraction h j∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 j,(shortDyadicFraction_le hh.1 j).trans hh.2⟩
    let β:=shortDyadicFraction h j
    let N t (x:S) i:=∫ l in Ioc (β*t/2) (β*t),lineComplement (e x i) (normalScoreVector n τ A Q.weight l x.val)
    let V t (x:S) i:=∫ l in Ioc (β*t/2) (β*t),lineComplement (e x i) (commonTangentialHeat Q l x.val)
    have hNormal:=common_short_normal_time_bound Q B m hW hWL hLaw r ν hrm hνm hr hν hB hM hj hAngle
    have hTangent:=common_short_tangent_time_bound Q B m r ν hr hν hj
    have hNE (t:ℝ)(ht:t∈Ioc 0 T)(x:S)(i:κ):nB j ((t,x),i)=N t x i:=hNBE j t ht.1 x.val (e x i)
    have hVE (t:ℝ)(ht:t∈Ioc 0 T)(x:S)(i:κ):vB j ((t,x),i)=V t x i:=by
      unfold vB u
      rw [hgE j t ht,hgE (j+1) t ht,shortDyadicFraction_succ,common_short_projected_bin Q B.hs ht.1 hj x.2,hNE t ht]
      change N t x i+V t x i-N t x i=V t x i
      abel
    let E₀:=fun q=>(ENNReal.ofReal (w q*‖nB j q‖^2))
    let E₁:=fun q=>(ENNReal.ofReal (w q*‖vB j q‖^2))
    have hm₀:Measurable E₀:=(hw.mul ((hnB j).norm.pow_const 2)).ennreal_ofReal
    have hm₁:Measurable E₁:=(hw.mul ((hvB j).norm.pow_const 2)).ennreal_ofReal
    have hN0:(∫⁻q,E₀ q ∂μ)≤ENNReal.ofReal ((3/2)*C*s*β^(199/400:ℝ)*M):=by
      unfold E₀
      rw [short_sample_integral f r (fun q=>‖nB j q‖) hfm hrm (hnB j).norm (fun x i=>(hr x).1 i) hf₀]
      refine (lintegral_congr_ae ?_).trans_le hNormal
      filter_upwards [ae_time T] with t ht
      apply lintegral_congr
      intro x
      simp_rw [hNE t ht]
      rfl
    have hT0:(∫⁻q,E₁ q ∂μ)≤ENNReal.ofReal ((3/2)*C*s*β^(199/400:ℝ))*
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*
      ENNReal.ofReal (∫x,commonRelativeStrain Q x ∂τ):=by
      unfold E₁
      rw [short_sample_integral f r (fun q=>‖vB j q‖) hfm hrm (hvB j).norm (fun x i=>(hr x).1 i) hf₀]
      refine (lintegral_congr_ae ?_).trans_le hTangent
      filter_upwards [ae_time T] with t ht
      apply lintegral_congr
      intro x
      simp_rw [hVE t ht]
      rfl
    have hC:=B.hc.trans_le B.hcc
    have hP0:0≤(3/2)*C*s*β^(199/400:ℝ):=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) B.hs.le) (Real.rpow_nonneg hj.1.le _)
    calc
      _≤∫⁻q,2*(E₀ q+E₁ q) ∂μ:=by
        apply lintegral_mono
        intro q
        have he:u j q=nB j q+vB j q:=by unfold vB;abel
        have hs:‖u j q‖^2≤2*(‖nB j q‖^2+‖vB j q‖^2):=by
          rw [he]
          refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
          nlinarith only [sq_nonneg (‖nB j q‖-‖vB j q‖)]
        change ENNReal.ofReal (w q*‖u j q‖^2)≤2*(ENNReal.ofReal (w q*‖nB j q‖^2)+ENNReal.ofReal (w q*‖vB j q‖^2))
        rw [←ENNReal.ofReal_add (mul_nonneg (hw₀ q) (sq_nonneg _)) (mul_nonneg (hw₀ q) (sq_nonneg _))]
        calc
          _≤ENNReal.ofReal (2*(w q*‖nB j q‖^2+w q*‖vB j q‖^2)):=
            ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hs (hw₀ q)).trans_eq (by ring))
          _=_:=by rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))];norm_num
      _=2*((∫⁻q,E₀ q ∂μ)+(∫⁻q,E₁ q ∂μ)):=by
        have hm:Measurable (fun q=>(E₀ q+E₁ q)):=hm₀.add hm₁
        rw [lintegral_const_mul 2 hm,lintegral_add_left hm₀]
      _≤2*(ENNReal.ofReal ((3/2)*C*s*β^(199/400:ℝ)*M)+
           ENNReal.ofReal ((3/2)*C*s*β^(199/400:ℝ))*ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*ENNReal.ofReal (∫x,commonRelativeStrain Q x ∂τ)):=
         mul_le_mul_right (add_le_add hN0 hT0) _
      _=_:=by
        rw [ENNReal.ofReal_mul hP0]
        change 2*(ENNReal.ofReal ((3/2)*C*s*(shortDyadicFraction h j)^(199/400:ℝ))*_+ENNReal.ofReal ((3/2)*C*s*(shortDyadicFraction h j)^(199/400:ℝ))*_*_)=_
        rw [hK j]
        unfold K
        ring
  have hA:=short_dyadic_integral_limit u hu (g 0) hLim w hw hw₀ hb hb₁ hBin
  rw [short_sample_integral f r (fun q=>‖g 0 q‖) hfm hrm (hg 0).norm (fun x i=>(hr x).1 i) hf₀] at hA
  refine (show (∫⁻t,∫⁻x:S,ENNReal.ofReal (f t x*(∑i,r x i*‖V t x i‖^2)) ∂σ ∂logTime T)=
    ∫⁻t,∫⁻x:S,ENNReal.ofReal (f t x*(∑i,r x i*‖g 0 ((t,x),i)‖^2)) ∂σ ∂logTime T from ?_).trans_le hA
  apply lintegral_congr_ae
  filter_upwards [ae_time T] with t ht
  apply lintegral_congr
  intro x
  simp_rw [hgE 0 t ht,shortDyadicFraction,pow_zero,mul_one]
  rfl
end YauGap.Geometry
