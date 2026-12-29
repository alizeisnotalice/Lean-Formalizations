module
public import R532.Gliding.ShortTimeWeightTail
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

theorem short_even_integrable {f:ℝ→ℝ}(he:∀x,f (-x)=f x)(h:IntegrableOn f (Ioi 0)):Integrable f:=by
  have h' : IntegrableOn f (Iic 0):=by
    rw [← Measure.map_neg_eq_self (volume:Measure ℝ)]
    let m:MeasurableEmbedding (fun x:ℝ=> -x):=(Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def,he,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h
  rw [←integrableOn_univ,← Iic_union_Ioi (a:=0),integrableOn_union]
  exact ⟨h',h⟩

theorem shortInverseWeight_integrable {γ:ℝ}(hγ:1<γ):Integrable (shortInverseWeight γ):=by
  apply short_even_integrable (shortInverseWeight_even γ)
  obtain ⟨c,hc,hT⟩:=shortInverseWeight_tail hγ
  have hI:= (hT (Real.exp 1) le_rfl).1
  have hC:IntegrableOn (shortInverseWeight γ) (Ioc 0 (Real.exp 1)):=
    ((shortInverseWeight_continuous γ).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have HE:Ioc (0:ℝ) (Real.exp 1)∪Ioi (Real.exp 1)=Ioi 0:=by
    ext x; simp only [mem_union,mem_Ioc,mem_Ioi];constructor
    · rintro (hx|hx);exact hx.1;exact (Real.exp_pos _).trans hx
    · intro hx;by_cases hb:x≤Real.exp 1
      · exact Or.inl ⟨hx,hb⟩
      · exact Or.inr (lt_of_not_ge hb)
  rw [←HE,integrableOn_union]
  exact ⟨hC,hI⟩

def shortDifferenceEnvelope (α γ T x:ℝ):ℝ:=min 2 (T*|x|^α)*shortInverseWeight γ x

theorem shortDifferenceEnvelope_integrable {α γ T:ℝ}(hα:0<α)(hγ:1<γ)(hT:0≤T):
    Integrable (shortDifferenceEnvelope α γ T):=by
  unfold shortDifferenceEnvelope
  refine ((shortInverseWeight_integrable hγ).const_mul 2).mono' ?_ (ae_of_all _ fun x=>?_ )
  · exact ((continuous_const.min (continuous_const.mul (continuous_abs.rpow_const (fun x=>Or.inr hα.le)))).mul (shortInverseWeight_continuous γ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (le_min (by norm_num) (by positivity)) (shortInverseWeight_pos γ x).le)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (shortInverseWeight_pos γ x).le

theorem shortDifferenceEnvelope_bound {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,
      ∫x,shortDifferenceEnvelope α γ (A^(-α)) x≤C*(actualLogLevel 1 A)^(1-γ):=by
  let K:=∫x,shortInverseWeight γ x
  have hK:0≤K:=integral_nonneg (fun x=>(shortInverseWeight_pos γ x).le)
  let C₀:=1+Real.log (Real.exp 1+2)
  have hC₀:1≤C₀:=by unfold C₀;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  let C:=(2*K+4*(1/2:ℝ)^(1-γ)/(γ-1))*C₀^(γ-1)+1
  have hC:0<C:=by unfold C;positivity
  have hLim: Tendsto (fun A:ℝ=>A^(-α/2)/(Real.log A)^(1-γ)) atTop (𝓝 0):=by
    have H: Tendsto (fun A:ℝ=>(Real.log A)^(γ-1)/A^(α/2)) atTop (𝓝 0):=
      (isLittleO_log_rpow_rpow_atTop (γ-1) (s:=α/2) (by positivity)).tendsto_div_nhds_zero
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    rw [show -α/2= -(α/2) by ring,Real.rpow_neg (zero_le_one.trans hA.le),show 1-γ= -(γ-1) by ring,
      Real.rpow_neg (Real.log_pos hA).le]
    field_simp [(Real.rpow_pos_of_pos (Real.log_pos hA) (γ-1)).ne',(Real.rpow_pos_of_pos (zero_lt_one.trans hA) (α/2)).ne'] <;> ring
  have hS:∀ᶠ A:ℝ in atTop,A^(1/2:ℝ)≥Real.exp 1:=(tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop _
  obtain ⟨c,hc,hTail⟩:=shortInverseWeight_tail hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),hS,hLim.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))] with A hA hS hLim
  let R:=A^(1/2:ℝ)
  let T:=A^(-α)
  have hA₁:1<A:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hA
  have hA₀:0<A:=zero_lt_one.trans hA₁
  have hR:0<R:=Real.rpow_pos_of_pos hA₀ _
  have hT:0<T:=Real.rpow_pos_of_pos hA₀ _
  have hEnv:=shortDifferenceEnvelope_integrable hα hγ hT.le
  have hPow:T*R^α=A^(-α/2):=by unfold T R;rw [← Real.rpow_mul hA₀.le,← Real.rpow_add hA₀];congr 1;ring
  have hD:∀x,shortDifferenceEnvelope α γ T x=
    shortDifferenceEnvelope α γ T |x|:=by
    intro x
    unfold shortDifferenceEnvelope
    rw [abs_abs]
    by_cases hx:0≤x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),shortInverseWeight_even]
  have hInt:∫x,shortDifferenceEnvelope α γ T x=2*(∫x in Ioi (0:ℝ),shortDifferenceEnvelope α γ T x):=by
    calc
      _=∫x,shortDifferenceEnvelope α γ T |x|:=integral_congr_ae (ae_of_all _ hD)
      _=_:=integral_comp_abs
  have hSplit:(∫x in Ioi (0:ℝ),shortDifferenceEnvelope α γ T x)=
      (∫x in Ioc 0 R,shortDifferenceEnvelope α γ T x)+(∫x in Ioi R,shortDifferenceEnvelope α γ T x):=by
    rw [← setIntegral_union (show Disjoint (Ioc (0:ℝ) R) (Ioi R) by
      rw [Set.disjoint_left];intro x hx hy;exact not_lt_of_ge hx.2 hy)
      measurableSet_Ioi hEnv.integrableOn hEnv.integrableOn]
    have HE:Ioi (0:ℝ)=Ioc 0 R∪Ioi R:=by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro hx;by_cases h:x≤R
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (hx|hx);exact hx.1;exact hR.trans hx
    rw [HE]
  have hLow:(∫x in Ioc (0:ℝ) R,shortDifferenceEnvelope α γ T x)≤A^(-α/2)*K:=by
    calc
      _≤∫x in Ioc (0:ℝ) R,A^(-α/2)*shortInverseWeight γ x:=by
        apply integral_mono_ae hEnv.integrableOn ((shortInverseWeight_integrable hγ).const_mul _).integrableOn
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
        unfold shortDifferenceEnvelope
        apply mul_le_mul_of_nonneg_right _ (shortInverseWeight_pos γ x).le
        rw [← hPow]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_pos hx.1];exact hx.2) hα.le) hT.le)
      _=A^(-α/2)*(∫x in Ioc (0:ℝ) R,shortInverseWeight γ x):=by rw [integral_const_mul]
      _≤_:=mul_le_mul_of_nonneg_left (setIntegral_le_integral (shortInverseWeight_integrable hγ) (ae_of_all _ fun x=>(shortInverseWeight_pos γ x).le)) (by positivity)
  have hHigh:(∫x in Ioi R,shortDifferenceEnvelope α γ T x)≤2*(Real.log R)^(1-γ)/(γ-1):=by
    calc
      _≤∫x in Ioi R,2*shortInverseWeight γ x:=by
        apply integral_mono_ae hEnv.integrableOn ((shortInverseWeight_integrable hγ).const_mul 2).integrableOn
        exact ae_of_all _ (fun x=>mul_le_mul_of_nonneg_right (min_le_left _ _) (shortInverseWeight_pos γ x).le)
      _=2*(∫x in Ioi R,shortInverseWeight γ x):=by rw [integral_const_mul]
      _≤2*((Real.log R)^(1-γ)/(γ-1)):=mul_le_mul_of_nonneg_left (hTail R hS).2.2 (by norm_num)
      _=_:=by ring
  have hL:0<Real.log A:=Real.log_pos hA₁
  have hLogR:Real.log R=(1/2)*Real.log A:=Real.log_rpow hA₀ _
  have hPowR:(Real.log R)^(1-γ)=(1/2:ℝ)^(1-γ)*(Real.log A)^(1-γ):=by rw [hLogR,Real.mul_rpow (by norm_num) hL.le]
  rw [hPowR] at hHigh
  have hSmall:A^(-α/2)≤(Real.log A)^(1-γ):= (div_le_one (Real.rpow_pos_of_pos hL _)).mp hLim
  have hComp:actualLogLevel 1 A≤C₀*Real.log A:=by
    have H:= (glideLogLevel_one_bounds hA₁.le).2
    have H₁:1≤Real.log A:=by rw [← Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hA
    have HH:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    unfold C₀;nlinarith only [H,mul_le_mul_of_nonneg_left H₁ HH]
  have hRate:(Real.log A)^(1-γ)≤C₀^(γ-1)*(actualLogLevel 1 A)^(1-γ):=by
    have HH:actualLogLevel 1 A/C₀≤Real.log A:=(div_le_iff₀ (zero_lt_one.trans_le hC₀)).mpr (by linarith only [hComp])
    have H:=Real.rpow_le_rpow_of_nonpos (div_pos (actualLogLevel_pos 1 A) (zero_lt_one.trans_le hC₀)) HH (show 1-γ≤0 by linarith)
    rw [Real.div_rpow (actualLogLevel_pos 1 A).le (zero_le_one.trans hC₀),div_eq_mul_inv,← Real.rpow_neg (zero_le_one.trans hC₀),show -(1-γ)=γ-1 by ring,mul_comm] at H
    exact H
  change (∫x,shortDifferenceEnvelope α γ T x)≤_
  rw [hInt,hSplit]
  have hSum:2*((∫x in Ioc 0 R,shortDifferenceEnvelope α γ T x)+(∫x in Ioi R,shortDifferenceEnvelope α γ T x))≤
      (2*K+4*(1/2:ℝ)^(1-γ)/(γ-1))*(Real.log A)^(1-γ):=by
    have HS:=mul_le_mul_of_nonneg_right hSmall hK
    calc
      _≤2*(Real.log A^(1-γ)*K+(2*(1/2:ℝ)^(1-γ)*Real.log A^(1-γ))/(γ-1)):=by
        have H1:=hLow.trans HS
        have H2:(∫x in Ioi R,shortDifferenceEnvelope α γ T x)≤(2*(1/2:ℝ)^(1-γ)*Real.log A^(1-γ))/(γ-1):=hHigh.trans_eq (by ring)
        exact mul_le_mul_of_nonneg_left (add_le_add H1 H2) (by norm_num)
      _=_:=by ring
  refine hSum.trans ?_
  unfold C
  have hCoeff:0≤2*K+4*(1/2:ℝ)^(1-γ)/(γ-1):=by positivity
  have HH:=mul_le_mul_of_nonneg_left hRate hCoeff
  nlinarith only [HH,Real.rpow_nonneg (actualLogLevel_pos 1 A).le (1-γ)]

end
end R532
