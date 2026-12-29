module
public import R532.ShortInteriorRatesUpper
public import R532.ShortInteriorLower


@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortDifferencePositiveMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆ t:{t:ℝ//0<t ∧ t≤T},ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

def shortInteriorPositiveMaxNorm (α T q:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻x,(shortDifferencePositiveMaximal α T f x)^q)^(1/q)

theorem shortInteriorPositiveMaxNorm_le {α T q:ℝ}(hq:0<q)(f:GlideSchwartz):
    shortInteriorPositiveMaxNorm α T q f≤ shortInteriorMaxNorm α T q f:=by
  have H:∀x,shortDifferencePositiveMaximal α T f x≤ shortDifferenceMaximal α T f x:=by
    intro x;unfold shortDifferencePositiveMaximal shortDifferenceMaximal;apply iSup_le;intro t
    exact le_iSup (fun u:{t:ℝ//|t|≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val f x‖) ⟨t.val,by rw [abs_of_pos t.property.1];exact t.property.2⟩
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x=>ENNReal.rpow_le_rpow (H x) hq.le) (by positivity)

theorem shortInteriorPositiveMaxNorm_lower {α T t q a L:ℝ}(hq:0<q)(ha:0≤a)(hL:0≤L)
    (ht:0<t)(htT:t≤T)(f:GlideSchwartz)(h:∀x∈Icc (-a) a,L≤‖shortDifferenceObserve α t f x‖):
    ENNReal.ofReal (L*(2*a)^(1/q))≤ shortInteriorPositiveMaxNorm α T q f :=by
  have hM:∀x∈Icc (-a) a,ENNReal.ofReal L≤ shortDifferencePositiveMaximal α T f x:=by
    intro x hx
    exact (ENNReal.ofReal_le_ofReal (h x hx)).trans (le_iSup (fun u:{u:ℝ // 0<u∧u≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val f x‖) ⟨t,ht,htT⟩)
  have H: (ENNReal.ofReal L)^q*ENNReal.ofReal (2*a)≤∫⁻x,shortDifferencePositiveMaximal α T f x ^ q:=by
    calc
      _=(∫⁻x in Icc (-a) a,(ENNReal.ofReal L)^q):=by rw [setLIntegral_const,Real.volume_Icc]; ring_nf
      _≤∫⁻x in Icc (-a) a,shortDifferencePositiveMaximal α T f x ^ q:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
        exact ENNReal.rpow_le_rpow (hM x hx) hq.le
      _≤_:=lintegral_mono' Measure.restrict_le_self le_rfl
  have hE:=ENNReal.rpow_le_rpow H (by positivity:0≤1/q)
  unfold shortInteriorPositiveMaxNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,
    show q*(1/q)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity:0≤2*a) (by positivity:0≤1/q),
    ←ENNReal.ofReal_mul hL] at hE
  exact hE

theorem shortInterior_lower_general_positive {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀A≥1,∀t T:ℝ,0<t→t≤(1/4)*A^(-α)→t≤T→
      ∃f:GlideSchwartz, f≠0 ∧
      ENNReal.ofReal (c*t*A^α*A^(1/p-1/q-s)*(actualLogLevel 1 A)^(-γ)*
        ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤ shortInteriorPositiveMaxNorm α T q f:=by
  let K:=‖(𝓕⁻ (shortInteriorBump 1 (by norm_num))).toLp (ENNReal.ofReal p)‖
  let b:ℝ:=4^(-|s|)*4^(-|γ|)*2^(-α)/(16*Real.pi)
  let c:=b*(1/4:ℝ)^(1/q)/(K+1)
  have hK:0≤K:=by unfold K; rw [SchwartzMap.norm_toLp]; exact ENNReal.toReal_nonneg
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro A hA t T ht htA htT
  have hA0:0<A:=by linarith
  let f:=shortInteriorTest s γ A hA0
  refine ⟨f,shortInteriorTest_nonzero hA0 s γ,?_⟩
  let L:=b*t*A^α*A^(1-s)*(actualLogLevel 1 A)^(-γ)
  have hL:0≤L:=by unfold L;positivity [actualLogLevel_pos 1 A]
  have H:=shortInteriorPositiveMaxNorm_lower hq (a:=1/(8*A)) (by positivity) hL
    ht htT f (fun x hx=>shortInteriorTest_point_lower hα hα1 hA ht.le htA (abs_le.mpr hx) s γ)
  refine (ENNReal.ofReal_le_ofReal ?_).trans H
  have hN:‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖=A^(1-1/p)*K:=shortInteriorTest_norm hA0 hp s γ
  rw [hN]
  have hPow:A^(1/p-1/q-s)*A^(1-1/p)=A^(1-s)*A^(-1/q):=by
    rw [←Real.rpow_add hA0,←Real.rpow_add hA0]
    congr 1;ring
  have hR:(2*(1/(8*A)))^(1/q)=(1/4:ℝ)^(1/q)*A^(-1/q):=by
    rw [show 2*(1/(8*A))=(1/4:ℝ)/A by field_simp <;> ring,
      Real.div_rpow (by norm_num) hA0.le,show -1/q=-(1/q) by ring,Real.rpow_neg hA0.le,div_eq_mul_inv]
  rw [hR]
  unfold c L
  calc
    _=(b*(1/4:ℝ)^(1/q)*(K/(K+1)))*t*A^α*(A^(1/p-1/q-s)*A^(1-1/p))*(actualLogLevel 1 A)^(-γ):=by ring
    _≤(b*(1/4:ℝ)^(1/q))*t*A^α*(A^(1-s)*A^(-1/q))*(actualLogLevel 1 A)^(-γ):=by
      rw [hPow]
      have hRatio:K/(K+1)≤1:=(div_le_one (by linarith:0<K+1)).mpr (by linarith)
      have hC:0≤b*(1/4:ℝ)^(1/q):=by positivity
      have hM:b*(1/4:ℝ)^(1/q)*(K/(K+1))≤b*(1/4:ℝ)^(1/q):=
        (mul_le_mul_of_nonneg_left hRatio hC).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM ht.le) (by positivity)) (by positivity)) (by positivity [actualLogLevel_pos 1 A])
    _=_:=by ring

theorem shortInterior_lower_annular_positive {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀A≥1,∃f:GlideSchwartz,f≠0 ∧ ENNReal.ofReal (c*A^(1/p-1/q-s)*(actualLogLevel 1 A)^(-γ)*
      ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤ shortInteriorPositiveMaxNorm α (A^(-α)) q f:=by
  obtain ⟨c,hc,h⟩:=shortInterior_lower_general_positive hα hα1 hp hq s γ
  refine ⟨c/4,by positivity,?_⟩
  intro A hA
  have hA0:0<A:=by linarith
  obtain ⟨f,hf,H⟩:=h A hA ((1/4)*A^(-α)) (A^(-α)) (by positivity) le_rfl
    (by nlinarith [Real.rpow_pos_of_pos hA0 (-α)])
  refine ⟨f,hf,?_⟩
  convert H using 2
  rw [Real.rpow_neg hA0.le]
  field_simp [Real.rpow_pos_of_pos hA0 α |>.ne']
  <;> ring

theorem shortInterior_lower_linear_positive {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀T∈Ioc (0:ℝ) (1/2),∃f:GlideSchwartz,f≠0 ∧ ENNReal.ofReal (c*T*
      ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤ shortInteriorPositiveMaxNorm α T q f:=by
  obtain ⟨c,hc,h⟩:=shortInterior_lower_general_positive hα hα1 hp hq s γ
  refine ⟨c/2*(actualLogLevel 1 1)^(-γ),by positivity [actualLogLevel_pos 1 1],?_⟩
  intro T hT
  obtain ⟨f,hf,H⟩:=h 1 le_rfl (T/2) T (by positivity [hT.1]) (by rw [Real.one_rpow];linarith [hT.2]) (by linarith [hT.1])
  refine ⟨f,hf,?_⟩
  simp only [Real.one_rpow,mul_one] at H
  convert H using 2
  ring

end
end R532
