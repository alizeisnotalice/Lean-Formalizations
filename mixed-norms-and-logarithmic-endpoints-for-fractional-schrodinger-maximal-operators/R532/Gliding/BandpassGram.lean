module
public import R532.Gliding.BandpassReal
public import R532.Gliding.JitterProbability

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff ComplexConjugate
noncomputable section

def glideCutoffDecayConstant:ℝ:=
  2*((SchwartzMap.seminorm ℂ 0 0) (glideCutoffKernel 1 (by norm_num))+
    (SchwartzMap.seminorm ℂ 2 0) (glideCutoffKernel 1 (by norm_num)))

theorem glideCutoffDecayConstant_nonneg:0≤glideCutoffDecayConstant:=by unfold glideCutoffDecayConstant;positivity

theorem glideCutoffKernel_decay {R:ℝ}(hR:0<R)(x:ℝ):
    ‖glideCutoffKernel R hR x‖≤glideCutoffDecayConstant*R/(1+|R*x|)^2:=by
  let K:=glideCutoffKernel 1 (by norm_num)
  have h0:‖K (R*x)‖≤(SchwartzMap.seminorm ℂ 0 0) K:=SchwartzMap.norm_le_seminorm ℂ K _
  have h2:|R*x| ^2*‖K (R*x)‖≤(SchwartzMap.seminorm ℂ 2 0) K:=by
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ K 2 (R*x)
  have hA:(1+|R*x|)^2≤2+2*|R*x| ^2:=by nlinarith [sq_nonneg (|R*x|-1)]
  have hC:(1+|R*x|)^2*‖K (R*x)‖≤glideCutoffDecayConstant:=by
    refine (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans ?_
    unfold glideCutoffDecayConstant
    change _≤2*((SchwartzMap.seminorm ℂ 0 0) K+(SchwartzMap.seminorm ℂ 2 0) K)
    nlinarith only [h0,h2]
  rw [glideCutoffKernel_scale hR,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0<1+|R*x|))).mpr
  calc
    _=R*((1+|R*x|)^2*‖K (R*x)‖):=by ring
    _≤R*glideCutoffDecayConstant:=mul_le_mul_of_nonneg_left hC hR.le
    _=_:=mul_comm _ _

def glideJitterLocations (h:ℝ)(Z:ℤ→ℝ)(i:ℤ):ℝ:=h*((i:ℝ)+Z i)

theorem glideJitterLocations_sep {h:ℝ}(hh:0<h)(Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval)(i j:ℤ):
    (7/8)*h*|((i-j:ℤ):ℝ)|≤ |glideJitterLocations h Z i-glideJitterLocations h Z j|:=by
  by_cases hij:i=j
  · subst j;simp
  · have hZ₁:|Z i|≤1/16:=abs_le.mpr (by have H:=hZ i;change (-1/16:ℝ)≤Z i ∧ Z i≤1/16 at H;constructor <;> linarith [H.1,H.2])
    have hZ₂:|Z j|≤1/16:=abs_le.mpr (by have H:=hZ j;change (-1/16:ℝ)≤Z j ∧ Z j≤1/16 at H;constructor <;> linarith [H.1,H.2])
    have hDiff:|((i-j:ℤ):ℝ)|≥1:=by rw [← Int.cast_abs];exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    have hTri:|((i-j:ℤ):ℝ)|≤ |((i-j:ℤ):ℝ)+(Z i-Z j)|+|Z i-Z j|:=by
      have H:=abs_sub (((i-j:ℤ):ℝ)+(Z i-Z j)) (Z i-Z j)
      rwa [add_sub_cancel_right] at H
    have hDz:|Z i-Z j|≤(1/8:ℝ):=(abs_sub _ _).trans (by linarith)
    have hLower:(7/8)*|((i-j:ℤ):ℝ)|≤ |((i-j:ℤ):ℝ)+(Z i-Z j)|:=by linarith
    unfold glideJitterLocations
    rw [show h*((i:ℝ)+Z i)-h*((j:ℝ)+Z j)=h*(((i-j:ℤ):ℝ)+(Z i-Z j)) by push_cast;ring,
        abs_mul,abs_of_pos hh]
    calc
      _=h*((7/8)*|((i-j:ℤ):ℝ)|):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hLower hh.le

def glideIntegerKernel (k:ℤ):ℝ:=(1+|(k:ℝ)|)^(-2:ℤ)

theorem glideIntegerKernel_nonneg(k:ℤ):0≤glideIntegerKernel k:=by unfold glideIntegerKernel;positivity

theorem glideIntegerKernel_summable:Summable glideIntegerKernel:=by
  apply (Real.summable_abs_int_rpow (b:=2) (by norm_num)).of_norm_bounded_eventually
  filter_upwards [show ∀ᶠ k:ℤ in cofinite,k≠0 from eventually_cofinite_ne 0] with k hk
  unfold glideIntegerKernel
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (abs_nonneg _),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,zpow_neg]
  apply inv_anti₀
  · have H:0 < |(k:ℝ)|:=abs_pos.mpr (by exact_mod_cast hk)
    positivity
  · exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _

def glideGramConstant:ℝ:=((8/7:ℝ)^2)*glideCutoffDecayConstant*(∑'k:ℤ,glideIntegerKernel k)

theorem glideGramConstant_nonneg:0≤glideGramConstant:=by
  unfold glideGramConstant
  exact mul_nonneg (mul_nonneg (sq_nonneg _) glideCutoffDecayConstant_nonneg) (tsum_nonneg glideIntegerKernel_nonneg)

theorem glideCutoffKernel_row {h R:ℝ}(hh:0<h)(hR:0<R)(hScale:1≤R*h)
    (Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval)(I:Finset ℤ)(i:ℤ):
    ∑j∈I,‖glideCutoffKernel R hR (glideJitterLocations h Z i-glideJitterLocations h Z j)‖≤glideGramConstant*R:=by
  let X:=glideJitterLocations h Z
  let C:ℝ:=((8/7:ℝ)^2)*glideCutoffDecayConstant*R
  have hC:0≤C:=mul_nonneg (mul_nonneg (sq_nonneg _) glideCutoffDecayConstant_nonneg) hR.le
  have hTerm(j:ℤ):‖glideCutoffKernel R hR (X i-X j)‖≤C*glideIntegerKernel (i-j):=by
    have hD:(7/8)*|((i-j:ℤ):ℝ)|≤ |R*(X i-X j)|:=by
      rw [abs_mul,abs_of_pos hR]
      have H:=mul_le_mul_of_nonneg_left (glideJitterLocations_sep hh Z hZ i j) hR.le
      calc
        _ ≤ (7/8)*(R*h)*|((i-j:ℤ):ℝ)|:=by gcongr;linarith
        _ = R*((7/8)*h*|((i-j:ℤ):ℝ)|):=by ring
        _ ≤ _:=H
    have hE:(7/8)*(1+|((i-j:ℤ):ℝ)|)≤1+|R*(X i-X j)|:=by linarith
    have hP:0<(7/8)*(1+|((i-j:ℤ):ℝ)|):=by positivity
    refine (glideCutoffKernel_decay hR _).trans ?_
    calc
      _ ≤ glideCutoffDecayConstant*R/((7/8)*(1+|((i-j:ℤ):ℝ)|))^2:=div_le_div_of_nonneg_left (mul_nonneg glideCutoffDecayConstant_nonneg hR.le) (sq_pos_of_pos hP) (pow_le_pow_left₀ hP.le hE _)
      _ = _:=by unfold C glideIntegerKernel;rw [zpow_neg];field_simp
  calc
    _ ≤ ∑j∈I,C*glideIntegerKernel (i-j):=Finset.sum_le_sum (fun j _=>hTerm j)
    _ = C*(∑j∈I,glideIntegerKernel (i-j)):=by rw [Finset.mul_sum]
    _ ≤ C*(∑'j:ℤ,glideIntegerKernel j):=by
      apply mul_le_mul_of_nonneg_left _ hC
      let e:ℤ→ℤ:=fun j=>i-j
      have hInj:Function.Injective e:=fun x y h=>by unfold e at h;omega
      rw [← Finset.sum_image hInj.injOn]
      exact glideIntegerKernel_summable.sum_le_tsum _ (fun j _=>glideIntegerKernel_nonneg j)
    _ = _:=by unfold glideGramConstant C;ring

def glideExponentialSum (I:Finset ℤ)(X:ℤ→ℝ)(η:ℝ):ℂ:=
  ∑i∈I,glideTranslateSymbol (X i) η

theorem glideTranslateSymbol_norm (x η:ℝ):‖glideTranslateSymbol x η‖=1:=by
  unfold glideTranslateSymbol
  rw [Complex.norm_exp];simp

theorem glideExponentialSum_norm (I:Finset ℤ)(X:ℤ→ℝ)(η:ℝ):‖glideExponentialSum I X η‖≤I.card:=by
  unfold glideExponentialSum
  exact (norm_sum_le _ _).trans_eq (by simp only [glideTranslateSymbol_norm,Finset.sum_const,nsmul_eq_mul,mul_one])

theorem glideTranslateSymbol_mul_conj (x y η:ℝ):
    glideTranslateSymbol x η*conj (glideTranslateSymbol y η)=Complex.exp ((2*Real.pi*η*(y-x):ℝ)*Complex.I):=by
  unfold glideTranslateSymbol
  rw [← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem glideGram_integral {R:ℝ}(hR:0<R)(I:Finset ℤ)(X:ℤ→ℝ):
    (↑(∫η,glideCutoff (η/R)*‖glideExponentialSum I X η‖^2):ℂ)=
      ∑i∈I,∑j∈I,glideCutoffKernel R hR (X j-X i):=by
  have hTerm(i j:ℤ):Integrable (fun η=>glideCutoffSchwartz R hR η*glideTranslateSymbol (X i) η*conj (glideTranslateSymbol (X j) η)):=by
    have hMeas(x:ℝ):Measurable (glideTranslateSymbol x):=(glideTranslateSymbol_temperate x).1.continuous.measurable
    have hB(x:ℝ):∀ᵐ η∂volume,‖glideTranslateSymbol x η‖≤1:=ae_of_all _ (fun η=>le_of_eq (glideTranslateSymbol_norm _ _))
    have hB'(x:ℝ):∀ᵐ η∂volume,‖conj (glideTranslateSymbol x η)‖≤1:=ae_of_all _ (fun η=>by rw [Complex.norm_conj,glideTranslateSymbol_norm])
    exact ((glideCutoffSchwartz R hR).integrable.mul_bdd (hMeas _).aestronglyMeasurable (hB _)).mul_bdd
      (Complex.continuous_conj.measurable.comp (hMeas _)).aestronglyMeasurable (hB' _)
  have hSum:(fun η=>glideCutoffSchwartz R hR η*glideExponentialSum I X η*conj (glideExponentialSum I X η))=
      fun η=>∑i∈I,∑j∈I,glideCutoffSchwartz R hR η*glideTranslateSymbol (X i) η*conj (glideTranslateSymbol (X j) η):=by
    funext η
    simp only [glideExponentialSum,map_sum,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hEq:(∫η,(↑(glideCutoff (η/R)*‖glideExponentialSum I X η‖^2):ℂ))=
      ∫η,glideCutoffSchwartz R hR η*glideExponentialSum I X η*conj (glideExponentialSum I X η):=by
    apply integral_congr_ae
    exact ae_of_all _ (fun η=>by dsimp only;rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,glideCutoffSchwartz_apply,glideCutoffFn,Complex.ofReal_mul,Complex.ofReal_pow])
  rw [← integral_complex_ofReal (f:=fun η=>glideCutoff (η/R)*‖glideExponentialSum I X η‖^2),hEq,hSum,
    integral_finsetSum I (fun i _=>integrable_finsetSum I (fun j _=>hTerm i j))]
  simp_rw [integral_finsetSum I (fun j _=>hTerm _ j)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  unfold glideCutoffKernel
  rw [glideInverse_integral]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by dsimp only;rw [mul_assoc,glideTranslateSymbol_mul_conj,mul_comm])

end
end R532
