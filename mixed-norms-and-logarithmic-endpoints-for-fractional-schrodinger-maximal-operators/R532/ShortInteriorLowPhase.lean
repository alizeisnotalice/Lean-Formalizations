module
public import R532.ShortInteriorComplexMultiplier

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowPhase (α t u:ℝ):ℂ:=Complex.exp ((t*u^α:ℝ)*Complex.I)

theorem shortInteriorLowPhase_smooth (α t:ℝ):ContDiffOn ℝ ∞ (shortInteriorLowPhase α t) (Ioi 0):=by
  unfold shortInteriorLowPhase
  exact Complex.contDiff_exp.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul (contDiffOn_fun_id.rpow_const_of_ne (fun u hu=>(show 0<u from hu).ne')))).mul contDiffOn_const)

theorem shortInteriorLowPhase_norm (α t u:ℝ):‖shortInteriorLowPhase α t u‖=1:=by unfold shortInteriorLowPhase;rw [Complex.norm_exp];simp [Complex.mul_re]

theorem shortInteriorLowPhase_deriv (α t:ℝ){u:ℝ}(hu:0<u):
    u*deriv (shortInteriorLowPhase α t) u=((α*t*u^α:ℝ):ℂ)*Complex.I*shortInteriorLowPhase α t u:=by
  let f:=shortInteriorLowPhase α t
  have H:=(((((hasDerivAt_id u).rpow_const (p:=α) (Or.inl hu.ne')).const_mul t).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt f _ u at H
  rw [H.deriv]
  simp only [id_eq,one_mul]
  have hE:u*u^(α-1)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_one];field_simp
  push_cast
  calc
    _=((α*t*(u*u^(α-1)):ℝ):ℂ)*Complex.I*f u:=by unfold f shortInteriorLowPhase;push_cast;ring
    _=_:=by rw [hE];unfold f;push_cast;ring

theorem shortInteriorLowPhase_deriv2 (α t:ℝ){u:ℝ}(hu:0<u):
    u^2*deriv (deriv (shortInteriorLowPhase α t)) u=
      (Complex.I*((α*(α-1)*t*u^α:ℝ):ℂ)-((α*t*u^α:ℝ):ℂ)^2)*shortInteriorLowPhase α t u:=by
  let f:=shortInteriorLowPhase α t
  let g:=fun u:ℝ=>((α*t*u^(α-1):ℝ):ℂ)*Complex.I
  have hE:deriv f=ᶠ[𝓝 u] fun u=>g u*f u:=(eventually_gt_nhds hu).mono (fun v hv=>by
    have H:=shortInteriorLowPhase_deriv α t hv
    apply (mul_left_cancel₀ (show (v:ℂ)≠0 by exact_mod_cast hv.ne'))
    rw [H]
    unfold g
    have he:v*v^(α-1)=v^α:=by rw [Real.rpow_sub hv,Real.rpow_one];field_simp
    calc
      _=((α*t*(v*v^(α-1)):ℝ):ℂ)*Complex.I*f v:=by rw [he] <;> unfold f <;> push_cast <;> ring
      _=_:=by unfold f;push_cast;ring)
  rw [hE.deriv_eq]
  have hd:HasDerivAt f (deriv f u) u:=(((shortInteriorLowPhase_smooth α t).differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hg:HasDerivAt g (((α*t*(α-1)*u^(α-2):ℝ):ℂ)*Complex.I) u:=by
    have H:=((((hasDerivAt_id u).rpow_const (p:=α-1) (Or.inl hu.ne')).const_mul (α*t)).ofReal_comp).mul_const Complex.I
    change HasDerivAt g _ u at H
    convert H using 1
    simp only [id_eq,one_mul]
    rw [show α-1-1=α-2 by ring]
    push_cast;ring
  have HD:deriv (fun u=>g u*f u) u=(((α*t*(α-1)*u^(α-2):ℝ):ℂ)*Complex.I)*f u+g u*deriv f u:=(hg.mul hd).deriv
  rw [HD,hE.eq_of_nhds]
  unfold g
  have hP:u*u^(α-1)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_one];field_simp
  have hP2:u^2*u^(α-2)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_two];field_simp
  calc
    _=(Complex.I*((α*(α-1)*t*(u^2*u^(α-2)):ℝ):ℂ)+Complex.I^2*((α*t*(u*u^(α-1)):ℝ):ℂ)^2)*f u:=by push_cast;ring
    _=_:=by rw [hP,hP2,Complex.I_sq];ring

theorem shortInteriorLowPhase_jets {α:ℝ}(hα:0<α):∃C>0,∀A>0,∀t,|t|≤A^(-α)→∀u>0,u≤2*A→
    u*‖deriv (shortInteriorLowPhase α t) u‖≤C*(u/A)^α ∧
    u^2*‖deriv (deriv (shortInteriorLowPhase α t)) u‖≤C*(u/A)^α:=by
  let C:=1+α+|α*(α-1)|+α^2*2^α
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro A hA t ht u hu huA
  let f:=shortInteriorLowPhase α t
  let a:=(u/A)^α
  have ha:0<a:=by unfold a;positivity
  have ha2:a≤2^α:=Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hA).2 (by linarith)) hα.le
  have hT:|t| *u^α≤a:=by unfold a;rw [Real.div_rpow hu.le hA.le];rw [Real.rpow_neg hA.le] at ht;exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)
  have h1:=congrArg norm (shortInteriorLowPhase_deriv α t hu)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.le,norm_mul,norm_mul,Complex.norm_I,mul_one,shortInteriorLowPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hα,abs_of_nonneg (by positivity:u^α≥0)] at h1
  have h2:=congrArg norm (shortInteriorLowPhase_deriv2 α t hu)
  rw [norm_mul,Complex.norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.le,norm_mul,shortInteriorLowPhase_norm,mul_one] at h2
  constructor
  · rw [h1]
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hT hα.le,abs_nonneg (α*(α-1)),mul_nonneg (sq_nonneg α) (Real.rpow_nonneg (by norm_num:0≤(2:ℝ)) α)]
  · rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity:u^α≥0),norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hα,abs_of_nonneg (by positivity:u^α≥0)]
    have hP:(α* |t| *u^α)^2≤α^2*(2^α*a):=by
      rw [show α* |t| *u^α=α*(|t| *u^α) by ring,mul_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity:0≤|t| *u^α) hT 2).trans (by nlinarith [mul_le_mul_of_nonneg_right ha2 ha.le])) (sq_nonneg _)
    rw [abs_mul,abs_of_pos hα]
    have hL:=mul_le_mul_of_nonneg_left hT (abs_nonneg (α*(α-1)))
    rw [abs_mul,abs_of_pos hα] at hL
    change _≤C*a
    unfold C
    rw [abs_mul,abs_of_pos hα]
    nlinarith [hL,hP]

end
end R532
