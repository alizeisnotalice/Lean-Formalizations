module
public import R532.Gliding.CubicSeparatedSum
public import R532.ActualMixedFocusWitness
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal BigOperators Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def mixedNecessityCauchy (r y x:ℝ):ℝ:=(1+((x-y)/r)^2)⁻¹

def mixedNecessityEnvelope {ι:Type*}[Fintype ι](Y:ι→ℝ)(r x:ℝ):ℝ:=
  ∑i,mixedNecessityCauchy r (Y i) x

theorem mixedNecessityCauchy_nonneg (r y x:ℝ):0≤ mixedNecessityCauchy r y x:=by
  unfold mixedNecessityCauchy
  positivity

theorem mixedNecessityCauchy_bound (r y x:ℝ):
    mixedNecessityCauchy r y x≤2*((1+|(x-y)/r|)^2)⁻¹:=by
  unfold mixedNecessityCauchy
  rw [←sq_abs ((x-y)/r)]
  let u:=|(x-y)/r|
  change (1+u^2)⁻¹≤2*((1+u)^2)⁻¹
  have hu:0≤u:=abs_nonneg _
  have hA:0<1+u^2:=by positivity
  have hB:0<(1+u)^2:=by positivity
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hA hB]
  nlinarith [sq_nonneg (u-1)]

theorem mixedNecessityEnvelope_bound {ι:Type*}[Fintype ι](Y:ι→ℝ){r:ℝ}(hr:0<r)
    (hSep : ∀ i j, i ≠ j → r ≤ |Y i - Y j|)(x:ℝ):
    0≤ mixedNecessityEnvelope Y r x ∧ mixedNecessityEnvelope Y r x≤8:=by
  classical
  constructor
  · exact Finset.sum_nonneg fun i _=>mixedNecessityCauchy_nonneg _ _ _
  unfold mixedNecessityEnvelope
  calc
    _≤∑i,2*((1+|x-Y i|/r)^2)⁻¹:=by
      apply Finset.sum_le_sum
      intro i _
      simpa [abs_div,abs_of_pos hr] using mixedNecessityCauchy_bound r (Y i) x
    _=2*∑i,((1+|x-Y i|/r)^2)⁻¹:=by rw [Finset.mul_sum]
    _≤8:=by
      have H:=cubicSeparated_square_tail (Finset.univ:Finset ι) Y hr (D:=0) (x:=x) le_rfl
        (fun i _ j _ h=>hSep i j h) (fun i _=>abs_nonneg _)
      simp only [zero_div,add_zero,div_one] at H
      linarith

theorem mixedNecessityCauchy_integral {r:ℝ}(hr:0<r)(y:ℝ):
    Integrable (mixedNecessityCauchy r y) ∧
      (∫x,mixedNecessityCauchy r y x)=r*(∫x:ℝ,(1+x^2)⁻¹):=by
  let K:=fun x:ℝ=>(1+x^2)⁻¹
  let G:=fun x:ℝ=>K (r⁻¹*x)
  have hG:Integrable G:=(integrable_comp_mul_left_iff K (inv_ne_zero hr.ne')).2 integrable_inv_one_add_sq
  have hT:MeasurePreserving (fun x:ℝ=>x+(-y)) volume volume:=measurePreserving_add_right volume (-y)
  have he:mixedNecessityCauchy r y=(fun x=>G (x+(-y))):=by
    funext x
    unfold mixedNecessityCauchy G K
    congr 3
    ring
  rw [he]
  refine ⟨hT.integrable_comp_of_integrable hG,?_⟩
  rw [integral_add_right_eq_self,show (∫x,G x)=(∫x,K (r⁻¹*x)) from rfl,Measure.integral_comp_mul_left,
    inv_inv,abs_of_pos hr,smul_eq_mul]

theorem mixedNecessityEnvelope_integral {ι:Type*}[Fintype ι](Y:ι→ℝ){r:ℝ}(hr:0<r):
    Integrable (mixedNecessityEnvelope Y r) ∧
      (∫x,mixedNecessityEnvelope Y r x)=(Fintype.card ι:ℝ)*r*(∫x:ℝ,(1+x^2)⁻¹):=by
  unfold mixedNecessityEnvelope
  have H:∀i:ι,Integrable (mixedNecessityCauchy r (Y i)):=fun i=>(mixedNecessityCauchy_integral hr (Y i)).1
  refine ⟨integrable_finsetSum _ (fun i _=>H i),?_⟩
  rw [integral_finsetSum _ (fun i _=>H i)]
  simp_rw [(mixedNecessityCauchy_integral hr _).2]
  simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem mixedNecessityEnvelope_norm {ι:Type*}[Fintype ι](Y:ι→ℝ){r M:ℝ}(hr:0<r)(hM:0<M)
    (hSep : ∀ i j, i ≠ j → r ≤ |Y i - Y j|){p:ℝ≥0∞}(hp:1≤p)
    (f:SchwartzMap ℝ ℂ)(hf:∀x,‖f x‖≤M*mixedNecessityEnvelope Y r x):
    (eLpNorm f p volume).toReal≤8*M*((Fintype.card ι:ℝ)*r*(∫x:ℝ,(1+x^2)⁻¹))^((1/p).toReal):=by
  let G:=mixedNecessityEnvelope Y r
  let V:ℝ:=(Fintype.card ι:ℝ)*r*(∫x:ℝ,(1+x^2)⁻¹)
  have hG:=mixedNecessityEnvelope_integral Y hr
  have hGB:=mixedNecessityEnvelope_bound Y hr hSep
  have hJ:0≤(∫x:ℝ,(1+x^2)⁻¹):=by apply integral_nonneg;intro x;positivity
  have hV:0≤V:=by unfold V;positivity
  have hF:∀x,‖f x‖≤8*M:=fun x=>(hf x).trans ((mul_le_mul_of_nonneg_left (hGB x).2 hM.le).trans_eq (mul_comm _ _))
  by_cases htop:p=⊤
  · rw [htop,eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    have H:=eLpNormEssSup_le_of_ae_bound (μ:=volume) (ae_of_all _ hF)
    have H':(eLpNormEssSup f volume).toReal≤8*M:=by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (by positivity))
    simpa using H'
  have hp0:p≠0:=(zero_lt_one.trans_le hp).ne'
  let P:=p.toReal
  have hP:1≤P:=by simpa [P] using ENNReal.toReal_mono htop hp
  have hP0:0<P:=by linarith
  have hPow:∀x,‖f x‖^P≤(8*M)^P*G x:=by
    intro x
    have hN:0≤‖f x‖/(8*M):=by positivity
    have hN1:‖f x‖/(8*M)≤1:=(div_le_one (by positivity)).2 (hF x)
    have hNG:‖f x‖/(8*M)≤G x:=by
      apply (div_le_iff₀ (by positivity : 0<8*M)).2
      have H:=hf x
      change ‖f x‖≤G x*(8*M)
      nlinarith [hGB x |>.1]
    have H: (‖f x‖/(8*M))^P≤G x:=(Real.rpow_le_self_of_le_one hN hN1 hP).trans hNG
    rw [Real.div_rpow (norm_nonneg _) (by positivity)] at H
    exact (div_le_iff₀ (by positivity)).mp H |>.trans_eq (mul_comm _ _)
  have hI:= (f.memLp p hp0 volume).integrable_norm_rpow hp0 htop
  have H:(∫x,‖f x‖^P)≤(8*M)^P*V:=by
    unfold V
    rw [←hG.2,←integral_const_mul]
    exact integral_mono hI (hG.1.const_mul _) hPow
  rw [toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal hp0 htop f.continuous.aestronglyMeasurable]
  change (∫x,‖f x‖^P)^P⁻¹≤8*M*V^((1/p).toReal)
  refine (Real.rpow_le_rpow (integral_nonneg (fun _=>by positivity)) H (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hV,←Real.rpow_mul (by positivity),mul_inv_cancel₀ hP0.ne',Real.rpow_one]
  congr 2
  simp [P,one_div,ENNReal.toReal_inv]

end
end R532
