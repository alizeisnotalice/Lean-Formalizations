module
public import R532.ShortInteriorPositiveLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLpNorm_toLp {p:ℝ}(hp:0<p)(f:GlideSchwartz):
    shortInteriorLpNorm p f=ENNReal.ofReal ‖f.toLp (ENNReal.ofReal p)‖:=by
  have H:=f.memLp (ENNReal.ofReal p) (by simp [hp]) volume
  rw [SchwartzMap.norm_toLp,ENNReal.ofReal_toReal H.eLpNorm_lt_top.ne]
  unfold shortInteriorLpNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]

theorem shortInteriorRateScale {α T:ℝ}(hα:0<α)(hT:0<T)(hT1:T≤1):
    1≤T^(-1/α) ∧ (T^(-1/α))^(-α)=T:=by
  constructor
  · rw [show -1/α=-(1/α) by ring,Real.rpow_neg hT.le,one_le_inv₀ (Real.rpow_pos_of_pos hT _)];exact Real.rpow_le_one hT.le hT1 (by positivity)
  · rw [←Real.rpow_mul hT.le,show (-1/α)*(-α)=1 by field_simp,Real.rpow_one]

def shortInteriorExactRate (α p q s γ T:ℝ):ℝ:=
    if s<1/p-1/q+α then (T^(-1/α))^(1/p-1/q-s)*shortInteriorLog (T^(-1/α))^(-γ)
    else if s=1/p-1/q+α then T*max 1 (shortInteriorLog (T^(-1/α))^(-γ)) else T

theorem shortInterior_rates_comparison {α p q s γ:ℝ}(hα:0<α):
    ∃C>0,∀T∈Ioc (0:ℝ) (1/2),
      shortInteriorExactRate α p q s γ T≤T*shortInteriorLowBudget (α+1/p-1/q-s) γ (T^(-1/α)) ∧
      T*shortInteriorLowBudget (α+1/p-1/q-s) γ (T^(-1/α))≤C*shortInteriorExactRate α p q s γ T:=by
  let D:=1/p-1/q
  let e:=α+1/p-1/q-s
  rcases lt_trichotomy s (D+α) with hs|hs|hs
  · have he:0<e:=by unfold e D at *;linarith
    obtain ⟨B,hB,hb⟩:=shortInteriorLowBudget_growth he γ
    refine ⟨B,hB,?_⟩
    intro T hT
    let A:=T^(-1/α)
    have hA:=shortInteriorRateScale hα hT.1 (hT.2.trans (by norm_num))
    have hA0:0<A:=by linarith [hA.1]
    have heq:T*shortInteriorLowPower e γ A=A^(D-s)*shortInteriorLog A^(-γ):=by
      rw [←hA.2];unfold shortInteriorLowPower e;rw [←mul_assoc,←Real.rpow_add hA0];congr 2;unfold D;ring
    unfold shortInteriorExactRate
    rw [if_pos hs]
    change A^(D-s)*shortInteriorLog A^(-γ)≤T*shortInteriorLowBudget e γ A ∧ T*shortInteriorLowBudget e γ A≤B*(A^(D-s)*shortInteriorLog A^(-γ))
    rw [←heq]
    exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hT.1.le,(mul_le_mul_of_nonneg_left (hb A hA.1) hT.1.le).trans_eq (by ring)⟩
  · refine ⟨1,by norm_num,?_⟩
    intro T hT
    have he:e=0:=by unfold e D at *;linarith
    unfold shortInteriorExactRate
    rw [if_neg (not_lt_of_ge hs.ge),if_pos hs]
    change _≤T*shortInteriorLowBudget e γ _ ∧ T*shortInteriorLowBudget e γ _≤_
    rw [he,shortInteriorLowBudget_critical,one_mul]
    exact ⟨le_rfl,le_rfl⟩
  · have he:e<0:=by unfold e D at *;linarith
    obtain ⟨B,hB,hb⟩:=shortInteriorLowBudget_decay he γ
    refine ⟨B,hB,?_⟩
    intro T hT
    let A:=T^(-1/α)
    have hA:=shortInteriorRateScale hα hT.1 (hT.2.trans (by norm_num))
    unfold shortInteriorExactRate
    rw [if_neg (not_lt_of_ge hs.le),if_neg hs.ne']
    change T≤T*shortInteriorLowBudget e γ A ∧ T*shortInteriorLowBudget e γ A≤B*T
    exact ⟨le_mul_of_one_le_right hT.1.le (le_max_left _ _),(mul_le_mul_of_nonneg_left (hb A hA.1) hT.1.le).trans_eq (mul_comm _ _)⟩

theorem shortInterior_rates_lower_positive {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀T∈Ioc (0:ℝ) (1/2),∃f:GlideSchwartz,f≠0 ∧
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)*shortInteriorLpNorm p (shortWeightedInput s γ f)≤ shortInteriorPositiveMaxNorm α T q f:=by
  obtain ⟨c,hc,hAnn⟩:=shortInterior_lower_annular_positive hα hα1 hp hq s γ
  obtain ⟨b,hb,hLin⟩:=shortInterior_lower_linear_positive hα hα1 hp hq s γ
  obtain ⟨B,hB,hComp⟩:=shortInterior_rates_comparison (p:=p) (q:=q) (s:=s) (γ:=γ) hα
  let a:=min c b
  have ha:0<a:=lt_min hc hb
  refine ⟨a,ha,?_⟩
  intro T hT
  let A:=T^(-1/α)
  have hA:=shortInteriorRateScale hα hT.1 (hT.2.trans (by norm_num))
  have hA0:0<A:=by linarith [hA.1]
  have hR:= (hComp T hT).1
  have hId:T*shortInteriorLowBudget (α+1/p-1/q-s) γ A=max T (A^(1/p-1/q-s)*shortInteriorLog A^(-γ)):=by
    rw [←hA.2,show α+1/p-1/q-s=α+(1/p-1/q)-s by ring,shortInteriorRate_identity hA0 α (1/p-1/q) s γ]
  rw [hId] at hR
  have hRate:0≤ shortInteriorExactRate α p q s γ T:=by
    have hA0':0<T^(-1/α):=hA0
    unfold shortInteriorExactRate
    split_ifs <;> positivity [shortInteriorLog_pos (T^(-1/α)),hT.1,hA0']
  rcases le_total T (A^(1/p-1/q-s)*shortInteriorLog A^(-γ)) with h|h
  · obtain ⟨f,hf,H⟩:=hAnn A hA.1
    rw [hA.2] at H
    rw [max_eq_right h] at hR
    refine ⟨f,hf,?_⟩
    rw [shortInteriorLpNorm_toLp hp,←ENNReal.ofReal_mul (mul_nonneg ha.le hRate)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    have hN:0≤ ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖:=by rw [SchwartzMap.norm_toLp];exact ENNReal.toReal_nonneg
    rw [mul_assoc c]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _) hR hRate hc.le) hN
  · obtain ⟨f,hf,H⟩:=hLin T hT
    rw [max_eq_left h] at hR
    refine ⟨f,hf,?_⟩
    rw [shortInteriorLpNorm_toLp hp,←ENNReal.ofReal_mul (mul_nonneg ha.le hRate)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    have hN:0≤ ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖:=by rw [SchwartzMap.norm_toLp];exact ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) hR hRate hb.le) hN

theorem shortInterior_rates_exact {α p q s s₀ γ:ℝ}(hα:0<α)(hα1:α≤1)(hp:1<p)(hpq:p≤q)
    (hs:0<s-s₀∨s=s₀∧0≤γ)(hUnit:ShortInteriorUnitBound α s₀ p q)(hUnitW:ShortInteriorUnitWeighted α s γ p q):
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      (∀f:GlideSchwartz,shortInteriorMaxNorm α T q f≤ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T)*shortInteriorLpNorm p (shortWeightedInput s γ f)) ∧
      ∃f:GlideSchwartz,f≠0 ∧ ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)*shortInteriorLpNorm p (shortWeightedInput s γ f)≤ shortInteriorPositiveMaxNorm α T q f:=by
  obtain ⟨c,hc,hLower⟩:=shortInterior_rates_lower_positive hα hα1 (by linarith:0<p) (by linarith:0<q) s γ
  obtain ⟨C,hC,hUpper⟩:=shortInterior_rates_upper hα hp hpq hs hUnit hUnitW
  obtain ⟨B,hB,hComp⟩:=shortInterior_rates_comparison (p:=p) (q:=q) (s:=s) (γ:=γ) hα
  refine ⟨c,C*B,hc,by positivity,?_⟩
  intro T hT
  refine ⟨?_,hLower T hT⟩
  intro f
  let A:=T^(-1/α)
  have hA:=shortInteriorRateScale hα hT.1 (hT.2.trans (by norm_num))
  have H:=hUpper A hA.1 f
  rw [hA.2] at H
  refine H.trans ?_
  apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
  change C*T*shortInteriorLowBudget (α+1/p-1/q-s) γ A≤C*B*shortInteriorExactRate α p q s γ T
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hComp T hT).2 hC.le

end
end R532
