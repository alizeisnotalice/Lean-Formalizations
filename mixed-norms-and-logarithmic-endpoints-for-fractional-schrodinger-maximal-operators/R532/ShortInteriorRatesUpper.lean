module
public import R532.ShortInteriorRatesScalar

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortDifferenceObserve_add (α t:ℝ)(f g:GlideSchwartz)(x:ℝ):
    shortDifferenceObserve α t (f+g) x=shortDifferenceObserve α t f x+shortDifferenceObserve α t g x:=by
  simp_rw [shortDifferenceObserve_integral]
  rw [FourierTransform.fourier_add]
  let P:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)
  let F:=fun η:ℝ=>P η*((glidePhase α t η-1)*(𝓕 f) η)
  let G:=fun η:ℝ=>P η*((glidePhase α t η-1)*(𝓕 g) η)
  have hP:Measurable (fun η=>P η*(glidePhase α t η-1)):=by unfold P glidePhase;fun_prop
  have hN:∀η,‖P η*(glidePhase α t η-1)‖≤2:=by
    intro η
    have H:‖P η‖=1:=by unfold P;rw [Complex.norm_exp];simp [Complex.mul_re]
    rw [norm_mul,H,one_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [glidePhase_norm,norm_one];norm_num)
  have hInt (h:GlideSchwartz):Integrable (fun η:ℝ=>P η*((glidePhase α t η-1)*(𝓕 h) η)):=by
    have H:Integrable (fun η:ℝ=>(P η*(glidePhase α t η-1))*(𝓕 h) η):=(𝓕 h).integrable.bdd_mul hP.aestronglyMeasurable (ae_of_all _ hN)
    convert H using 1;ext η;ring
  have hEq:(fun η:ℝ=>P η*((glidePhase α t η-1)*(𝓕 f+𝓕 g) η))=F+G:=by
    funext η;unfold F G;change _=_;rw [add_apply];simp only [Pi.add_apply];ring
  change (∫η,P η*((glidePhase α t η-1)*(𝓕 f+𝓕 g) η))=(∫η,F η)+(∫η,G η)
  rw [hEq]
  exact integral_add' (hInt f) (hInt g)

theorem shortInteriorMaxNorm_add {α T q:ℝ}(hq:1≤q)(f g:GlideSchwartz):
    shortInteriorMaxNorm α T q (f+g)≤ shortInteriorMaxNorm α T q f+shortInteriorMaxNorm α T q g:=by
  have hPoint:∀x,shortDifferenceMaximal α T (f+g) x≤ shortDifferenceMaximal α T f x+shortDifferenceMaximal α T g x:=by
    intro x;unfold shortDifferenceMaximal
    apply iSup_le;intro t
    rw [shortDifferenceObserve_add]
    simp only [ofReal_norm]
    exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun t:{t:ℝ//|t|≤T}=>‖shortDifferenceObserve α t.val f x‖ₑ) t) (le_iSup (fun t:{t:ℝ//|t|≤T}=>‖shortDifferenceObserve α t.val g x‖ₑ) t))
  unfold shortInteriorMaxNorm
  exact (ENNReal.rpow_le_rpow (lintegral_mono fun x=>ENNReal.rpow_le_rpow (hPoint x) (by linarith)) (by positivity)).trans
    (ENNReal.lintegral_Lp_add_le (shortDifferenceMaximal_measurable α T f).aemeasurable (shortDifferenceMaximal_measurable α T g).aemeasurable hq)

theorem shortInteriorMaxNorm_mono {α T U q:ℝ}(hT:T≤U)(hq:0<q)(f:GlideSchwartz):
    shortInteriorMaxNorm α T q f≤ shortInteriorMaxNorm α U q f:=by
  have hM:∀x,shortDifferenceMaximal α T f x≤ shortDifferenceMaximal α U f x:=by
    intro x;unfold shortDifferenceMaximal;apply iSup_le;intro t
    exact le_iSup (fun u:{t:ℝ//|t|≤U}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val f x‖) ⟨t.val,t.property.trans hT⟩
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x=>ENNReal.rpow_le_rpow (hM x) hq.le) (by positivity)

def ShortInteriorUnitWeighted (α s γ p q:ℝ):Prop:=
    ∃C>0,∀f:GlideSchwartz,shortInteriorMaxNorm α 1 q f≤ENNReal.ofReal C*shortInteriorLpNorm p (shortWeightedInput s γ f)

theorem shortInterior_rates_upper {α s s₀ γ p q:ℝ}(hα:0<α)(hp:1<p)(hpq:p≤q)
    (hs:0<s-s₀∨s=s₀∧0≤γ)(hUnit:ShortInteriorUnitBound α s₀ p q)(hUnitW:ShortInteriorUnitWeighted α s γ p q):
    ∃C>0,∀A≥1,∀f:GlideSchwartz,shortInteriorMaxNorm α (A^(-α)) q f≤
      ENNReal.ofReal (C*A^(-α)*shortInteriorLowBudget (α+1/p-1/q-s) γ A)*shortInteriorLpNorm p (shortWeightedInput s γ f):=by
  obtain ⟨C,hC,hLow⟩:=shortInteriorLow_upper (s:=s) (γ:=γ) hα hp hpq
  obtain ⟨B,hB,hHigh⟩:=shortInterior_high_upper hp (by linarith:0<q) hs hUnit
  obtain ⟨M,hM,hW⟩:=hUnitW
  obtain ⟨R,hR⟩:=eventually_atTop.mp (hLow.and hHigh)
  let S:=max R 1
  have hS:1≤S:=le_max_right _ _
  let K:=C+B+M*S^α
  have hK:0<K:=by unfold K;positivity [show 0<S by linarith]
  refine ⟨K,hK,?_⟩
  intro A hA f
  have hA0:0<A:=by linarith
  let P:=shortInteriorLowBudget (α+1/p-1/q-s) γ A
  have hP:1≤P:=le_max_left _ _
  have hP0:0<P:=zero_lt_one.trans_le hP
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos hA0 _
  by_cases h:A≥S
  · have H:=hR A ((le_max_left R 1).trans h)
    obtain ⟨hLow',hHigh'⟩:=H
    have he:shortInteriorLowpass A hA0 f+shortInteriorHighpass A hA0 f=f:=by unfold shortInteriorHighpass;abel
    have hF:=shortInteriorMaxNorm_add (q:=q) (α:=α) (T:=T) (by linarith) (shortInteriorLowpass A hA0 f) (shortInteriorHighpass A hA0 f)
    rw [he] at hF
    have hH:A^(1/p-1/q-s)*shortInteriorLog A^(-γ)≤T*P:=by unfold T P;rw [show α+1/p-1/q-s=α+(1/p-1/q)-s by ring,shortInteriorRate_identity hA0 α (1/p-1/q) s γ];exact le_max_right _ _
    have hL:shortInteriorMaxNorm α T q (shortInteriorLowpass A hA0 f)≤ENNReal.ofReal (C*T*P)*shortInteriorLpNorm p (shortWeightedInput s γ f):=hLow' hA0 f
    have hHi:shortInteriorMaxNorm α T q (shortInteriorHighpass A hA0 f)≤ENNReal.ofReal (B*T*P)*shortInteriorLpNorm p (shortWeightedInput s γ f):=by
      refine (hHigh' hA0 f).trans ?_
      apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
      calc
        _=B*(A^(1/p-1/q-s)*shortInteriorLog A^(-γ)):=by ring
        _≤B*(T*P):=mul_le_mul_of_nonneg_left hH hB.le
        _=_:=by ring
    refine hF.trans ((add_le_add hL hHi).trans ?_)
    change _≤ENNReal.ofReal (K*T*P)*shortInteriorLpNorm p (shortWeightedInput s γ f)
    rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold K;nlinarith [mul_nonneg (show 0≤M*S^α by positivity [show 0<S by linarith]) (mul_nonneg hT.le hP0.le)])) _

  · have hA':A<S:=lt_of_not_ge h
    have hT1:T≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
    refine (shortInteriorMaxNorm_mono hT1 (by linarith:0<q) f).trans ((hW f).trans ?_)
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
    have hS0:0<S:=by linarith
    have H:T*S^α≥1:=by
      unfold T
      rw [Real.rpow_neg hA0.le,←div_eq_inv_mul]
      exact (one_le_div (Real.rpow_pos_of_pos hA0 α)).2 (Real.rpow_le_rpow hA0.le hA'.le hα.le)
    have HM:M≤(M*S^α)*T:=by nlinarith [mul_le_mul_of_nonneg_left H hM.le]
    change M≤K*T*P
    have hKT:(M*S^α)*T≤K*T:=by unfold K;nlinarith
    exact HM.trans (hKT.trans (le_mul_of_one_le_right (by positivity) hP))

end
end R532
