module
public import R532.ActualFocusingFinite
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFocusingOrder_pos {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hpq:p≤q):
    0<actualFocusingOrder α p q:=by
  have H:1/q≤1/p:=one_div_le_one_div_of_le (by linarith) hpq
  have P:1/p<1/2:=one_div_lt_one_div_of_lt zero_lt_two hp
  unfold actualFocusingOrder
  have H':α*(1/2-1/p)>0:=mul_pos hα (sub_pos.mpr P)
  calc
    _ < α*(1/2-1/p):=H'
    _ ≤ _:=by rw [show (1-α)/p=(1-α)*(1/p) by ring];nlinarith

theorem actualFocusing_high_linearized {α p q q₁:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q)(hMass:ActualFocusingMass α p q₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,‖actualCrossingHighMultiplier α (actualFocusingOrder α p q) (T x) x g‖ₑ^q)
        ≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p):=by
  let s:=actualFocusingOrder α p q
  have hs:0<s:=actualFocusingOrder_pos hα hα1 hp hpq
  have hp0:0<p:=by linarith
  have hq:0<q:=hp0.trans_le hpq
  obtain ⟨K,hK,H⟩:=actualFocusing_finite_strong_of_mass hα hα1 hp hpq hq₁ hqq hMass
  obtain ⟨L,hL,HL⟩:=actualCrossingWeightedPacket_LP hp.le s
  refine ⟨K*L^(q/p),ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_nonneg (by positivity) hL),?_⟩
  intro T hT ht g
  let F:ℕ→ℝ→ℂ:=fun n x=>actualCrossingHighPartial α s n (T x) x g
  let G:ℝ→ℂ:=fun x=>actualCrossingHighMultiplier α s (T x) x g
  have hm(n:ℕ):Measurable (F n):=by
    simp_rw [F,actualCrossingPartial_eq]
    exact (actualCrossingCutoffMultiplier_continuous hα hs _ (actualCrossingPartialBump_data n).1 2 (actualCrossingPartialBump_data n).2 g).measurable.comp
      (hT.prodMk measurable_id)
  have hB(n:ℕ):(∫⁻x,‖F n x‖ₑ^q)≤(K*L^(q/p))*(∫⁻x,‖g x‖ₑ^p)^(q/p):=by
    have Hn:=H T hT ht (Finset.range n) (fun j=>actualCrossingWeightedPacket s j g)
    have he(x:ℝ):actualFocusingFiniteSum (Finset.range n) α s T (fun j=>actualCrossingWeightedPacket s j g) x=F n x:=
      actualFocusingHighPartial_eq hα hs T n x g
    change (∫⁻x,‖actualFocusingFiniteSum (Finset.range n) α s T (fun j=>actualCrossingWeightedPacket s j g) x‖ₑ^q)≤_ at Hn
    simp_rw [he] at Hn
    have hEq:(∑j:(Finset.range n),∫⁻y,‖actualCrossingWeightedPacket s j.val g y‖ₑ^p)=
        ∑j:Fin n,∫⁻y,‖actualCrossingWeightedPacket s j.val g y‖ₑ^p:=by
      change (∑j∈(Finset.range n).attach,∫⁻y,‖actualCrossingWeightedPacket s j.val g y‖ₑ^p)=_
      rw [Finset.sum_attach (Finset.range n) (fun j=>∫⁻y,‖actualCrossingWeightedPacket s j g y‖ₑ^p),←Fin.sum_univ_eq_sum_range]
    rw [hEq] at Hn
    exact Hn.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow (HL n g) (by positivity)) K).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),mul_assoc]))
  have hL₁(x:ℝ):Tendsto (fun n=>‖F n x‖ₑ^q) atTop (𝓝 (‖G x‖ₑ^q)):=
    (ENNReal.continuous_rpow_const.comp continuous_eNorm).continuousAt.tendsto.comp (actualCrossingHighPartial_tendsto hα hs (T x) x g)
  have H₀:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hm n).eNorm.pow_const q)
  have he(x:ℝ):atTop.liminf (fun n=>‖F n x‖ₑ^q)=‖G x‖ₑ^q:=(hL₁ x).liminf_eq
  simp_rw [he] at H₀
  exact H₀.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hB)))

theorem actualRationalMax_strong_power {q:ℝ}(hq:0<q)(Φ:ℝ→ℝ→ℂ)
    (hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2)){B:ℝ}(hB:∀t x,|t|≤1→‖Φ t x‖≤B)
    {K:ℝ≥0∞}(h:∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→(∫⁻x,‖Φ (T x) x‖ₑ^q)≤K):
    (∫⁻x,(actualRationalMax Φ x)^q)≤K:=by
  obtain ⟨r,hr⟩:=exists_surjective_nat ℚ
  let F:ℕ→ℝ→ℝ≥0∞:=fun n x=>ENNReal.ofReal ‖Φ (actualRationalSelector Φ r n x) x‖
  have hM(n:ℕ):Measurable (F n):=(hΦ.measurable.comp ((actualRationalSelector_data Φ hΦ r n).1.prodMk measurable_id)).norm.ennreal_ofReal
  have hL(x:ℝ):Tendsto (fun n=>(F n x)^q) atTop (𝓝 ((actualRationalMax Φ x)^q)):=by
    have H:=actualRationalSelector_limit Φ r hr hB x
    have hFin:actualRationalMax Φ x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (actualRationalMax_le_ofReal Φ hB x)
    have hCont:Continuous (fun a:ℝ=>(ENNReal.ofReal a)^q):=ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
    have HH:Tendsto (fun n=>(F n x)^q) atTop (𝓝 ((ENNReal.ofReal (actualRationalMax Φ x).toReal)^q)):=hCont.continuousAt.tendsto.comp H
    rwa [ENNReal.ofReal_toReal hFin] at HH
  have hF(n:ℕ):(∫⁻x,(F n x)^q)≤K:=by
    unfold F
    simp_rw [ofReal_norm]
    exact h _ (actualRationalSelector_data Φ hΦ r n).1 (actualRationalSelector_data Φ hΦ r n).2
  have H₀:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hM n).pow_const q)
  have he(x:ℝ):atTop.liminf (fun n=>(F n x)^q)=(actualRationalMax Φ x)^q:=(hL x).liminf_eq
  simp_rw [he] at H₀
  exact H₀.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hF)))

theorem actualFocusing_high_maximal {α p q q₁:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q)(hMass:ActualFocusingMass α p q₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualRationalMax (fun t x=>actualCrossingHighMultiplier α (actualFocusingOrder α p q) t x g) x)^q)
        ≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p):=by
  obtain ⟨K,hK,H⟩:=actualFocusing_high_linearized hα hα1 hp hpq hq₁ hqq hMass
  let s:=actualFocusingOrder α p q
  have hs:0<s:=actualFocusingOrder_pos hα hα1 hp hpq
  refine ⟨K,hK,?_⟩
  intro g
  let B:=2*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  refine actualRationalMax_strong_power (by linarith) _ ?_ (B:=B) ?_ ?_
  · simp_rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_continuous hα hs _ actualCrossingHighBump_data.1 2 actualCrossingHighBump_data.2 g
  · intro t x ht
    rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_bound hα hs _ actualCrossingHighBump_data.1 (by norm_num) actualCrossingHighBump_data.2 _ _ _
  · intro T hT ht;exact H T hT ht g

theorem actualFocusing_low_strong {α s p q:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hpq:p≤q):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g) x)^q)
        ≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p):=by
  obtain ⟨C,D,hC,hD,H⟩:=actualCrossingLow_max_data (s:=s) hα hα1 hp
  have hp0:0<p:=by linarith
  have hqp:0≤q/p-1:=sub_nonneg.mpr ((one_le_div hp0).2 hpq)
  refine ⟨D^(q/p-1)*C,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hqp hD) hC,?_⟩
  intro g
  let F:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
  let M:=∫⁻x,‖g x‖ₑ^p
  obtain ⟨hP,hS⟩:=H g
  have hFm:Measurable F:=by
    unfold F actualRationalMax
    simp_rw [actualCrossingLowMultiplier_crosswalk α s 1]
    exact actualEndpointMaximal_measurable hα zero_lt_one 0 0 0 _
  have hpoint(x:ℝ):(F x)^q≤(D*M)^(q/p-1)*(F x)^p:=by
    rw [←show (F x)^(p*(q/p))=(F x)^q by congr 1;field_simp [hp0.ne'],
      ENNReal.rpow_mul]
    nth_rw 1 [show q/p=(q/p-1)+1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hqp zero_le_one,ENNReal.rpow_one]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hS x) hqp) _
  calc
    _≤∫⁻x,(D*M)^(q/p-1)*(F x)^p:=lintegral_mono hpoint
    _=(D*M)^(q/p-1)*(∫⁻x,(F x)^p):=lintegral_const_mul _ (hFm.pow_const p)
    _≤(D*M)^(q/p-1)*(C*M):=mul_le_mul_right hP _
    _=_:=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqp]
      calc
        _=D^(q/p-1)*C*(M^(q/p-1)*M):=by ac_rfl
        _=_:=by
          have hE:M^(q/p-1)*M=M^(q/p):=by
            conv_lhs=>arg 2;rw [←ENNReal.rpow_one M]
            rw [←ENNReal.rpow_add_of_nonneg _ _ hqp zero_le_one,show q/p-1+1=q/p by ring]
          rw [hE]

theorem actualFocusing_full_power_of_mass {α p q q₁:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q)(hMass:ActualFocusingMass α p q₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g x)^q)≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p):=by
  let s:=actualFocusingOrder α p q
  have hs:0<s:=actualFocusingOrder_pos hα hα1 hp hpq
  have hq:1<q:=by linarith
  obtain ⟨K,hK,HK⟩:=actualFocusing_high_maximal hα hα1 hp hpq hq₁ hqq hMass
  obtain ⟨L,hL,HL⟩:=actualFocusing_low_strong (s:=s) hα hα1 (by linarith) hpq
  refine ⟨(2:ℝ≥0∞)^(q-1)*(K+L),ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨hK,hL⟩),?_⟩
  intro g
  let A:=actualRationalMax (fun t x=>actualCrossingHighMultiplier α s t x g)
  let B:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
  let M:=actualEndpointMaximal α s 0 0 0 g
  have hAB(x:ℝ):M x≤A x+B x:=by
    unfold M actualEndpointMaximal
    apply iSup_le
    intro t
    rw [actualCrossingHighLow_eq hα hs]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact add_le_add (le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualCrossingHighMultiplier α s (actualEndpointTime (q:ℝ)) x g‖) t)
      (le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualCrossingLowMultiplier α s (actualEndpointTime (q:ℝ)) x g‖) t)
  have hAm:Measurable A:=actualRationalMax_measurable _ (by
    simp_rw [actualCrossingHigh_eq];exact actualCrossingCutoffMultiplier_continuous hα hs _ actualCrossingHighBump_data.1 2 actualCrossingHighBump_data.2 g)
  have hBm:Measurable B:=actualRationalMax_measurable _ (by
    simp_rw [actualCrossingLowMultiplier_crosswalk α s 1];exact actualEndpoint_multiplier_continuous hα zero_lt_one 0 0 0 _)
  calc
    _≤∫⁻x,(2:ℝ≥0∞)^(q-1)*((A x)^q+(B x)^q):=lintegral_mono fun x=>
      (ENNReal.rpow_le_rpow (hAB x) (by linarith)).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq.le)
    _=(2:ℝ≥0∞)^(q-1)*((∫⁻x,(A x)^q)+(∫⁻x,(B x)^q)):=by
      change (∫⁻x,(2:ℝ≥0∞)^(q-1)*(((fun x=>(A x)^q)+(fun x=>(B x)^q)) x))=_
      rw [lintegral_const_mul _ ((hAm.pow_const q).add (hBm.pow_const q))]
      simp only [Pi.add_apply]
      rw [lintegral_add_left (hAm.pow_const q)]
    _≤_:= (mul_le_mul_right (add_le_add (HK g) (HL g)) _).trans_eq (by rw [←add_mul,mul_assoc])

theorem actualFocusing_full_power_small {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3)
    (hpq:p≤q)(hq:2*p/(p-1)<q):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g x)^q)≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p):=
  actualFocusing_full_power_of_mass hα hα1 hp hpq (by rw [lt_div_iff₀ (by linarith)];linarith) hq
    (actualFocusing_mass_small hα hα1 hp hp3)

theorem actualFocusing_full_power_cubic {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:3<q):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualEndpointMaximal α (actualFocusingOrder α 3 q) 0 0 0 g x)^q)≤K*(∫⁻x,‖g x‖ₑ^(3:ℝ))^(q/3):=
  actualFocusing_full_power_of_mass hα hα1 (by norm_num) hq.le (q₁:=(3+q)/2)
    (by linarith) (by linarith) (actualFocusing_mass_cubic hα hα1 (by linarith))

end
end R532
