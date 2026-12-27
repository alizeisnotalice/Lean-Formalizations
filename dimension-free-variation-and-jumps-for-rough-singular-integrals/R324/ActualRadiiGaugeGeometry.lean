module

public import R324.ActualLongPathGauge
public import R324.ActualJumpPerturbation
public import R324.ActualCircularEnergyClass
public import R324.ActualAdaptiveGreedy
public import R324.ActualFiniteMinkowski
public import R324.ActualOffsetGeometry
public import R324.ActualPredictablePowerMax

/-! ## R324.ActualLongInterpolatedLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longDecayC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  if p<2 then shortInterpolationCoeff ((p+1)/2) p 2 (longRawC kind ((p+1)/2) q unitReferenceKernel) (doubleLongDecayC2 q)
  else if 2<p then shortInterpolationCoeff 2 p (2*p) (doubleLongDecayC2 q) (longRawC kind (2*p) q unitReferenceKernel)
  else doubleLongDecayC2 q
lemma longDecayC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):longDecayC kind p q≠⊤:=by
  have h2:doubleLongDecayC2 q≠⊤:=ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  unfold longDecayC
  split_ifs
  · exact shortInterpolationCoeff_finite _ _ _ (longRawC_reference_finite _ (by linarith) hq) h2
  · exact shortInterpolationCoeff_finite _ _ _ h2 (longRawC_reference_finite _ (by linarith) hq)
  · exact h2
lemma actual_longGauge_raw {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(hLA:annularL1 K≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^p))≤
      longRawC kind p q unitReferenceKernel*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  simp_rw [longGauge_moment _ _ _ _ hq (by linarith:0<p)]
  refine le_trans ?_ (mul_le_mul_left (longRawC_reference_le kind hK hLA hp) _)
  obtain ⟨hM,hV,hJ⟩:=actual_doubleLong_raw_MVJ hmK hK S l hl h hf hp hq hlam
  unfold longGaugeSq longRawC
  split_ifs
  · exact hM
  · simpa [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring] using hV
  · exact hJ
lemma actual_longGauge_decay2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {q lam:ℝ}(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^(2:ℝ)))≤
      doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^(2:ℝ))) :=by
  simp_rw [longGauge_moment _ _ _ _ hq (by norm_num:0<(2:ℝ)),show (2:ℝ)/2=1 by norm_num,ENNReal.rpow_one,Real.rpow_two]
  obtain ⟨hM,hV,hJ⟩:=actual_doubleLocalized_decay_L2 hmK hK hZero m hLA hAtom S h l hl hq hlam hf
  unfold longGaugeSq
  split_ifs
  · exact hM
  · exact hV
  · exact hJ

-- Actual all-p interpolation, with a half-threshold *input* jump
-- envelope. This is not an assumed sublinear norm for jump counts.
theorem actual_doubleLocalized_interpolated_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^p))≤
      longDecayC kind p q*(doubleLongDecayFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let T:=fun (g:Plane→ℂ) x=>longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) g x)
  let U:=fun (g:Plane→ℂ) x=>longGauge kind q (lam/2) (fun i=>doubleLocalizedTail K S h (l i) g x)
  let d:=doubleLongDecayFactor m h
  have hm:∀u:ℝ,∀g,BoundedData volume g→Measurable (fun x=>longGauge kind q u (fun i=>doubleLocalizedTail K S h (l i) g x)):=by
    intro u g hg
    apply longGauge_measurable
    intro i
    unfold doubleLocalizedTail
    exact (doubleLocalizedTotal_boundedData hmK hK _ _ hg).1
  have hpos:∀u:ℝ,∀g:Plane→ℂ,BoundedData volume g→∀x,0≤longGauge kind q u (fun i=>doubleLocalizedTail K S h (l i) g x):=
    fun u g _ x=>longGauge_nonneg _ _ _ _
  have hsub:∀g k,BoundedData volume g→BoundedData volume k→∀x,T (g+k) x≤2*(U g x+U k x):=by
    intro g k hg hk x
    unfold T U
    simp_rw [doubleLocalizedTail_add_bounded hmK hK S h _ hg hk]
    exact longGauge_split kind q lam _ _ hq
  have hRaw:∀r:ℝ,1<r→∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((U g x)^r))≤
      longRawC kind r q unitReferenceKernel*(∫⁻x,ENNReal.ofReal (‖g x‖^r)):=
    fun r hr g hg=>actual_longGauge_raw hmK hK hLA kind S l hl h hg hr hq (by positivity)
  have h2:∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((U g x)^(2:ℝ)))≤
      (doubleLongDecayC2 q*d)*(∫⁻x,ENNReal.ofReal (‖g x‖^(2:ℝ))) :=
    fun g hg=>actual_longGauge_decay2 hmK hK hZero m hLA hAtom kind S l hl h hg hq (by positivity)
  change (∫⁻x,ENNReal.ofReal ((T f x)^p))≤_
  by_cases hP:p<2
  · have hr:1<(p+1)/2:=by linarith
    have hI:=actual_balanced_split T U (hm lam) (hpos lam) (hm (lam/2)) (hpos (lam/2)) hsub
      (r:=(p+1)/2) (p:=p) (s:=2) (by linarith) (by linarith) hP hp
      (longRawC kind ((p+1)/2) q unitReferenceKernel) (doubleLongDecayC2 q) d
      (doubleLongDecayFactor_ne_zero m h) (doubleLongDecayFactor_finite m h) false
      (by simpa using hRaw ((p+1)/2) hr) (by simpa using h2) hf
    simpa [longDecayC,shortDecayExponent,hP,shortInterpolationCoeff,d] using hI
  · by_cases hQ:2<p
    · have hI:=actual_balanced_split T U (hm lam) (hpos lam) (hm (lam/2)) (hpos (lam/2)) hsub
        (r:=2) (p:=p) (s:=2*p) (by norm_num) hQ (by linarith) hp
        (doubleLongDecayC2 q) (longRawC kind (2*p) q unitReferenceKernel) d
        (doubleLongDecayFactor_ne_zero m h) (doubleLongDecayFactor_finite m h) true
        (by simpa using h2) (by simpa using hRaw (2*p) (by linarith)) hf
      simpa [longDecayC,shortDecayExponent,hP,hQ,shortInterpolationCoeff,d] using hI
    · have he:p=2:=by linarith
      subst p
      simpa [longDecayC,shortDecayExponent,d,T] using
        actual_longGauge_decay2 hmK hK hZero m hLA hAtom kind S l hl h hf hq hlam
end
end R324

end

/-! ## R324.ActualLongPowerBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def longRootBudget (m:ℕ)(u:ℝ):ℝ≥0∞:=
  (1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹+(3*m:ℕ)+(1-annularHighRatio^u)⁻¹
lemma offsetFactor_low_exact (m:ℕ){j:ℤ}(hj:j<0):
    offsetFactor m j=(ENNReal.ofReal (1/2:ℝ))^((-j).toNat):=by
  unfold offsetFactor
  rw [if_pos hj,show j=-(((-j).toNat:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,←inv_pow,
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹)]
  norm_num
  rw [max_eq_left (by omega)]
lemma offsetFactor_high_exact (m:ℕ){j:ℤ}(hj:((3*m:ℕ):ℤ)≤j):
    offsetFactor m j=annularHighRatio^((j-(3*m:ℕ)).toNat):=by
  unfold offsetFactor
  rw [if_neg (by omega),if_neg (by omega)]
  let l:ℕ:=(j-(3*m:ℕ)).toNat
  have he:j=(3*m:ℕ)+(l:ℤ):=by omega
  rw [he,zpow_add₀ qReal_pos.ne',zpow_natCast,zpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg qReal_pos.le _),ENNReal.ofReal_pow qReal_pos.le,
    ENNReal.ofReal_pow qReal_pos.le,←mul_assoc]
  rw [show ((3*m:ℕ):ℤ)+(l:ℤ)-(3*m:ℕ)=(l:ℤ) by omega,Int.toNat_natCast]
  change ((2:ℝ≥0∞)^m*annularHighRatio^(3*m))*annularHighRatio^l=_
  rw [annular_ratio_cancel,one_mul]
lemma longRootBudget_finite (m:ℕ){u:ℝ}(hu:0<u):longRootBudget m u≠⊤:=by
  have h1:(ENNReal.ofReal (1/2:ℝ))^u<1:=by
    rw [←ENNReal.one_rpow u]
    exact ENNReal.rpow_lt_rpow (by norm_num) hu
  have h2:annularHighRatio^u<1:=by
    rw [←ENNReal.one_rpow u]
    apply ENNReal.rpow_lt_rpow _ hu
    unfold annularHighRatio
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold longRootBudget
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1)),ENNReal.natCast_ne_top _⟩,
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h2))⟩
theorem long_offset_power_sum (m:ℕ)(S:Finset ℤ){u:ℝ}(hu:0<u):
    ∑h∈S,(offsetFactor m h)^u≤longRootBudget m u:=by
  let H:ℤ:=(3*m:ℕ)
  let F:=fun j:ℤ=>(offsetFactor m j)^u
  let L:=S.filter (fun j=>j<0)
  let T:=S.filter (fun j=>¬j<0)
  let M:=T.filter (fun j=>j<H)
  let R:=T.filter (fun j=>¬j<H)
  have h1:(∑j∈L,F j)+(∑j∈T,F j)=∑j∈S,F j:=Finset.sum_filter_add_sum_filter_not S _ F
  have h2:(∑j∈M,F j)+(∑j∈R,F j)=∑j∈T,F j:=Finset.sum_filter_add_sum_filter_not T _ F
  let q:ℝ≥0∞:=(ENNReal.ofReal (1/2:ℝ))^u
  let b:ℤ→ℝ≥0∞:=fun j=>q^(j.toNat)
  let L':Finset ℤ:=L.image (fun j=>-j)
  have hLe:∑j∈L,F j=∑j∈L',b j:=by
    unfold L'
    rw [Finset.sum_image (fun x _ y _ h=>neg_injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0: j<0:=(Finset.mem_filter.mp hj).2
    unfold F b q
    rw [offsetFactor_low_exact m hj0,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    congr 1
    ring
  have hL:∑j∈L,F j≤(1-q)⁻¹:=by
    rw [hLe]
    have he:L'.filter (fun j=>¬j<0)=L':=Finset.filter_eq_self.mpr (fun j hj=>by
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
      have h0: k<0:=(Finset.mem_filter.mp hk).2
      omega)
    have hh:=dyadic_high_sum b L' 0 1 q (fun j _=>by simp [b])
    rw [he,one_mul] at hh
    exact hh
  have hMcard:M.card≤3*m:=by
    have he:M⊆Finset.Ico (0:ℤ) H:=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card he).trans_eq (by rw [Int.card_Ico];unfold H;omega)
  have hM:∑j∈M,F j≤(3*m:ℕ):=by
    have he:∀j∈M,F j=1:=by
      intro j hj
      have hj0:¬j<0:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hjH:j<H:=(Finset.mem_filter.mp hj).2
      unfold F offsetFactor
      rw [if_neg hj0,if_pos hjH,ENNReal.one_rpow]
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hMcard
  have hR:∑j∈R,F j≤(1-annularHighRatio^u)⁻¹:=by
    have hh:=dyadic_high_sum F T H 1 (annularHighRatio^u) (fun j hj=>by
      unfold F
      rw [offsetFactor_high_exact m hj,one_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
      apply le_of_eq
      congr 1
      ring)
    simpa [R] using hh
  unfold longRootBudget
  rw [←h1,←h2,←add_assoc]
  exact add_le_add (add_le_add hL hM) hR
lemma shortDecayExponent_le_one {p:ℝ}(hp:1<p):shortDecayExponent p≤1:=by
  unfold shortDecayExponent
  split_ifs with h h'
  · exact (div_le_iff₀ (by linarith:0<2-(p+1)/2)).2 (by linarith)
  · exact (div_le_iff₀ (by linarith:0<2*p-2)).2 (by linarith)
  · norm_num
lemma doubleLong_power_sum (m:ℕ)(S:Finset ℤ){u:ℝ}(hu:0<u)(hu1:u≤1):
    ∑h∈S,(doubleLongDecayFactor m h)^u≤2*longRootBudget m (2*u):=by
  have hPt:∀h:ℤ,(doubleLongDecayFactor m h)^u≤(offsetFactor m h)^(2*u)+(offsetFactor m (h-1))^(2*u):=by
    intro h
    unfold doubleLongDecayFactor
    have h:=ENNReal.rpow_add_le_add_rpow ((offsetFactor m h)^2) ((offsetFactor m (h-1))^2) hu.le hu1
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
    norm_num at h
    exact h
  refine (Finset.sum_le_sum (fun h _=>hPt h)).trans ?_
  rw [Finset.sum_add_distrib]
  have he:∑h∈S,(offsetFactor m (h-1))^(2*u)=∑h∈S.image (fun h=>h-1),(offsetFactor m h)^(2*u):=by
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
  rw [he]
  exact (add_le_add (long_offset_power_sum m S (by positivity:0<2*u))
      (long_offset_power_sum m (S.image fun h=>h-1) (by positivity:0<2*u))).trans_eq (by ring)
lemma longRootBudget_linear (m:ℕ){u:ℝ}(hu:0<u):
    longRootBudget m u≤(3+(1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹+(1-annularHighRatio^u)⁻¹)*((m:ℝ≥0∞)+1):=by
  unfold longRootBudget
  have h1:(1:ℝ≥0∞)≤(m:ℝ≥0∞)+1:=le_add_self
  have h2:(3*m:ℕ)≤3*((m:ℝ≥0∞)+1):=by push_cast;gcongr;exact le_self_add
  rw [add_mul,add_mul]
  calc
    _=(↑(3*m):ℝ≥0∞)+(1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹+(1-annularHighRatio^u)⁻¹:=by ring
    _≤_:=add_le_add (add_le_add h2 (by simpa only [mul_one] using mul_le_mul_right h1 ((1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹))) (by simpa only [mul_one] using mul_le_mul_right h1 ((1-annularHighRatio^u)⁻¹))
end
end R324

end

/-! ## R324.ActualFiniteWeightedSumJumpLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]
def jumpSumC (p:ℝ):ℝ≥0∞:=(geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*4^p
lemma jumpSumC_finite {p:ℝ}(hp:1<p):jumpSumC p≠⊤:=by
  unfold jumpSumC
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (geometricJumpFactor_ne_top (by linarith) (heatJumpR_lt_two hp))) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
lemma normalized_jump_scale (p w u:ℝ)(hp:1<p)(hw:0<w)(hu:0<u):
    (ENNReal.ofReal (u^2))^(p/2)*(ENNReal.ofReal ((w/u)^(2*min 1 (p/2))))^(max 1 (p/2))=
      ENNReal.ofReal (w^p):=by
  have hs:0<p/2:=by linarith
  have hb:0 ≤ max 1 (p/2):=le_trans (by norm_num:0≤(1:ℝ)) (le_max_left _ _)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hs.le,←Real.rpow_natCast,←Real.rpow_mul hu.le,
    show (2:ℕ)*(p/2)=p by push_cast;ring,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hb,←Real.rpow_mul (by positivity),
    show 2*min 1 (p/2)*max 1 (p/2)=p by rw [mul_assoc,min_max_mul_self];ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),←Real.mul_rpow hu.le (by positivity)]
  congr 2
  field_simp
theorem actual_finite_weighted_sum_jump_Lp (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι]
    (a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {p lam:ℝ}(hp:1<p)(hlam:0<lam)
    (hJump:∀j u,0<u→(∫⁻x,(ENNReal.ofReal (u^2)*(finiteJumpCount (a j x) u:ℝ≥0∞))^(p/2) ∂μ)≤
      ENNReal.ofReal ((w j)^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞))^(p/2) ∂μ)≤
      jumpSumC p*ENNReal.ofReal (H^p):=by
  let s:=p/2
  have hs:0<s:=by unfold s;linarith
  letI:MeasurableSpace ι:=⊤
  letI:DiscreteMeasurableSpace ι:=⟨fun _=>trivial⟩
  let ν:Measure ι:=Measure.count
  have hM:∀i,Measurable (fun z:ι×X=>a z.1 z.2 i):=by
    intro i
    exact (measurable_from_prod_countable_left (f:=fun z:X×ι=>a z.2 z.1 i) (fun j=>ha j i)).comp measurable_swap
  have hI:∀x i,Integrable (fun j=>a j x i) ν:=fun _ _=>Integrable.of_finite
  have hInt:∫⁻j,ENNReal.ofReal (w j) ∂ν=ENNReal.ofReal H:=by
    rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum]
  have hJ:∀ᵐ j ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a j x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w j/u)^(2*min 1 s)):=by
    apply Eventually.of_forall
    intro j u hu
    apply (positiveMoment_le_iff μ hs _ _).2
    have h:=hJump j u hu
    have hm:=jumpCount_ennreal_measurable _ (ha j) u
    change (∫⁻x,(ENNReal.ofReal (u^2)*(finiteJumpCount (a j x) u:ℝ≥0∞))^s ∂μ)≤_ at h
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hm.pow_const s)] at h
    rw [←normalized_jump_scale p (w j) u hp (hw j) hu] at h
    exact (ENNReal.mul_le_mul_iff_right
      (ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (show 0<u^2 by positivity)) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)).1 h
  have h:=actual_weighted_finite_jump_average μ ν (fun z=>a z.1 z.2) hM hI w (measurable_of_countable _) hw H hH hInt
    (r:=heatJumpR p) (s:=s) (lam:=lam/4) (heatJumpR_one_le _) (heatJumpR_lt_two hp) hs (heatJumpR_mul_half hp) (by positivity) hJ
  have he:∀x i,(∫j,a j x i ∂ν)=∑j,a j x i:=fun x i=>integral_count _
  simp_rw [he,show 4*(lam/4)=lam by ring] at h
  have hMo: (∫⁻x,(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞)^s ∂μ)≤
      (ENNReal.ofReal ((H/(lam/4))^(2*min 1 s))*geometricJumpFactor (heatJumpR p) s)^(max 1 s):=
      (positiveMoment_le_iff μ hs _ _).1 h
  have hm:=jumpCount_ennreal_measurable (fun x i=>∑j,a j x i) (fun i=>Finset.measurable_sum _ (fun j _=>ha j i)) lam
  change (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞))^s ∂μ)≤_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hm.pow_const s)]
  refine (mul_le_mul_right hMo _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [show H/(lam/4)=4*H/lam by ring]
  rw [show (ENNReal.ofReal (lam^2))^s*(ENNReal.ofReal ((4*H/lam)^(2*min 1 s))^(max 1 s)*
      geometricJumpFactor (heatJumpR p) s^(max 1 s))=
      geometricJumpFactor (heatJumpR p) s^(max 1 s)*((ENNReal.ofReal (lam^2))^s*ENNReal.ofReal ((4*H/lam)^(2*min 1 s))^(max 1 s)) by ring]
  rw [normalized_jump_scale p (4*H) lam hp (by positivity) hlam,Real.mul_rpow (by norm_num) hH.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
  unfold jumpSumC
  ring
end
end R324

end

/-! ## R324.ActualPathGaugeSumLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}{X:Type*}[MeasurableSpace X]
def pathNorm (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ≥0∞:=
  (longGaugeSq kind q lam a)^(1/2:ℝ)
lemma longGaugePow_eq_pathNorm (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q){p:ℝ}(hp:0<p):
    ENNReal.ofReal ((longGauge kind q lam a)^p)=(pathNorm kind q lam a)^p:=by
  rw [longGauge_moment _ _ _ _ hq hp,pathNorm,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
lemma pathNorm_max (q lam:ℝ)(a:Time N→ℂ):pathNorm 0 q lam a=finiteMaxPower a 1:=by
  unfold pathNorm longGaugeSq
  simp only [if_pos rfl]
  exact finiteMaxSq_rpow_eq a (by norm_num:0<(1:ℝ))
lemma pathNorm_var (q lam:ℝ)(a:Time N→ℂ)(hq:2<q):pathNorm 1 q lam a=finiteVariation a q:=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (1:Fin 3)≠0),if_pos rfl,←ENNReal.rpow_mul,show 2/q*(1/2:ℝ)=1/q by ring]
  rfl
lemma pathNorm_jump (q lam:ℝ)(a:Time N→ℂ):pathNorm 2 q lam a=(ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞))^(1/2:ℝ):=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (2:Fin 3)≠0),if_neg (by decide: (2:Fin 3)≠1)]
lemma pathNorm_measurable (kind:Fin 3)(q lam:ℝ)(a:X→Time N→ℂ)(hm:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>pathNorm kind q lam (a x)):=by
  unfold pathNorm longGaugeSq
  apply Measurable.pow_const
  split_ifs
  · exact finiteMaxSq_measurable _ hm
  · exact (finiteVariationPower_measurable _ hm _).pow_const _
  · exact measurable_const.mul (jumpCount_ennreal_measurable _ hm _)
lemma finiteMaxPower_one_sum_le {ι:Type*}[Fintype ι](a:ι→Time N→ℂ):
    finiteMaxPower (fun i=>∑j,a j i) 1≤∑j,finiteMaxPower (a j) 1:=by
  apply finiteMaxPower_le
  intro i
  rw [Real.rpow_one]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  exact Finset.sum_le_sum (fun j _=>by simpa [Real.rpow_one] using finiteMaxPower_ge (a j) 1 i)
lemma pathNorm_sum_le {ι:Type*}[Fintype ι](kind:Fin 3)(hk:kind≠2)(q lam:ℝ)(hq:2<q)(a:ι→Time N→ℂ):
    pathNorm kind q lam (fun i=>∑j,a j i)≤∑j,pathNorm kind q lam (a j):=by
  fin_cases kind
  · change pathNorm 0 q lam (fun i=>∑j,a j i)≤∑j,pathNorm 0 q lam (a j)
    simp_rw [pathNorm_max]
    exact finiteMaxPower_one_sum_le a
  · change pathNorm 1 q lam (fun i=>∑j,a j i)≤∑j,pathNorm 1 q lam (a j)
    simp_rw [pathNorm_var _ _ _ hq]
    exact finiteVariation_sum_le a (by linarith)
  · exact (hk rfl).elim
def pathSumLoss (kind:Fin 3)(p:ℝ):ℝ≥0∞:=if kind=2 then jumpSumC p else 1
lemma pathSumLoss_finite (kind:Fin 3){p:ℝ}(hp:1<p):pathSumLoss kind p≠⊤:=by
  unfold pathSumLoss
  split_ifs
  · exact jumpSumC_finite hp
  · norm_num
lemma pathSumReceiver_positive (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι](a:ι→X→Time N→ℂ)(ha:∀j i,Measurable (fun x=>a j x i))
    (kind:Fin 3)(w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam)
    (hBudget:∀j u,0<u→(∫⁻x,(pathNorm kind q u (a j x))^p ∂μ)≤ENNReal.ofReal ((w j)^p)):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤pathSumLoss kind p*ENNReal.ofReal (H^p):=by
  by_cases hk:kind=2
  · subst kind
    have hJ:=actual_finite_weighted_sum_jump_Lp μ a ha w hw hH hSum hp hlam
      (fun j u hu=>by simpa only [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring] using hBudget j u hu)
    simpa only [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,pathSumLoss,ite_true] using hJ
  · let F:=fun j x=>pathNorm kind q lam (a j x)
    have hmF:∀j,Measurable (F j):=fun j=>pathNorm_measurable _ _ _ _ (ha j)
    have hMo:=positiveMoment_finset_sum μ (by linarith:0<p) Finset.univ F hmF
    simp only [positiveMoment,if_pos hp.le] at hMo
    have hBd:∀j,(∫⁻x,(F j x)^p ∂μ)^(1/p)≤ENNReal.ofReal (w j):=by
      intro j
      have h:=ENNReal.rpow_le_rpow (hBudget j lam hlam) (by positivity:0≤1/p)
      rw [←ENNReal.ofReal_rpow_of_nonneg (hw j).le (by linarith),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at h
      exact h
    have hC:=hMo.trans (Finset.sum_le_sum (fun j _=>hBd j))
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum] at hC
    have hR:=ENNReal.rpow_le_rpow hC (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hH.le (by linarith)] at hR
    rw [pathSumLoss,if_neg hk,one_mul]
    exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (pathNorm_sum_le kind hk q lam hq (fun j=>a j x)) (by linarith:0≤p))).trans hR
theorem actual_pathSumReceiver_Lp (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι](a:ι→X→Time N→ℂ)(ha:∀j i,Measurable (fun x=>a j x i))
    (kind:Fin 3)(c:ι→ℝ≥0∞)(hc:∀j,c j≠⊤)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam)
    (hBudget:∀j u,0<u→(∫⁻x,(pathNorm kind q u (a j x))^p ∂μ)≤(c j)^p):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤pathSumLoss kind p*(∑j,c j)^p:=by
  by_cases hi:Nonempty ι
  · letI:=hi
    let e:=fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))
    let w:=fun n j=>(c j+e n).toReal
    have he:∀n,e n≠⊤:=fun _=>ENNReal.ofReal_ne_top
    have hwe:∀n j,ENNReal.ofReal (w n j)=c j+e n:=fun n j=>ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hc j,he n⟩)
    have hw:∀n j,0<w n j:=fun n j=>ENNReal.toReal_pos
      (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<(1:ℝ)/((n:ℝ)+1) by positivity)).trans_le le_add_self))
      (ENNReal.add_ne_top.mpr ⟨hc j,he n⟩)
    have hH:∀n,0<∑j,w n j:=fun n=>Finset.sum_pos (fun j _=>hw n j) Finset.univ_nonempty
    have hBound:∀n,(∫⁻x,(pathNorm kind q lam (fun i=>∑j,a j x i))^p ∂μ)≤
        pathSumLoss kind p*(∑j,(c j+e n))^p:=by
      intro n
      have h:=pathSumReceiver_positive μ a ha kind (w n) (hw n) (hH n) rfl hp hq hlam
        (fun j u hu=>(hBudget j u hu).trans (by
          rw [←ENNReal.ofReal_rpow_of_nonneg (hw n j).le (by linarith),hwe];exact ENNReal.rpow_le_rpow le_self_add (by linarith)))
      rw [←ENNReal.ofReal_rpow_of_nonneg (hH n).le (by linarith),ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw n j).le)] at h
      simpa only [hwe] using h
    have heLim:Tendsto e atTop (𝓝 0):=by
      simpa [e,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hLim:Tendsto (fun n=>∑j,(c j+e n)) atTop (𝓝 (∑j,c j)):=by
      apply tendsto_finsetSum
      intro j _
      simpa only [add_zero] using (tendsto_const_nhds (x:=c j)).add heLim 
    exact ge_of_tendsto (ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp hLim)
      (Or.inr (pathSumLoss_finite kind hp))) (Eventually.of_forall hBound)
  · haveI:IsEmpty ι:=not_nonempty_iff.mp hi
    simp only [Finset.sum_empty,Finset.univ_eq_empty]
    have hZ:pathNorm kind q lam (fun _:Time N=>(0:ℂ))=0:=by
      unfold pathNorm longGaugeSq
      split_ifs
      · simp [finiteMaxSq,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
      · have hz:finiteVariationPower (fun _:Time N=>(0:ℂ)) q=0:=by
          unfold finiteVariationPower
          apply (Finset.sup_eq_bot_iff _ _).mpr
          intro S hS
          simp [Real.zero_rpow (by linarith:q≠0)]
        rw [hz,ENNReal.zero_rpow_of_pos (by positivity:0<2/q),ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
      · have hz:finiteJumpCount (fun _:Time N=>(0:ℂ)) lam=0:=by
          unfold finiteJumpCount
          apply (Finset.sup_eq_bot_iff _ _).mpr
          intro S hS
          have hF:FiniteJumpFamily (fun _:Time N=>(0:ℂ)) lam S:=(Finset.mem_filter.mp hS).2
          have he:S=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have hh:=hF.2 i hi;simp at hh;linarith)
          simp [he]
        simp [hz,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))]
    simp [hZ,ENNReal.zero_rpow_of_pos (by linarith:0<p)]
end
end R324

end

/-! ## R324.ActualLongSummedOffsetLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longAtomNormC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  (pathSumLoss kind p)^(1/p)*(longDecayC kind p q)^(1/p)*
    (2*(3+(1-(ENNReal.ofReal (1/2:ℝ))^(2*shortDecayExponent p/p))⁻¹+
    (1-annularHighRatio^(2*shortDecayExponent p/p))⁻¹))
lemma longAtomNormC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    longAtomNormC kind p q≠⊤:=by
  have hu:0<2*shortDecayExponent p/p:=by have:=shortDecayExponent_pos hp;positivity
  have h1:(ENNReal.ofReal (1/2:ℝ))^(2*shortDecayExponent p/p)<1:=by
    rw [←ENNReal.one_rpow (2*shortDecayExponent p/p)]
    exact ENNReal.rpow_lt_rpow (by norm_num) hu
  have h2:annularHighRatio^(2*shortDecayExponent p/p)<1:=by
    rw [←ENNReal.one_rpow (2*shortDecayExponent p/p)]
    apply ENNReal.rpow_lt_rpow _ hu
    unfold annularHighRatio
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold longAtomNormC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (pathSumLoss_finite kind hp))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (longDecayC_finite kind hp hq)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,
      ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1))⟩,ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h2))⟩))

/-- Uniform all-p finite offset synthesis, with only linear angular atom
cost m+1, including the real jump threshold. -/
theorem actual_doubleSummedOffset_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S H:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑h∈H,doubleLocalizedTail K S h (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let a:=fun (h:H) x i=>doubleLocalizedTail K S h.1 (l i) f x
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let C:=longDecayC kind p q
  let u:=shortDecayExponent p/p
  have hu:0<u:=div_pos (shortDecayExponent_pos hp) (by linarith)
  have hu1:u≤1:=div_le_one (by linarith:0<p) |>.2 ((shortDecayExponent_le_one hp).trans hp.le)
  let c:=fun (h:H)=>C^(1/p)*(doubleLongDecayFactor m h.1)^u*J^(1/p)
  have hc:∀h,c h≠⊤:=fun h=>ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (longDecayC_finite kind hp hq))
      (ENNReal.rpow_ne_top_of_nonneg hu.le (doubleLongDecayFactor_finite _ _)))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundedData_power_finite hf hp))
  have hm:∀h i,Measurable (fun x=>a h x i):=fun h i=>(doubleLocalizedTotal_boundedData hmK hK (S.filter (fun j=>l i≤j)) _ hf).1
  have hBudget:∀h v,0<v→(∫⁻x,pathNorm kind q v (a h x)^p)≤(c h)^p:=by
    intro h v hv
    have hI:=actual_doubleLocalized_interpolated_Lp hmK hK hZero m hLA hAtom kind S l hl h.1 hf hp hq hv
    simp_rw [longGaugePow_eq_pathNorm _ _ _ _ hq (by linarith:0<p)] at hI
    unfold a c
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul]
    have he:1/p*p=1:=by field_simp [ne_of_gt (by linarith:0<p)]
    have hU:u*p=shortDecayExponent p:=by unfold u;field_simp [ne_of_gt (by linarith:0<p)]
    simp only [he,ENNReal.rpow_one,hU]
    exact hI
  have hS:=actual_pathSumReceiver_Lp volume a hm kind c hc hp hq hlam hBudget
  have hEq:∀x i,∑h:H,a h x i=∑h∈H,doubleLocalizedTail K S h (l i) f x:=fun x i=>
    Finset.sum_attach H (fun h:ℤ=>doubleLocalizedTail K S h (l i) f x)
  simp_rw [hEq] at hS
  refine hS.trans ?_
  have hCsum:∑h:H,c h=C^(1/p)*(∑h∈H,(doubleLongDecayFactor m h)^u)*J^(1/p):=by
    unfold c
    rw [←Finset.sum_mul,←Finset.mul_sum]
    congr 2
    exact Finset.sum_attach H (fun h:ℤ=>(doubleLongDecayFactor m h)^u)
  rw [hCsum]
  have hBsum:∑h∈H,(doubleLongDecayFactor m h)^u≤
      2*(3+(1-(ENNReal.ofReal (1/2:ℝ))^(2*u))⁻¹+(1-annularHighRatio^(2*u))⁻¹)*((m:ℝ≥0∞)+1):=
    (doubleLong_power_sum m H hu hu1).trans ((mul_le_mul_right (longRootBudget_linear m (by positivity:0<2*u)) _).trans_eq (by ring))
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul_left (mul_le_mul_right hBsum _) _) (by linarith:0≤p)) _).trans_eq ?_
  unfold longAtomNormC u C
  have he:1/p*p=1:=by field_simp [ne_of_gt (by linarith:0<p)]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,he,ENNReal.rpow_one,
    show 2*(shortDecayExponent p/p)=2*shortDecayExponent p/p by ring]
  ring
end
end R324

end

/-! ## R324.ActualDoubleOffsetReconstruction -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma actual_shiftedOffset_symbol_eq (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ=
    ∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ*
      ((heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ):ℂ):=by
  unfold localizedTailSymbol localizedAnnularSymbol
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Complex.ofReal_sum]
  simp_rw [show ∀h:ℤ,j-(h-1)=j+1-h by intro h;ring]
  rw [centeredOffsets_telescopes,Complex.ofReal_sub]

lemma actual_shiftedOffset_symbol_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ) atTop
      (𝓝 (∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)):=by
  simp_rw [actual_shiftedOffset_symbol_eq]
  apply tendsto_finsetSum
  intro j hj
  by_cases hξ:ξ=0
  · subst ξ
    have hz:=annularSymbol_at_zero hmK hK hZero ((2:ℝ)^j)
    simp [hz]
  · have ht: Tendsto (fun n:ℕ=>heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
      simpa using (heatPhi_left_tendsto (j+1) ξ).sub (heatPhi_right_tendsto (j+1) hξ)
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using hh.const_mul (actualAnnularSymbol K ((2:ℝ)^j) ξ)
def shiftedOffsetTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈centeredOffsets n,localizedTailOperator K S (h-1) l f x
lemma FourierFunctionClass.shiftedOffsetTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (shiftedOffsetTail K S l n f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.localizedTail hmK hK S (h-1) l)
lemma actual_shiftedOffset_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (shiftedOffsetTail K S l n f) ξ=
    (∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ)*𝓕 f ξ:=by
  unfold shiftedOffsetTail
  rw [actual_fourier_sum _ _ (fun h _=>(hf.localizedTail hmK hK S (h-1) l).integrable)]
  simp_rw [actual_localizedTail_fourier hmK hK S _ l hf ξ]
  rw [Finset.sum_mul]

/-- Pointwise (not merely a.e.) actual finite tails recovered from all
Gaussian frequency offsets. Only the genuine mean-zero kernel assumed. -/
theorem actual_shiftedOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>shiftedOffsetTail K S l n f x) atTop (𝓝 (annularTail K S l f x)):=by
  let B:ℝ:=(S.card:ℝ)*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)
  have hB:0≤B:=by unfold B;positivity
  apply actual_fourier_dominated_pointwise_limit _ _
    (fun n=>hf.shiftedOffsetTail hmK hK S l n) (hf.annularTail hmK hK S l)
    (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [actual_shiftedOffset_fourier hmK hK S l n hf ξ,norm_mul,actual_shiftedOffset_symbol_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have h1:∀j:ℤ,‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*
        (heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ)≤∫p,‖annulusWeight K p‖ ∂annulusParamMeasure:=by
      intro j
      calc
        _≤‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*1:=mul_le_mul_of_nonneg_left (centeredOffsets_prefactor_le_one (j+1) n ξ) (norm_nonneg _)
        _≤_:=by rw [mul_one];exact shiftMultiplier_bound _ ξ
    refine (Finset.sum_le_sum (g:=fun _=>∫p,‖annulusWeight K p‖ ∂annulusParamMeasure) (fun j _=>?_)).trans ?_
    · rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg (j+1) n ξ)]
      exact h1 j
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (integral_nonneg fun _=>norm_nonneg _)
  · intro ξ
    unfold annularTail
    simp_rw [actual_shiftedOffset_fourier hmK hK S l _ hf ξ,dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ]
    exact (actual_shiftedOffset_symbol_tendsto hmK hK hZero S l ξ).mul_const (𝓕 f ξ)

lemma actual_doubleOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>∑h∈centeredOffsets n,doubleLocalizedTail K S h l f x) atTop
      (𝓝 (3*annularTail K S l f x)):=by
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  simp_rw [doubleLocalizedTail_original_eq hmK hK S _ l hB,Finset.sum_sub_distrib,←Finset.mul_sum]
  change Tendsto (fun n=>4*summedOffsetTail K S l n f x-shiftedOffsetTail K S l n f x) _ _
  have h:=((actual_summedOffset_tendsto hmK hK hZero S l hf x).const_mul (4:ℂ)).sub
    (actual_shiftedOffset_tendsto hmK hK hZero S l hf x)
  convert h using 1
  ring
end
end R324

end

/-! ## R324.ActualGaugeLimitLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}{X:Type*}[MeasurableSpace X]
lemma pathNorm_pow_max (q lam p:ℝ)(a:Time N→ℂ)(hp:0<p):
    (pathNorm 0 q lam a)^p=finiteMaxPower a p:=by
  unfold pathNorm longGaugeSq
  rw [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,finiteMaxSq_rpow_eq _ hp]
lemma pathNorm_pow_var (q lam p:ℝ)(a:Time N→ℂ):
    (pathNorm 1 q lam a)^p=(finiteVariationPower a q)^(p/q):=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (1:Fin 3)≠0),if_pos rfl,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
  congr 1
  ring
lemma pathNorm_pow_jump (q lam p:ℝ)(a:Time N→ℂ):
    (pathNorm 2 q lam a)^p=(ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞))^(p/2):=by
  rw [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
lemma actual_gauge_path_ae_limit (μ:Measure X)(kind:Fin 3)(a:ℕ→X→Time N→ℂ)(b:X→Time N→ℂ)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {p q lam:ℝ}(hp:0<p)(hq:2<q)(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,(∫⁻x,pathNorm kind q lam (a n x)^p ∂μ)≤B):
    (∫⁻x,pathNorm kind q lam (b x)^p ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,pathNorm kind q lam (b x)^p≤liminf (fun n=>pathNorm kind q lam (a n x)^p) atTop:=by
    filter_upwards [h] with x hx
    fin_cases kind
    · change pathNorm 0 q lam (b x)^p≤_
      change _≤liminf (fun n=>pathNorm 0 q lam (a n x)^p) _
      simp_rw [pathNorm_pow_max _ _ _ _ hp]
      apply finiteMaxPower_le
      intro i
      have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (hx i).norm)
      rw [←hT.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n=>finiteMaxPower_ge (a n x) p i)
    · change pathNorm 1 q lam (b x)^p≤liminf (fun n=>pathNorm 1 q lam (a n x)^p) atTop
      simp_rw [pathNorm_pow_var]
      unfold finiteVariationPower
      have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
      obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑i∈S,ENNReal.ofReal (‖b x i.2-b x i.1‖^q))
      conv_lhs=>rw [←Finset.sup'_eq_sup hn,he]
      have hT:Tendsto (fun n=>(∑i∈S,ENNReal.ofReal (‖a n x i.2-a n x i.1‖^q))^(p/q)) atTop
          (𝓝 ((∑i∈S,ENNReal.ofReal (‖b x i.2-b x i.1‖^q))^(p/q))):=by
        apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        exact tendsto_finsetSum _ (fun i hi=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const (by linarith:0≤q)).continuousAt.tendsto.comp ((hx i.2).sub (hx i.1)).norm))
      rw [←hT.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n=>ENNReal.rpow_le_rpow
        (finiteVariationPower_ge (a:=a n x) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity))
    · change pathNorm 2 q lam (b x)^p≤liminf (fun n=>pathNorm 2 q lam (a n x)^p) atTop
      simp_rw [pathNorm_pow_jump]
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) hx lam] with n hn
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact mul_le_mul_right (by exact_mod_cast hn) _
  refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>(pathNorm_measurable _ _ _ _ (ha n)).pow_const _)).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall hBound)).trans_eq (liminf_const _)
lemma pathNorm_scale (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ){c:ℝ}(hc:0<c)(hq:2<q):
    pathNorm kind q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm kind q lam a:=by
  fin_cases kind
  · change pathNorm 0 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 0 q lam a
    simp_rw [pathNorm_max]
    unfold finiteMaxPower
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,Real.rpow_one,ENNReal.ofReal_mul hc.le]
    -- nonempty finite sup commutes with a positive multiplier
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      exact mul_le_mul_right (Finset.le_sup (f:=fun i=>ENNReal.ofReal ‖a i‖) hi) _
    · obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Time N)) (fun i=>ENNReal.ofReal ‖a i‖)
      rw [←Finset.sup'_eq_sup Finset.univ_nonempty,he]
      exact Finset.le_sup (f:=fun i=>ENNReal.ofReal c*ENNReal.ofReal ‖a i‖) hi
  · change pathNorm 1 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 1 q lam a
    simp_rw [pathNorm_var _ _ _ hq]
    unfold finiteVariation
    rw [finiteVariationPower_smul a hc.le (by linarith:0≤q),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ←ENNReal.ofReal_rpow_of_nonneg hc.le (by linarith:0≤q),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp [ne_of_gt (by linarith:0<q)],ENNReal.rpow_one]
  · change pathNorm 2 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 2 q lam a
    simp_rw [pathNorm_jump,finiteJumpCount_smul a hc,show c*lam/c=lam by field_simp]
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),←Real.rpow_natCast,←Real.rpow_mul hc.le,
      show (2:ℕ)*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
end
end R324

end

/-! ## R324.ActualProbabilityShiftLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
lemma actual_probability_integral_power {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (g:Y→ℂ)(hg:Measurable g){p:ℝ}(hp:1≤p):
    ENNReal.ofReal (‖∫y,g y ∂ν‖^p)≤∫⁻y,ENNReal.ofReal (‖g y‖^p) ∂ν:=by
  let F:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖g y‖
  have hN:ENNReal.ofReal ‖∫y,g y ∂ν‖≤∫⁻y,F y ∂ν:=by
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm g).trans_eq (lintegral_congr fun y=>(ofReal_norm _).symm)
  have hP:0≤p:=by linarith
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]
  refine (ENNReal.rpow_le_rpow hN hP).trans ?_
  have h:=lintegral_prob_power_le ν F hg.norm.ennreal_ofReal hp
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]
  exact h
theorem actual_probability_translation_Lp {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (z:Y→Plane)(hz:Measurable z){f:Plane→ℂ}(hmf:Measurable f){p:ℝ}(hp:1≤p):
    (∫⁻x,ENNReal.ofReal (‖∫y,f (x-z y) ∂ν‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=by
  refine (lintegral_mono (fun x=>actual_probability_integral_power ν (fun y=>f (x-z y))
    (hmf.comp (measurable_const.sub hz)) hp)).trans ?_
  have hM:Measurable (fun z':Plane×Y=>ENNReal.ofReal (‖f (z'.1-z z'.2)‖^p)):=
    ((hmf.comp (measurable_fst.sub (hz.comp measurable_snd))).norm.pow_const p).ennreal_ofReal
  rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
  have he:∀y:Y,(∫⁻x:Plane,ENNReal.ofReal (‖f (x-z y)‖^p))=∫⁻x:Plane,ENNReal.ofReal (‖f x‖^p):=by
    intro y
    have hMap:Measure.map (fun x:Plane=>x-z y) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z y)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const p).ennreal_ofReal (show Measurable (fun x:Plane=>x-z y) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  simp_rw [he]
  simp
theorem actual_inputMollified_Lp_contraction {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ){p:ℝ}(hp:1≤p):
    (∫⁻x,ENNReal.ofReal (‖inputMollified f n x‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=by
  simp_rw [inputMollified_eq_prob]
  refine (actual_probability_translation_Lp (inputBumpMeasure n) id measurable_id (inputCutoff_measurable hmf n) hp).trans ?_
  apply lintegral_mono
  intro x
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1) <;> simp [hx,Real.zero_rpow (by linarith:0<p).ne']
end
end R324

end

/-! ## R324.ActualAnnularTailAtomLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma actual_longAtom_class_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:FourierFunctionClass f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let a:=fun n x i=>∑h∈centeredOffsets n,doubleLocalizedTail K S h (l i) f x
  let b:=fun x i=>(3:ℝ)•annularTail K S (l i) f x
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>Finset.measurable_sum _ (fun h _=>
    (doubleLocalizedTotal_boundedData hmK hK (S.filter fun j=>l i≤j) h hB).1)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=by
    apply Eventually.of_forall
    intro x i
    simpa [a,b,Complex.real_smul] using actual_doubleOffset_tendsto hmK hK hZero S (l i) hf x
  have h:=actual_gauge_path_ae_limit volume kind a b hma hAE (p:=p) (q:=q) (lam:=3*lam)
    (by linarith) hq (by positivity) _ (fun n=>actual_doubleSummedOffset_Lp hmK hK hZero m hLA hAtom kind S (centeredOffsets n) l hl hB hp hq (by positivity))
  refine (lintegral_mono (fun x=>?_)).trans h
  unfold b
  rw [pathNorm_scale kind q lam _ (by norm_num:0<(3:ℝ)) hq]
  exact ENNReal.rpow_le_rpow (le_mul_of_one_le_left' (by norm_num)) (by linarith)
lemma annularTail_measurable_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hmf:Measurable f):Measurable (annularTail K S l f):=
  Finset.measurable_sum _ (fun j _=>actualAnnulusAt_measurable hmK hK _ hmf)
lemma annularTail_actual_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(l:ℤ)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f){M:ℝ}(hM:∀n x,‖g n x‖≤M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>annularTail K S l (g n) x) atTop (𝓝 (annularTail K S l f x)):=by
  letI:SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>dyadicAnnulusOperator K j (g n) x) atTop (𝓝 (dyadicAnnulusOperator K j f x)):=by
    intro j
    exact actual_shiftConvolution_ae_limit annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) g f hmg hmf hM hLim
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  unfold annularTail dyadicAnnuliSum
  exact tendsto_finsetSum _ (fun j _=>hx j)

/-- Genuine cancellation atom bound on arbitrary bounded integrable
data, every finite strict list of dyadic truncation labels. -/
theorem actual_longAtom_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hB n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hB n
  let a:=fun n x i=>annularTail K S (l i) (g n) x
  let b:=fun x i=>annularTail K S (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>annularTail_measurable_actual hmK hK S (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>annularTail_actual_ae_limit hmK hK S (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hB))
  refine actual_gauge_path_ae_limit volume kind a b hma hAE (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_longAtom_class_Lp hmK hK hZero m hLA hAtom kind S l hl
    (fourierFunction_schwartz (inputMollifiedSchwartz hmf hB n)) hp hq hlam).trans
    (mul_le_mul_right (actual_inputMollified_Lp_contraction hmf n (p:=p) hp.le) _)
end
end R324

end

/-! ## R324.ActualShortSummedOffsetsLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortOffsetSumInput (H:Finset ℤ)(j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈H,heatDifference (j-h) f x
def shortVectorRoot (K:Circle→ℂ)(S:Finset ℤ)(f:ℤ→Plane→ℂ)(x:Plane):ℝ≥0∞:=
  (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (f j) x)^2)^(1/2:ℝ)
lemma shortVectorRoot_measurable {K:Circle→ℂ}(hmK:Measurable K)(S:Finset ℤ){f:ℤ→Plane→ℂ}(hf:∀j,Measurable (f j)):
    Measurable (shortVectorRoot K S f):=
  (Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ (hf j)).pow_const (2:ℕ))).pow_const _
lemma shortVectorRoot_eq_real {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)
    {f:ℤ→Plane→ℂ}(hf:∀j,BoundedData volume (f j))(x:Plane):
    shortVectorRoot K S f x=ENNReal.ofReal (Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (f j) x).toReal^2)):=by
  unfold shortVectorRoot
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite hmK hK _ (hf j) x)]

theorem shortVectorRoot_summed_offsets_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S H:Finset ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    shortVectorRoot K S (fun j=>shortOffsetSumInput H j f) x≤
      ∑h∈H,shortVectorRoot K S (fun j=>heatDifference (j-h) f) x:=by
  let a:=fun (h j:ℤ)=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (shortOffsetSumInput H j f) x).toReal
  have hfH:∀j,BoundedData volume (shortOffsetSumInput H j f):=fun j=>BoundedData.sum_plane _ _ (fun h=>hf.heatDifference _)
  have hPt:∀j,b j≤∑h∈H,a h j:=by
    intro j
    have hFin:(∑h∈H,shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)≠⊤:=
      ENNReal.sum_ne_top.mpr (fun h _=>shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)
    have hh:=ENNReal.toReal_mono hFin (shortAbsAmplitude_sum hmK hK ((2:ℝ)^j) H (fun h=>heatDifference (j-h) f) (fun h=>hf.heatDifference _) x)
    rw [ENNReal.toReal_sum (fun h _=>shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)] at hh
    exact hh
  have hTri:=finite_l2_triangle (J:=↥S) H (fun h j=>a h j.val)
  have he:(∑j:↥S,(∑h∈H,a h j.val)^2)=∑j∈S,(∑h∈H,a h j)^2:=Finset.sum_attach S (fun j:ℤ=>(∑h∈H,a h j)^2)
  have he2:∀h,(∑j:↥S,(a h j.val)^2)=∑j∈S,(a h j)^2:=fun h=>Finset.sum_attach S (fun j:ℤ=>(a h j)^2)
  rw [he] at hTri
  simp_rw [he2] at hTri
  have hReal:Real.sqrt (∑j∈S,(b j)^2)≤∑h∈H,Real.sqrt (∑j∈S,(a h j)^2):=by
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ ENNReal.toReal_nonneg (hPt j) 2))).trans hTri
  rw [shortVectorRoot_eq_real hmK hK S hfH]
  simp_rw [shortVectorRoot_eq_real hmK hK S (fun j=>hf.heatDifference _)]
  unfold a b at hReal
  refine (ENNReal.ofReal_le_ofReal hReal).trans_eq ?_
  exact ENNReal.ofReal_sum_of_nonneg (fun h _=>Real.sqrt_nonneg _)

theorem actual_short_summed_offsets_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S H:Finset ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,(shortVectorRoot K S (fun j=>shortOffsetSumInput H j f) x)^p)^(1/p)≤
      (shortDecayC p)^(1/p)*shortRootBudget m (shortDecayExponent p/p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let F:=fun h:ℤ=>shortVectorRoot K S (fun j=>heatDifference (j-h) f)
  have hmF:∀h,Measurable (F h):=fun h=>shortVectorRoot_measurable hmK S (fun j=>heatDifference_measurable_actual _ hf.1)
  have hP:=positiveMoment_mono volume (s:=p) (by linarith) (shortVectorRoot_summed_offsets_le hmK hK S H hf)
  have hS:=positiveMoment_finset_sum volume (s:=p) (by linarith) H F hmF
  have h:=hP.trans hS
  simp only [positiveMoment,if_pos (le_of_lt hp)] at h
  refine h.trans ?_
  have hB:∀h, (∫⁻x,(F h x)^p)^(1/p)≤(shortDecayC p)^(1/p)*(shortOffsetFactor m h)^(shortDecayExponent p/p)*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    intro h
    have hh:=actual_short_offset_interpolated_Lp hmK hK hZero m hA hAtom S h hf hp
    have hh2: (∫⁻x,(F h x)^p)≤ shortDecayC p*(shortOffsetFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
      unfold F shortVectorRoot
      simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
      exact hh
    refine (ENNReal.rpow_le_rpow hh2 (by positivity:0≤1/p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul]
    congr 2
    ring
  refine (Finset.sum_le_sum (fun h _=>hB h)).trans ?_
  rw [←Finset.sum_mul,←Finset.mul_sum]
  exact mul_le_mul_left (mul_le_mul_right (short_offset_power_sum m H (div_pos (shortDecayExponent_pos hp) (by linarith))) _) _
end
end R324

end

/-! ## R324.ActualShortOffsetExhaustionLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma heat_difference_telescopes_actual (j:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):
    ∑k∈Finset.range n,heatDifference (j+(k:ℤ)) f x=
      heatConvolution (heatScale j) f x-heatConvolution (heatScale (j+(n:ℤ))) f x:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,heatDifference]
    push_cast
    ring
lemma actual_shortOffsetSumInput_telescopes (j:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):
    shortOffsetSumInput (centeredOffsets n) j f x=
      heatConvolution (heatScale (j-(n:ℤ))) f x-heatConvolution (heatScale (j+(n:ℤ)+1)) f x:=by
  unfold shortOffsetSumInput centeredOffsets
  rw [Finset.sum_image (fun a _ b _ he=>by omega)]
  have he:∀k:ℕ,j-((n:ℤ)-(k:ℤ))=j-(n:ℤ)+(k:ℤ):=by intro k;ring
  simp_rw [he]
  rw [heat_difference_telescopes_actual]
  push_cast
  rw [show j-(n:ℤ)+(2*(n:ℤ)+1)=j+(n:ℤ)+1 by ring]
lemma actual_shortOffsetSumInput_uniform (j:ℤ)(n:ℕ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hB:∀x,‖f x‖≤M)(x:Plane):
    ‖shortOffsetSumInput (centeredOffsets n) j f x‖≤2*M:=by
  rw [actual_shortOffsetSumInput_telescopes]
  exact (norm_sub_le _ _).trans (by
    have h1:=heatConvolution_bound (heatScale (j-(n:ℤ))) hmf hB x
    have h2:=heatConvolution_bound (heatScale (j+(n:ℤ)+1)) hmf hB x
    linarith)
lemma FourierFunctionClass.shortSum (H:Finset ℤ)(j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (shortOffsetSumInput H j f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.heatDifference _)
lemma FourierFunctionClass.circular {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (circularConvolution K R f):=
  hf.shift circleProb hmK hK (circularShift_measurable _)
lemma actual_shortOffsetSum_fourier (j:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (shortOffsetSumInput (centeredOffsets n) j f) ξ=
      ((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℝ)*𝓕 f ξ:=by
  unfold shortOffsetSumInput
  rw [actual_fourier_sum _ _ (fun h _=>(hf.heatDifference _).integrable)]
  simp_rw [actual_heatDifference_fourier _ hf ξ]
  rw [←Finset.sum_mul,←Complex.ofReal_sum,centeredOffsets_telescopes]
lemma actual_short_circular_offset_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(j:ℤ)(R:ℝ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>circularConvolution K R (shortOffsetSumInput (centeredOffsets n) j f) x) atTop
      (𝓝 (circularConvolution K R f x)):=by
  let g:=fun n=>circularConvolution K R (shortOffsetSumInput (centeredOffsets n) j f)
  let B:=∫z,‖K z‖ ∂circleProb
  have he:∀n ξ,𝓕 (g n) ξ=circularSymbol K R ξ*
     (((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℝ)*𝓕 f ξ):=by
    intro n ξ
    unfold g circularConvolution circularSymbol
    rw [actual_shiftConvolution_fourier _ hmK hK (circularShift_measurable _) (hf.shortSum _ _).continuous.measurable (hf.shortSum _ _).integrable,actual_shortOffsetSum_fourier _ _ hf]
  have heF:∀ξ,𝓕 (circularConvolution K R f) ξ=circularSymbol K R ξ*𝓕 f ξ:=by
    intro ξ
    exact actual_shiftConvolution_fourier _ hmK hK (circularShift_measurable _) hf.continuous.measurable hf.integrable ξ
  apply actual_fourier_dominated_pointwise_limit g _ (fun n=>(hf.shortSum _ _).circular hmK hK R)
    (hf.circular hmK hK R) (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg j n ξ)]
    calc
      _≤‖circularSymbol K R ξ‖*(1*‖𝓕 f ξ‖):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (centeredOffsets_prefactor_le_one j n ξ) (norm_nonneg _)) (norm_nonneg _)
      _≤_:=by rw [one_mul];exact mul_le_mul_of_nonneg_right (shiftMultiplier_bound _ ξ) (norm_nonneg _)
  · intro ξ
    simp_rw [he,heF]
    by_cases hξ:ξ=0
    · subst ξ
      simp [circularSymbol_at_zero,hZero]
    · have ht:Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
        simpa using (heatPhi_left_tendsto j ξ).sub (heatPhi_right_tendsto j hξ)
      have hC:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
      simpa using (hC.mul_const (𝓕 f ξ)).const_mul (circularSymbol K R ξ)
lemma actual_short_abs_offset_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(j:ℤ)(R:ℝ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>shortAbsAmplitude K R (shortOffsetSumInput (centeredOffsets n) j f) x) atTop
      (𝓝 (shortAbsAmplitude K R f x)):=by
  obtain ⟨M,hB⟩:=hf.bounded
  have hm:∀n,Measurable (shortOffsetSumInput (centeredOffsets n) j f):=fun n=>(hf.shortSum _ _).continuous.measurable
  have hM:=actual_shortOffsetSumInput_uniform j
  have he:∀n,shortAbsAmplitude K R (shortOffsetSumInput (centeredOffsets n) j f) x=
      ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,‖circularConvolution K (R*t) (shortOffsetSumInput (centeredOffsets n) j f) x‖):=
    fun n=>shortAbsAmplitude_eq_integral hmK hK R (hm n) (hM n hf.continuous.measurable hB) x
  simp_rw [he,shortAbsAmplitude_eq_integral hmK hK R hf.continuous.measurable hB x]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>2*M*(∫z,‖K z‖ ∂circleProb))
  · intro n
    exact ((circularConvolution_joint_measurable hmK (hm n)).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun t=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact shiftConvolution_bound circleProb K _ _ hK (circularShift_measurable _) (hm n) (hM n hf.continuous.measurable hB) x
  · exact Eventually.of_forall fun t=>(actual_short_circular_offset_limit hmK hK hZero j (R*t) hf x).norm
end
end R324

end

/-! ## R324.ActualShortAbsoluteAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def shortAbsoluteNormC (m:ℕ)(p:ℝ):ℝ≥0∞:=
  (shortDecayC p)^(1/p)*shortRootBudget m (shortDecayExponent p/p)
lemma shortAbsoluteNormC_finite (m:ℕ){p:ℝ}(hp:1<p):shortAbsoluteNormC m p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortDecayC_finite hp))
    (shortRootBudget_finite m (div_pos (shortDecayExponent_pos hp) (by linarith)))

theorem actual_short_absolute_class_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f){p:ℝ}(hp:1<p):
    (∫⁻x, (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨M,hB⟩:=hf.bounded
  have hM:0≤M:=(norm_nonneg (f 0)).trans (hB 0)
  have hD:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,M,hM,hB⟩
  let F:=fun n x=>(shortVectorRoot K S (fun j=>shortOffsetSumInput (centeredOffsets n) j f) x)^p
  have hm:∀n,Measurable (F n):=fun n=>(shortVectorRoot_measurable hmK _ (fun j=>(hf.shortSum _ _).continuous.measurable)).pow_const _
  have hPoint:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    intro x
    unfold F shortVectorRoot
    have hL:Tendsto (fun n=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (shortOffsetSumInput (centeredOffsets n) j f) x)^2) atTop
        (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)):=by
      apply tendsto_finsetSum
      intro j hj
      have hh:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (actual_short_abs_offset_limit hmK hK hZero j ((2:ℝ)^j) hf x)
      simpa [ENNReal.rpow_natCast,Function.comp_def] using hh
    have hL2:=(ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp hL
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    exact hL2.liminf_eq.ge
  refine (lintegral_mono hPoint).trans ((lintegral_liminf_le hm).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    have hh:=actual_short_summed_offsets_Lp hmK hK hZero m hA hAtom S (centeredOffsets n) hD hp
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    unfold shortAbsoluteNormC
    simpa [F,mul_assoc] using hP
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)

theorem actual_short_absolute_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x, (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hM n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hM n
  have hLim:=actual_inputMollified_ae_tendsto hmf hM
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>shortAbsAmplitude K ((2:ℝ)^j) (g n) x) atTop
      (𝓝 (shortAbsAmplitude K ((2:ℝ)^j) f x)):=
    fun j=>actual_shortAbsAmplitude_ae_limit hmK hK _ g f hmg hmf hBg hM hLim
  let F:=fun n x=>(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (g n) x)^2)^(p/2)
  have hmF:∀n,Measurable (F n):=fun n=>(Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ (hmg n)).pow_const (2:ℕ))).pow_const _
  have hP:∀ᵐx:Plane ∂volume,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [ae_all_iff.mpr hEach] with x hx
    have ht:Tendsto (fun n=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (g n) x)^2) atTop
       (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)):=by
      apply tendsto_finsetSum
      intro j hj
      have hh:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hx j)
      simpa [ENNReal.rpow_natCast,Function.comp_def] using hh
    exact ((ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp ht).liminf_eq.ge
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortAbsoluteNormC m p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    exact (actual_short_absolute_class_Lp hmK hK hZero m hA hAtom S (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hp).trans
      (mul_le_mul_right (actual_inputMollified_Lp_contraction hmf n hp.le) _)
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324

end

/-! ## R324.ActualShortAngularScale -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def angularScale (c:ℝ)(K:Circle→ℂ)(z:Circle):ℂ:=(c:ℂ)*K z
lemma angularScale_measurable {K:Circle→ℂ}(hmK:Measurable K)(c:ℝ):Measurable (angularScale c K):=measurable_const.mul hmK
lemma angularScale_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(c:ℝ):Integrable (angularScale c K) circleProb:=hK.const_mul _
lemma angularScale_zero {K:Circle→ℂ}(hZero:∫z,K z ∂circleProb=0)(c:ℝ):∫z,angularScale c K z ∂circleProb=0:=by
  unfold angularScale
  rw [integral_const_mul,hZero,mul_zero]
lemma shortAngularScale_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb){c:ℝ}(hc:0≤c):
    annularL1 (angularScale c K)=ENNReal.ofReal c*annularL1 K:=by
  unfold annularL1 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [integral_const_mul,ENNReal.ofReal_mul hc]
lemma shortAngularScale_energyL1 {K:Circle→ℂ}(hK:Integrable K circleProb){c:ℝ}(hc:0≤c):
    circularEnergyL1 (angularScale c K)=ENNReal.ofReal (c^2)*circularEnergyL1 K:=by
  unfold circularEnergyL1
  rw [shortAngularScale_annularL1 hK hc,mul_pow,ENNReal.ofReal_pow hc]
  ring
lemma shortAngularScale_energyL2 {K:Circle→ℂ}(hmK:Measurable K){c:ℝ}(hc:0≤c):
    circularEnergyL2 (angularScale c K)=ENNReal.ofReal (c^2)*circularEnergyL2 K:=by
  unfold circularEnergyL2 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul _ (hmK.norm.pow_const (2:ℕ)).ennreal_ofReal]
  ring
lemma shortAngularScale_circular (K:Circle→ℂ)(c R:ℝ)(f:Plane→ℂ)(x:Plane):
    circularConvolution (angularScale c K) R f x=(c:ℂ)*circularConvolution K R f x:=by
  unfold circularConvolution shiftConvolution angularScale
  simp_rw [mul_assoc]
  exact integral_const_mul _ _
lemma shortAngularScale_amplitude {K:Circle→ℂ}(hmK:Measurable K){f:Plane→ℂ}(hmf:Measurable f){c:ℝ}(hc:0≤c)(R:ℝ)(x:Plane):
    shortAbsAmplitude (angularScale c K) R f x=ENNReal.ofReal c*shortAbsAmplitude K R f x:=by
  unfold shortAbsAmplitude
  simp_rw [shortAngularScale_circular,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,ENNReal.ofReal_mul hc]
  have hMe:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  exact lintegral_const_mul _ hMe
lemma shortAngularScale_root {K:Circle→ℂ}(hmK:Measurable K){f:ℤ→Plane→ℂ}(hmf:∀j,Measurable (f j)){c:ℝ}(hc:0≤c)(S:Finset ℤ)(x:Plane):
    shortVectorRoot (angularScale c K) S f x=ENNReal.ofReal c*shortVectorRoot K S f x:=by
  unfold shortVectorRoot
  simp_rw [shortAngularScale_amplitude hmK (hmf _) hc,mul_pow]
  rw [←Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

theorem actual_short_absolute_atom_root {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){a:ℝ}(ha:0<a)(hA:circularEnergyL1 K≤ENNReal.ofReal (a^2))
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal (a^2))(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot K S (fun _=>f))≤
      ENNReal.ofReal a*shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let Q:=angularScale a⁻¹ K
  have hmQ:=angularScale_measurable hmK a⁻¹
  have hA' : circularEnergyL1 Q≤1:=by
    unfold Q
    rw [shortAngularScale_energyL1 hK (inv_nonneg.mpr ha.le)]
    refine (mul_le_mul_right hA _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,inv_mul_cancel₀ ha.ne',one_pow,ENNReal.ofReal_one]
  have hAtom':circularEnergyL2 Q≤(2:ℝ≥0∞)^m:=by
    unfold Q
    rw [shortAngularScale_energyL2 hmK (inv_nonneg.mpr ha.le)]
    refine (mul_le_mul_right hAtom _).trans_eq ?_
    rw [mul_left_comm,←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,inv_mul_cancel₀ ha.ne',one_pow,ENNReal.ofReal_one,mul_one]
  have h:=actual_short_absolute_bounded_Lp hmQ (angularScale_integrable hK _) (angularScale_zero hZero _) m hA' hAtom' S hmf hM hp
  have hP:positiveMoment volume p (shortVectorRoot Q S (fun _=>f))≤
      shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    unfold positiveMoment shortVectorRoot
    rw [if_pos hp.le]
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    refine (ENNReal.rpow_le_rpow h (by positivity:0≤1/p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  have hKQ:K=angularScale a Q:=by
    funext z
    unfold Q angularScale
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
  have he:shortVectorRoot K S (fun _=>f)=fun x=>ENNReal.ofReal a*shortVectorRoot Q S (fun _=>f) x:=by
    conv_lhs=>rw [hKQ]
    funext x
    exact shortAngularScale_root hmQ (fun _=>hmf) ha.le S x
  rw [he,positiveMoment_mul_const volume (by linarith:0<p) _ (shortVectorRoot_measurable hmQ S (fun _=>hmf)),min_eq_left hp.le,ENNReal.rpow_one]
  exact (mul_le_mul_right hP _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualLongAngularScale -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma longAngularScale_annularL2 {K:Circle→ℂ}(hmK:Measurable K){c:ℝ}(hc:0≤c):
    annularL2 (angularScale c K)=ENNReal.ofReal c*annularL2 K:=by
  unfold annularL2 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul _ (hmK.norm.pow_const (2:ℕ)).ennreal_ofReal,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num:0≤(1/2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul hc,
    show (2:ℕ)*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
  ring
lemma longAngularScale_annulus (K:Circle→ℂ)(c R:ℝ)(f:Plane→ℂ)(x:Plane):
    actualAnnulusAt (angularScale c K) R f x=(c:ℂ)*actualAnnulusAt K R f x:=by
  unfold actualAnnulusAt shiftConvolution annulusWeight angularScale
  simp_rw [mul_assoc]
  exact integral_const_mul _ _
lemma longAngularScale_tail (K:Circle→ℂ)(c:ℝ)(S:Finset ℤ)(l:ℤ)(f:Plane→ℂ)(x:Plane):
    annularTail (angularScale c K) S l f x=c•annularTail K S l f x:=by
  unfold annularTail dyadicAnnuliSum
  have he:∀j:ℤ,dyadicAnnulusOperator (angularScale c K) j f x=(c:ℂ)*dyadicAnnulusOperator K j f x:=
    fun j=>longAngularScale_annulus K c ((2:ℝ)^j) f x
  simp_rw [he,←Finset.mul_sum,Complex.real_smul]
lemma actual_longAtom_scaled_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (ENNReal.ofReal A*longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let Q:=angularScale A⁻¹ K
  have hmQ:=angularScale_measurable hmK A⁻¹
  have hA':annularL1 Q≤1:=by
    unfold Q
    rw [shortAngularScale_annularL1 hK (inv_nonneg.mpr hA.le)]
    exact (mul_le_mul_right hLA _).trans_eq (by rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one])
  have hAtom':annularL2 Q≤(2:ℝ≥0∞)^m:=by
    unfold Q
    rw [longAngularScale_annularL2 hmK (inv_nonneg.mpr hA.le)]
    refine (mul_le_mul_right hAtom _).trans_eq ?_
    rw [mul_left_comm,←ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one,mul_one]
  have h:=actual_longAtom_bounded_Lp hmQ (angularScale_integrable hK _) (angularScale_zero hZero _) m hA' hAtom'
    kind S l hl hf hp hq (lam:=lam/A) (by positivity)
  have hKQ:K=angularScale A Q:=by
    funext z
    unfold Q angularScale
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',Complex.ofReal_one,one_mul]
  have he:∀x,pathNorm kind q lam (fun i=>annularTail K S (l i) f x)=
      ENNReal.ofReal A*pathNorm kind q (lam/A) (fun i=>annularTail Q S (l i) f x):=by
    intro x
    conv_lhs=>rw [show lam=A*(lam/A) by field_simp,hKQ]
    simp_rw [longAngularScale_tail]
    exact pathNorm_scale kind q (lam/A) _ hA hq
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  have hm:Measurable (fun x=>pathNorm kind q (lam/A) (fun i=>annularTail Q S (l i) f x)):=
    pathNorm_measurable _ _ _ _ (fun i=>annularTail_measurable_actual hmQ (angularScale_integrable hK _) _ _ hf.1)
  rw [lintegral_const_mul _ (hm.pow_const p)]
  exact (mul_le_mul_right h _).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)];ring)
end
end R324

end

/-! ## R324.ActualLlogLLongLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longAngularCost {n:ℕ}(K:Circle→ℂ):Option (Fin n)→ℝ
  | none=>8
  | some i=>(4*(i.val:ℝ)+5)*angularJumpAtomA K i.val
lemma longAngularCost_nonneg {n:ℕ}(K:Circle→ℂ)(i:Option (Fin n)):0≤longAngularCost K i:=by
  cases i with
  | none=>norm_num [longAngularCost]
  | some i=>unfold longAngularCost;have:=angularJumpAtomA_pos K i.val;positivity
def longAngularUnitCost:ℝ:=8+5*(2*(1+(Real.log 2)⁻¹)+64)
lemma longAngularCost_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hMod:orliczModular circleProb K 1≤1)(n:ℕ):
    ∑i:Option (Fin n),longAngularCost K i≤longAngularUnitCost:=by
  rw [Fintype.sum_option]
  change 8+∑i:Fin n,(4*(i.val:ℝ)+5)*angularJumpAtomA K i.val≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>(4*(m:ℝ)+5)*angularJumpAtomA K m)]
  have h:=angularJumpAtom_weighted_sum hmK hK (hMod.trans_lt ENNReal.one_lt_top) n
  have hM:(orliczModular circleProb K 1).toReal≤1:=by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hMod
  have hCoef:0≤2*(1+(Real.log 2)⁻¹):=by have:=Real.log_pos (by norm_num:1<(2:ℝ));positivity
  have hBudget:=h.trans (add_le_add_left (show 2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal≤2*(1+(Real.log 2)⁻¹) from
     (mul_le_mul_of_nonneg_left hM hCoef).trans_eq (mul_one _)) _)
  calc
    _≤8+∑m∈Finset.range n,5*((m+1:ℝ)*angularJumpAtomA K m):=by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro m hm
      have hm0:0≤(m:ℝ):=by positivity
      have hA:0≤angularJumpAtomA K m:=(angularJumpAtomA_pos K m).le
      nlinarith
    _=8+5*∑m∈Finset.range n,(m+1:ℝ)*angularJumpAtomA K m:=by rw [Finset.mul_sum]
    _≤_:=add_le_add_right (mul_le_mul_of_nonneg_left hBudget (by norm_num)) _
def longLlogLNormMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  pathSumLoss kind p*(ENNReal.ofReal longAngularUnitCost*longAtomNormC kind p q)^p
lemma longLlogLNormMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):longLlogLNormMomentC kind p q≠⊤:=by
  unfold longLlogLNormMomentC
  exact ENNReal.mul_ne_top (pathSumLoss_finite kind hp) (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (longAtomNormC_finite kind hp hq)))
lemma actual_angularPiece_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {n:ℕ}(i:Option (Fin n))(kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun k=>annularTail (angularPiece K i) S (l k) f x))^p)≤
      (ENNReal.ofReal (longAngularCost K i)*longAtomNormC kind p q)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  cases i with
  | none=>
    have hmE:=angularLowBand_measurable hmK
    have h:=actual_longAtom_scaled_Lp (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
      (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num) (angularJumpLow_cost_bounds hmK hK).1
      (angularJumpLow_cost_bounds hmK hK).2 kind S l hl hf hp hq hlam
    simpa [angularPiece,longAngularCost] using h
  | some i=>
    have hmE:=angularDyadicBand_measurable hmK i.val
    have h:=actual_longAtom_scaled_Lp (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
      (angularAtom_zero hK hmE) (4*i.val+4) (angularJumpAtomA_pos K i.val) (angularJumpAtom_cost_bounds hmK hK i.val).1
      (angularJumpAtom_cost_bounds hmK hK i.val).2 kind S l hl hf hp hq hlam
    refine h.trans_eq ?_
    unfold longAngularCost
    have hh:0≤4*(i.val:ℝ)+5:=by positivity
    rw [ENNReal.ofReal_mul hh,ENNReal.ofReal_add (by positivity:0≤4*(i.val:ℝ)) (by norm_num),
      ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    push_cast
    congr 2
    ring
theorem actual_longLlogL_class_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:FourierFunctionClass f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  let C:=longAtomNormC kind p q
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  refine actual_gauge_path_ae_limit volume kind
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (Eventually.of_forall fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x)
    (by linarith) hq hlam _ (fun n=>?_)
  let a:=fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x
  let c:=fun i:Option (Fin n)=>ENNReal.ofReal (longAngularCost K i)*C*J^(1/p)
  have hc:∀i,c i≠⊤:=fun i=>ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (longAtomNormC_finite kind hp hq))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundedData_power_finite hB hp))
  have hm:∀i k,Measurable (fun x=>a i x k):=fun i k=>(hf.annularTail
    (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable
  have hBudget:∀i u,0<u→(∫⁻x,pathNorm kind q u (a i x)^p)≤(c i)^p:=by
    intro i u hu
    unfold a c
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
    exact actual_angularPiece_Lp hmK hK i kind S l hl hB hp hq hu
  have h:=actual_pathSumReceiver_Lp volume a hm kind c hc hp hq hlam hBudget
  have he:∀x i,∑j:Option (Fin n),a j x i=annularTail (angularAtom K (angularCutoff K n)) S (l i) f x:=
    fun x i=>(actual_annularTail_cutoff_eq hmK hK S (l i) n hf x).symm
  simp_rw [he] at h
  refine h.trans ?_
  have hSum:∑i:Option (Fin n),c i≤ENNReal.ofReal longAngularUnitCost*C*J^(1/p):=by
    unfold c
    rw [←Finset.sum_mul,←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun i _=>longAngularCost_nonneg K i)]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (longAngularCost_sum hmK hK hMod n)) _) _
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hSum (by linarith:0≤p)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  unfold longLlogLNormMomentC C J
  ring

theorem actual_longLlogL_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hB n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hB n
  let a:=fun n x i=>annularTail K S (l i) (g n) x
  let b:=fun x i=>annularTail K S (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>annularTail_measurable_actual hmK hK S (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>annularTail_actual_ae_limit hmK hK S (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hB))
  refine actual_gauge_path_ae_limit volume kind a b hma hAE (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_longLlogL_class_Lp hmK hZero hMod kind S l hl
    (fourierFunction_schwartz (inputMollifiedSchwartz hmf hB n)) hp hq hlam).trans
    (mul_le_mul_right (actual_inputMollified_Lp_contraction hmf n (p:=p) hp.le) _)
end
end R324

end

/-! ## R324.ActualShortAngularAtomsLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortLinearNormC (p:ℝ):ℝ≥0∞:=(shortDecayC p)^(1/p)*(8+shortRootBudget 0 (shortDecayExponent p/p))
lemma shortLinearNormC_finite {p:ℝ}(hp:1<p):shortLinearNormC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortDecayC_finite hp))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,shortRootBudget_finite 0 (div_pos (shortDecayExponent_pos hp) (by linarith))⟩)
lemma shortAbsoluteNormC_linear (m:ℕ)(p:ℝ):shortAbsoluteNormC m p≤
    (m+1:ℕ)*shortLinearNormC p:=by
  unfold shortAbsoluteNormC shortLinearNormC
  rw [←mul_left_comm]
  apply mul_le_mul_right
  unfold shortRootBudget
  push_cast
  simp only [mul_zero,add_zero]
  let a:ℝ≥0∞:=(1-ENNReal.ofReal (1/2:ℝ)^(shortDecayExponent p/p))⁻¹
  let b:ℝ≥0∞:=(1-circularEnergyRatio^(shortDecayExponent p/p))⁻¹
  change a+8*(m:ℝ≥0∞)+b≤((m:ℝ≥0∞)+1)*(8+(a+b))
  rw [add_mul,mul_add,one_mul,mul_comm (m:ℝ≥0∞) 8]
  calc
    _=8*(m:ℝ≥0∞)+(a+b):=by ring
    _≤8*(m:ℝ≥0∞)+(m:ℝ≥0∞)*(a+b)+(8+(a+b)):=add_le_add (le_self_add) (le_add_self)
lemma actual_short_absolute_atom_ENNReal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(a:ℝ≥0∞)(ha:a≠0)(hat:a≠⊤)
    (hA:circularEnergyL1 K≤a^2)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*a^2)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot K S (fun _=>f))≤
      a*shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  have he:ENNReal.ofReal (a.toReal^2)=a^2:=by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hat]
  simpa only [ENNReal.ofReal_toReal hat] using actual_short_absolute_atom_root hmK hK hZero m
    (ENNReal.toReal_pos ha hat) (by rwa [he]) (by rwa [he]) S hmf hM hp

theorem actual_lowBand_short_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularLowBand K)) S (fun _=>f))≤
      4*shortLinearNormC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:=angularLowBand_measurable hmK
  have hmQ:=angularAtom_measurable hmK hmE
  have hQ:=angularAtom_integrable hK hmE
  have hz:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
  have hBand:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hBand
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (ha.trans hμ) 2).trans_eq (mul_one _)
  have hL2:circularEnergyL1 Q≤(4:ℝ≥0∞)^2:=by
    unfold circularEnergyL1
    exact (mul_le_mul_right (pow_le_pow_left' hL 2) 4).trans_eq (by norm_num)
  have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^0*(4:ℝ≥0∞)^2:=by
    refine (angularAtom_circularL2 hK hmE (by norm_num:0≤(1:ℝ)) hBand).trans ?_
    simp only [one_pow,ENNReal.ofReal_one,mul_one]
    apply (mul_le_mul_right hμ _).trans_eq
    norm_num
  have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz 0 4 (by norm_num) (by norm_num) hL2 hA S hmf hM hp
  exact h.trans (mul_le_mul_left (mul_le_mul_right (by simpa using shortAbsoluteNormC_linear 0 p) _) _)

theorem actual_dyadicBand_short_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K m)) S (fun _=>f))≤
      32*shortLinearNormC p*(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+((2:ℝ≥0∞)⁻¹)^m)*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  let d:=((2:ℝ≥0∞)⁻¹)^m
  let C:=shortLinearNormC p
  have haT:a≠⊤:=ENNReal.ofReal_ne_top
  have hd0:d≠0:=pow_ne_zero _ (by norm_num)
  have hdT:d≠⊤:=ENNReal.pow_ne_top (by norm_num)
  have hmE:=angularDyadicBand_measurable hmK m
  have hmQ:=angularAtom_measurable hmK hmE
  have hQ:=angularAtom_integrable hK hmE
  have hz:=angularAtom_zero hK hmE
  have hL:circularEnergyL1 Q≤(4*a)^2:=by
    unfold circularEnergyL1
    refine (mul_le_mul_right (pow_le_pow_left' (dyadicBand_annularL1 hK hmK m) 2) 4).trans_eq ?_
    unfold a
    ring
  by_cases hAct:angularDyadicActive K m
  · have haP:a≠0:=by
      have hB:=dyadicBand_lower hK hmK m
      have hMass:circleProb E≠0:=ne_of_gt ((ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))).trans_le hAct)
      exact ne_of_gt (pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hMass) |>.trans_le hB)
    have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^(4*m+6)*(4*a)^2:=
      (active_angular_circular_ratio hmK hK m hAct).trans (mul_le_mul_right (pow_le_pow_left' (le_mul_of_one_le_left' (by norm_num)) 2) _)
    have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz (4*m+6) (4*a) (mul_ne_zero (by norm_num) haP)
      (ENNReal.mul_ne_top (by norm_num) haT) hL hA S hmf hM hp
    refine h.trans (mul_le_mul_left ?_ _)
    calc
      _≤(4*a)*((4*m+7:ℕ)*C):=mul_le_mul_right (by simpa only [C,show 4*m+6+1=4*m+7 by omega] using shortAbsoluteNormC_linear (4*m+6) p) _
      _=4*((4*m+7:ℕ):ℝ≥0∞)*a*C:=by ring
      _≤32*((m+1:ℕ):ℝ≥0∞)*a*C:=by
        apply mul_le_mul_left (mul_le_mul_left _ _) _
        push_cast
        calc
          _=16*(m:ℝ≥0∞)+28:=by ring
          _≤32*(m:ℝ≥0∞)+32:=add_le_add (mul_le_mul_left (by norm_num) _) (by norm_num)
          _=_:=by ring
      _=32*C*(((m+1:ℕ):ℝ≥0∞)*a):=by ring
      _≤_:=mul_le_mul_right le_self_add _
  · let b:=4*a+8*d
    have hb:b≠0:=ne_of_gt ((pos_of_ne_zero (mul_ne_zero (by norm_num) hd0)).trans_le le_add_self)
    have hbT:b≠⊤:=ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) haT,ENNReal.mul_ne_top (by norm_num) hdT⟩
    have hB:circularEnergyL1 Q≤b^2:=hL.trans (pow_le_pow_left' le_self_add 2)
    have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^0*b^2:=by
      rw [pow_zero,one_mul]
      refine (rare_angular_circular_budget hmK hK m hAct).trans ?_
      have he:64*((2:ℝ≥0∞)⁻¹)^(2*m)=(8*d)^2:=by unfold d;rw [mul_pow,←pow_mul,mul_comm 2 m];norm_num
      rw [he]
      exact pow_le_pow_left' le_add_self 2
    have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz 0 b hb hbT hB hA S hmf hM hp
    refine h.trans (mul_le_mul_left ?_ _)
    calc
      _≤b*C:=mul_le_mul_right (by simpa [C] using shortAbsoluteNormC_linear 0 p) _
      _=(4*a+8*d)*C:=rfl
      _≤(32*(((m+1:ℕ):ℝ≥0∞)*a)+32*d)*C:=by
        apply mul_le_mul_left
        apply add_le_add
        · calc
            _≤32*a:=mul_le_mul_left (by norm_num) _
            _≤_:=mul_le_mul_right (le_mul_of_one_le_left' (by simp)) _
        · exact mul_le_mul_left (by norm_num) _
      _=_:=by ring
end
end R324

end

/-! ## R324.ActualShortAngularLinearity -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma circularConvolution_kernel_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    circularConvolution (K+L) R f x=circularConvolution K R f x+circularConvolution L R f x:=by
  have hi:∀Q:Circle→ℂ,Integrable Q circleProb→Integrable (fun z=>Q z*f (x-circularShift R z)) circleProb:=by
    intro Q hQ
    simpa only [mul_comm,Function.comp_apply] using hQ.bdd_mul_uniform (hmf.comp (measurable_const.fun_sub (circularShift_measurable R))).aestronglyMeasurable ⟨M,fun z=>hM _⟩
  unfold circularConvolution shiftConvolution
  simp only [Pi.add_apply,add_mul]
  exact integral_add (hi _ hK) (hi _ hL)
lemma shortAbsAmplitude_kernel_add {K L:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmL:Measurable L)(hL:Integrable L circleProb)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude (K+L) R f x≤ shortAbsAmplitude K R f x+shortAbsAmplitude L R f x:=by
  unfold shortAbsAmplitude
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  rw [←lintegral_add_left hm]
  apply lintegral_mono
  intro t
  dsimp only
  rw [circularConvolution_kernel_add hK hL _ hmf hM]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
lemma shortAbsAmplitude_finite_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude K R f x≠⊤:=by
  rw [shortAbsAmplitude_eq_integral hmK hK R hmf hM]
  exact ENNReal.ofReal_ne_top
lemma shortVectorRoot_eq_real_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortVectorRoot K S (fun _=>f) x=ENNReal.ofReal (Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x).toReal^2)):=by
  unfold shortVectorRoot
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite_bounded hmK hK _ hmf hM x)]
lemma shortAbsAmplitude_kernel_sum {I:Type*}(T:Finset I)(K:I→Circle→ℂ)
    (hmK:∀i,Measurable (K i))(hK:∀i,Integrable (K i) circleProb)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude (fun z=>∑i∈T,K i z) R f x≤∑i∈T,shortAbsAmplitude (K i) R f x:=by
  induction T using Finset.induction_on with
  | empty=>simp [shortAbsAmplitude,circularConvolution,shiftConvolution]
  | @insert i T hi ih=>
    simp only [Finset.sum_insert hi]
    exact (shortAbsAmplitude_kernel_add (hmK i) (hK i) (Finset.measurable_sum _ (fun j _=>hmK j))
      (integrable_finsetSum _ (fun j _=>hK j)) _ hmf hM x).trans (add_le_add_right ih _)
theorem shortVectorRoot_kernel_sum_le {I:Type*}(T:Finset I)(K:I→Circle→ℂ)
    (hmK:∀i,Measurable (K i))(hK:∀i,Integrable (K i) circleProb)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortVectorRoot (fun z=>∑i∈T,K i z) S (fun _=>f) x≤
      ∑i∈T,shortVectorRoot (K i) S (fun _=>f) x:=by
  let a:=fun i (j:ℤ)=>(shortAbsAmplitude (K i) ((2:ℝ)^j) f x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude (fun z=>∑i∈T,K i z) ((2:ℝ)^j) f x).toReal
  have hmQ:=Finset.measurable_sum T (fun i _=>hmK i)
  have hQ:=integrable_finsetSum T (fun i _=>hK i)
  have hPt:∀j,b j≤∑i∈T,a i j:=by
    intro j
    have hFin:(∑i∈T,shortAbsAmplitude (K i) ((2:ℝ)^j) f x)≠⊤:=
      ENNReal.sum_ne_top.mpr (fun i _=>shortAbsAmplitude_finite_bounded (hmK i) (hK i) _ hmf hM x)
    have hh:=ENNReal.toReal_mono hFin (shortAbsAmplitude_kernel_sum T K hmK hK ((2:ℝ)^j) hmf hM x)
    rw [ENNReal.toReal_sum (fun i _=>shortAbsAmplitude_finite_bounded (hmK i) (hK i) _ hmf hM x)] at hh
    exact hh
  have hTri:=finite_l2_triangle (J:=↥S) T (fun i j=>a i j.val)
  have he:(∑j:↥S,(∑i∈T,a i j.val)^2)=∑j∈S,(∑i∈T,a i j)^2:=Finset.sum_attach S (fun j:ℤ=>(∑i∈T,a i j)^2)
  have he2:∀i,(∑j:↥S,(a i j.val)^2)=∑j∈S,(a i j)^2:=fun i=>Finset.sum_attach S (fun j:ℤ=>(a i j)^2)
  rw [he] at hTri
  simp_rw [he2] at hTri
  have hReal:Real.sqrt (∑j∈S,(b j)^2)≤∑i∈T,Real.sqrt (∑j∈S,(a i j)^2):=
    (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ ENNReal.toReal_nonneg (hPt j) 2))).trans hTri
  rw [shortVectorRoot_eq_real_bounded hmQ hQ S hmf hM]
  simp_rw [shortVectorRoot_eq_real_bounded (hmK _) (hK _) S hmf hM]
  unfold a b at hReal
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.sqrt_nonneg _))
lemma shortVectorRoot_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    Tendsto (fun n=>shortVectorRoot (angularAtom K (angularCutoff K n)) S (fun _=>f) x) atTop
      (𝓝 (shortVectorRoot K S (fun _=>f) x)):=by
  let Q:=fun n=>angularAtom K (angularCutoff K n)
  have hmQ:∀n,Measurable (Q n):=fun n=>angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:∀n,Integrable (Q n) circleProb:=fun n=>angularAtom_integrable hK (angularCutoff_measurable hmK n)
  have hL:∀n,(∫z,‖K z-Q n z‖ ∂circleProb)≤2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb:=by
    intro n
    have he:=angularAtom_cutoff_error hmK hK hZero n
    change (∫z,‖(fun z=>K z-Q n z) z‖ ∂circleProb)≤_
    rw [he]
    have hh:=angularAtom_L1 hK (angularCutoff_measurable hmK n).compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hcd:∀n r,‖circularConvolution K r f x-circularConvolution (Q n) r f x‖≤
      M*(2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb):=by
    intro n r
    have hM0:0≤M:=(norm_nonneg (f x)).trans (hM x)
    have hSub:K= (fun z=>K z-Q n z)+Q n:=by funext z; simp
    have hEq:circularConvolution K r f x-circularConvolution (Q n) r f x=
      circularConvolution (fun z=>K z-Q n z) r f x:=by
      conv_lhs=>lhs;rw [hSub]
      change circularConvolution ((K-Q n)+Q n) r f x-circularConvolution (Q n) r f x=
        circularConvolution (K-Q n) r f x
      rw [circularConvolution_kernel_add (hK.sub (hQ n)) (hQ n) _ hmf hM]
      ring
    rw [hEq]
    exact (shiftConvolution_bound circleProb _ _ _ (hK.sub (hQ n)) (circularShift_measurable _) hmf hM x).trans (mul_le_mul_of_nonneg_left (hL n) hM0)
  have hApprox:∀r,Tendsto (fun n=>circularConvolution (Q n) r f x) atTop (𝓝 (circularConvolution K r f x)):=by
    intro r
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have ht:Tendsto (fun n=>M*(2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
      simpa using ((angularCutoff_tail_norm_tendsto hmK hK).const_mul 2).const_mul M
    obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    exact ⟨N,fun n hn=>by rw [dist_eq_norm,norm_sub_rev];exact (hcd n r).trans_lt (hN n hn)⟩
  have hAmp:∀R,Tendsto (fun n=>shortAbsAmplitude (Q n) R f x) atTop (𝓝 (shortAbsAmplitude K R f x)):=by
    intro R
    simp_rw [shortAbsAmplitude_eq_integral (hmQ _) (hQ _) R hmf hM x,shortAbsAmplitude_eq_integral hmK hK R hmf hM x]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply tendsto_integral_of_dominated_convergence (bound:=fun _=>M*(2*∫z,‖K z‖ ∂circleProb))
    · intro n
      exact ((circularConvolution_joint_measurable (hmQ n) hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun t=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hB: (∫z,‖Q n z‖ ∂circleProb)≤2*∫z,‖K z‖ ∂circleProb:=by
          have h:=angularAtom_L1 hK (angularCutoff_measurable hmK n)
          have hQb:=angularAtom_mass_le_total hK (angularCutoff_measurable hmK n)
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQb (by norm_num))))
        exact (shiftConvolution_bound circleProb _ _ _ (hQ n) (circularShift_measurable _) hmf hM x).trans (mul_le_mul_of_nonneg_left hB ((norm_nonneg (f x)).trans (hM x)))
    · exact Eventually.of_forall fun t=>(hApprox (R*t)).norm
  unfold shortVectorRoot
  apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
  apply tendsto_finsetSum
  intro j hj
  simpa [ENNReal.rpow_natCast,Function.comp_def,Q] using (ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hAmp ((2:ℝ)^j))
end
end R324

end

/-! ## R324.ActualLlogLShortLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortLpModularBudget (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  32*shortLinearNormC p*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)
def shortLpUnitBudget (p:ℝ):ℝ≥0∞:=
  32*shortLinearNormC p*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹))
lemma shortLpUnitBudget_finite {p:ℝ}(hp:1<p):shortLpUnitBudget p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (shortLinearNormC_finite hp))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
theorem actual_short_Lp_cutoff_modular {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (n:ℕ)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularCutoff K n)) S (fun _=>f))≤
      shortLpModularBudget K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let A:Option (Fin n)→Circle→ℂ:=angularPiece K
  let Q:=angularAtom K (angularCutoff K n)
  have hmA:∀i,Measurable (A i):=fun i=>angularPiece_measurable hmK i
  have hA:∀i,Integrable (A i) circleProb:=fun i=>angularPiece_integrable hmK hK i
  have he:Q=fun z=>∑i:Option (Fin n),A i z:=by
    funext z
    rw [Fintype.sum_option]
    change Q z=angularAtom K (angularLowBand K) z+∑m:Fin n,angularAtom K (angularDyadicBand K m.val) z
    rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>angularAtom K (angularDyadicBand K m) z)]
    exact angularAtom_cutoff_eq hmK hK n z
  let F:=fun i=>shortVectorRoot (A i) S (fun _=>f)
  have hPt:∀x,shortVectorRoot Q S (fun _=>f) x≤∑i:Option (Fin n),F i x:=by
    rw [he]
    exact fun x=>shortVectorRoot_kernel_sum_le Finset.univ A hmA hA S hmf hM x
  have hh:positiveMoment volume p (shortVectorRoot Q S (fun _=>f))≤∑i:Option (Fin n),positiveMoment volume p (F i):=
    (positiveMoment_mono volume (by linarith) hPt).trans (positiveMoment_finset_sum volume (by linarith) Finset.univ F
      (fun i=>shortVectorRoot_measurable (hmA i) S (fun _=>hmf)))
  refine hh.trans ?_
  rw [Fintype.sum_option]
  change positiveMoment volume p (shortVectorRoot (angularAtom K (angularLowBand K)) S (fun _=>f))+
    ∑i:Fin n,positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K i.val)) S (fun _=>f))≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K m)) S (fun _=>f)))]
  let C:=shortLinearNormC p
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  have hL:=actual_lowBand_short_Lp hmK hK S hmf hM hp
  have hD:=Finset.sum_le_sum (s:=Finset.range n) (fun m _=>actual_dyadicBand_short_Lp hmK hK m S hmf hM hp)
  rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_add_distrib] at hD
  have hGe:∑m∈Finset.range n,((2:ℝ≥0∞)⁻¹)^m≤2:=by
    refine (ENNReal.sum_le_tsum (Finset.range n)).trans_eq ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  have hMod:=angularDyadic_modular_sum hmK hK (Finset.range n)
  refine (add_le_add hL (hD.trans (mul_le_mul_left (mul_le_mul_right (add_le_add hMod hGe) _) _))).trans ?_
  change 4*C*J+32*C*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1+2)*J≤_
  calc
    _≤32*C*J+32*C*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1+2)*J:=
      add_le_add_left (mul_le_mul_left (mul_le_mul_left (by norm_num) _) _) _
    _=_:=by unfold shortLpModularBudget C J;ring

theorem actual_short_Lp_LlogL {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2))≤
      (shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let Q:=fun n=>angularAtom K (angularCutoff K n)
  let F:=fun n x=>(shortVectorRoot (Q n) S (fun _=>f) x)^p
  have hmF:∀n,Measurable (F n):=fun n=>(shortVectorRoot_measurable (angularAtom_measurable hmK (angularCutoff_measurable hmK n)) _ (fun _=>hmf)).pow_const _
  have hB:shortLpModularBudget K p≤ shortLpUnitBudget p:=by
    unfold shortLpModularBudget shortLpUnitBudget
    exact mul_le_mul_right (add_le_add_right (mul_le_of_le_one_right' hMod) _) _
  have hPt:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)≤liminf (fun n=>F n x) atTop:=by
    intro x
    have h:=shortVectorRoot_cutoff_tendsto hmK hK hZero S hmf hM x
    have hP:=(ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h
    change _≤liminf (fun n=>F n x) atTop
    have he:(shortVectorRoot K S (fun _=>f) x)^p=(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2):=by
      unfold shortVectorRoot
      rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    rw [←he]
    exact hP.liminf_eq.ge
  refine (lintegral_mono hPt).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro n
    have hh:=(actual_short_Lp_cutoff_modular hmK hK n S hmf hM hp).trans (mul_le_mul_left hB _)
    unfold positiveMoment at hh
    rw [if_pos hp.le] at hh
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    exact hP
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324

end

/-! ## R324.ActualShortDisjointLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma actual_radial_interval_absolute {a:ℝ→ℂ}(ha:Measurable a){u v:ℝ}(hu:1≤u):
    ENNReal.ofReal ‖weightedRadialIntegral a u v‖≤∫⁻t in Ioc u v,ENNReal.ofReal ‖a t‖:=by
  unfold weightedRadialIntegral
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  rw [←ofReal_norm,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1])]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤1*‖a t‖:=mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hu.trans ht.1.le)) (norm_nonneg _)
    _=_:=one_mul _
lemma actual_radial_disjoint_abs_sum {a:ℝ→ℂ}(ha:Measurable a){I:Type*}(T:Finset I)(u v:I→ℝ)
    (hU:∀i∈T,1≤u i)(hV:∀i∈T,v i≤2)
    (hDis:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈T,ENNReal.ofReal ‖weightedRadialIntegral a (u i) (v i)‖≤∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal ‖a t‖:=by
  refine (Finset.sum_le_sum (fun i hi=>actual_radial_interval_absolute ha (hU i hi))).trans ?_
  rw [←lintegral_biUnion_finset hDis (fun _ _=>measurableSet_Ioc)]
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro t ht
  obtain ⟨i,hi,hit⟩:=Set.mem_iUnion₂.mp ht
  exact ⟨(hU i hi).trans_lt hit.1,hit.2.trans (hV i hi)⟩
lemma ennreal_square_sum_le_square_total {I:Type*}(S:Finset I)(a:I→ℝ≥0∞):∑i∈S,(a i)^2≤(∑i∈S,a i)^2:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    refine (add_le_add_right ih _).trans ?_
    calc
      _≤a i^2+(∑j∈S,a j)^2+2*a i*(∑j∈S,a j):=le_self_add
      _=_:=by ring
theorem actual_short_physical_shell_abs_square {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(T:Finset I)(u v:I→ℝ)
    (hU:∀i∈T,(2:ℝ)^j≤u i)(hV:∀i∈T,v i≤(2:ℝ)^(j+1))(hUV:∀i∈T,u i≤v i)
    (hDis:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈T,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (u i) (v i) x‖^2)≤(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hR2:(2:ℝ)^(j+1)=2*R:=by unfold R;rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
  let U:=fun i=>u i/R
  let V:=fun i=>v i/R
  let a:ℝ→ℂ:=fun t=>circularConvolution K (R*t) f x
  have ha:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  have hD:Set.PairwiseDisjoint (↑T:Set I) (fun i=>Set.Ioc (U i) (V i)):=by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1:R*t∈Set.Ioc (u i) (v i):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht.2⟩
    have h2:R*t∈Set.Ioc (u k) (v k):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht'.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht'.2⟩
    exact Set.disjoint_left.mp (hDis hi hk hik) h1 h2
  have hh:=actual_radial_disjoint_abs_sum ha T U V
    (fun i hi=>(le_div_iff₀ hR).2 (by simpa using hU i hi))
    (fun i hi=>(div_le_iff₀ hR).2 ((hV i hi).trans_eq hR2)) hD
  have he:∀i∈T,weightedRadialIntegral a (U i) (V i)=euclideanPlaneAnnulus K f (u i) (v i) x:=by
    intro i hi
    unfold a euclideanPlaneAnnulus
    rw [weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) hR (div_le_div_of_nonneg_right (hUV i hi) hR.le)]
    have hX:∀t:ℝ,R*(t/R)=t:=by intro t;field_simp
    simp [U,V,hX]
  have hS:∑i∈T,ENNReal.ofReal ‖euclideanPlaneAnnulus K f (u i) (v i) x‖≤ shortAbsAmplitude K R f x:=by
    rw [←Finset.sum_congr rfl (fun i hi=>congrArg (fun z:ℂ=>ENNReal.ofReal ‖z‖) (he i hi))]
    exact hh
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ennreal_square_sum_le_square_total _ _).trans (pow_le_pow_left' hS 2)
lemma radialShortError_abs_one {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    {r:ℝ}(hr:0<r)(x:Plane):
    ENNReal.ofReal (‖radialShortError K f r x‖^2)≤(shortAbsAmplitude K ((2:ℝ)^(dyadicFloor r)) f x)^2:=by
  have hB:=dyadicFloor_bounds hr
  simpa [radialShortError] using actual_short_physical_shell_abs_square hmK hmf (dyadicFloor r) x ({()}:Finset Unit)
    (fun _=>(2:ℝ)^(dyadicFloor r)) (fun _=>r) (fun _ _=>le_rfl) (fun _ _=>hB.2.le)
    (fun _ _=>hB.1) (by intro i hi j hj hn;exact False.elim (hn (Subsingleton.elim _ _)))
end
end R324

end

/-! ## R324.ActualShortErrorAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
theorem actual_shortError_abs_variation_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){q:ℝ}(hq:2≤q):
    (finiteVariationPower (fun i=>radialShortError K f (r i) x) q)^(2/q)≤
      5*∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteVariationSquared_family_bound a hq
  intro W hW
  apply finiteBlock_path_square_budget a k hk S hS (fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)
    (fun i=>radialShortError_abs_one hmK hmf (hr0 i) x) _ W hW
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_short_physical_shell_abs_square hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
theorem actual_shortError_abs_jump_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞)≤
      5*∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteBlock_jump_bound a k hk S hS (fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)
    (fun i=>radialShortError_abs_one hmK hmf (hr0 i) x) _ hlam
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_short_physical_shell_abs_square hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324

end

/-! ## R324.ActualLlogLShortMVJ -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
theorem actual_shortError_abs_max_pointwise {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hmf:Measurable f)(r:Time N→ℝ)(hr0:∀i,0<r i)(S:Finset ℤ)
    (hS:∀i,dyadicFloor (r i)∈S)(x:Plane):
    finiteMaxSq (fun i=>radialShortError K f (r i) x)≤∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2:=by
  apply finiteMaxSq_le
  intro i
  exact (radialShortError_abs_one hmK hmf (hr0 i) x).trans (Finset.single_le_sum (f:=fun j=>(shortAbsAmplitude K ((2:ℝ)^j) f x)^2) (fun _ _=>bot_le) (hS i))

theorem actual_LlogL_unit_short_MVJ_all_p {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {f:Plane→ℂ}(hmf:Measurable f){M p q lam:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p)(hq:2≤q)(hlam:0<lam)
    (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i):
    (∫⁻x,(finiteMaxSq (fun i=>radialShortError K f (r i) x))^(p/2))≤
      (shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(finiteVariation (fun i=>radialShortError K f (r i) x) q)^p)≤
      5^(p/2)*(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞))^(p/2))≤
      5^(p/2)*(shortLpUnitBudget p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let S:=Finset.univ.image (fun i:Time N=>dyadicFloor (r i))
  have hS:∀i,dyadicFloor (r i)∈S:=fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let G:Plane→ℝ≥0∞:=fun x=>(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x)^2)^(p/2)
  have hmG:Measurable G:=(Finset.measurable_sum _ (fun j _=>(shortAbsAmplitude_measurable hmK _ hmf).pow_const (2:ℕ))).pow_const _
  have hG:=actual_short_Lp_LlogL hmK hZero hMod S hmf hM hp
  have hPos:0≤p/2:=by linarith
  refine ⟨(lintegral_mono (fun x=>ENNReal.rpow_le_rpow (actual_shortError_abs_max_pointwise hmK hmf r hr0 S hS x) hPos)).trans hG, ?_,?_⟩
  · have hP:∀x,(finiteVariation (fun i=>radialShortError K f (r i) x) q)^p≤5^(p/2)*G x:=by
      intro x
      have hh:=ENNReal.rpow_le_rpow (actual_shortError_abs_variation_pointwise hmK hK hmf hM r hr hr0 S hS x hq) hPos
      unfold finiteVariation G
      rw [←ENNReal.rpow_mul]
      rw [←ENNReal.rpow_mul,ENNReal.mul_rpow_of_nonneg (5:ℝ≥0∞) _ hPos] at hh
      have he:(2/q)*(p/2)=1/q*p:=by field_simp [ne_of_gt (by linarith:0<q)] <;> ring
      simpa only [he] using hh
    exact (lintegral_mono hP).trans (by rw [lintegral_const_mul _ hmG];exact (mul_le_mul_right hG _).trans_eq (by ring))
  · have hP:∀x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞))^(p/2)≤5^(p/2)*G x:=by
      intro x
      have hh:=ENNReal.rpow_le_rpow (actual_shortError_abs_jump_pointwise hmK hK hmf hM r hr hr0 S hS x hlam) hPos
      rw [ENNReal.mul_rpow_of_nonneg (5:ℝ≥0∞) _ hPos] at hh
      exact hh
    exact (lintegral_mono hP).trans (by rw [lintegral_const_mul _ hmG];exact (mul_le_mul_right hG _).trans_eq (by ring))
end
end R324

end

/-! ## R324.ActualRadiiGaugeGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N M:ℕ}
lemma pathNorm_monotone_reindex (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(e:Time M→Time N)(he:Monotone e)
    (hq:2<q)(hlam:0<lam):
    pathNorm kind q lam (fun i=>a (e i))≤pathNorm kind q lam a:=by
  unfold pathNorm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold longGaugeSq
  split_ifs
  · exact finiteMaxSq_le _ (fun i=>finiteMaxSq_ge a (e i))
  · exact ENNReal.rpow_le_rpow (finiteVariationPower_monotone_reindex a e he (by linarith)) (by positivity)
  · exact mul_le_mul_right (by exact_mod_cast finiteJumpCount_monotone_subsequence a e he hlam) _
lemma actual_longLlogL_monotone_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:Monotone l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_right (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have he:Monotone e:=by intro i j hij;apply Fin.le_iff_val_le_val.mpr;exact Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)];ring
  have h:=actual_longLlogL_bounded_Lp hmK hZero hMod kind S L hL hf hp hq hlam
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow ?_ (by linarith:0≤p))).trans h
  simp_rw [←hEq]
  exact pathNorm_monotone_reindex kind q lam (fun i=>annularTail K S (L i) f x) e he hq hlam
lemma pathNorm_neg (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q):
    pathNorm kind q lam (fun i=>-a i)=pathNorm kind q lam a:=by
  unfold pathNorm longGaugeSq
  split_ifs
  · simp [finiteMaxSq]
  · unfold finiteVariationPower
    simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
  · rw [finiteJumpCount_neg_actual]
lemma pathNorm_split_power (kind:Fin 3)(q lam p:ℝ)(a b:Time N→ℂ)(hq:2<q)(hp:0<p):
    (pathNorm kind q lam (fun i=>a i-b i))^p≤
      4^(p/2)*2^(p/2)*((pathNorm kind q (lam/2) a)^p+(pathNorm kind q (lam/2) b)^p):=by
  have h:=longGaugeSq_split kind q lam a (fun i=>-b i) hq
  simp only [←sub_eq_add_neg] at h
  have hNeg:longGaugeSq kind q (lam/2) (fun i=>-b i)=longGaugeSq kind q (lam/2) b:=by
    unfold longGaugeSq
    split_ifs
    · simp [finiteMaxSq]
    · unfold finiteVariationPower
      simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
    · rw [finiteJumpCount_neg_actual]
  rw [hNeg] at h
  unfold pathNorm
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  have hh:=ENNReal.rpow_le_rpow h (by positivity:0≤p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hh
  exact hh.trans ((mul_le_mul_right (ennreal_rpow_add_coarse _ _ (by positivity:0≤p/2)) _).trans_eq (by ring))
def shortMomentC (p:ℝ):ℝ≥0∞:=(1+5^(p/2))*(shortLpUnitBudget p)^p
lemma shortMomentC_finite {p:ℝ}(hp:1<p):shortMomentC p≠⊤:=by
  unfold shortMomentC
  exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)⟩)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (shortLpUnitBudget_finite hp))
lemma actual_shortGauge_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>radialShortError K f (r i) x))^p)≤
      shortMomentC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hM,hV,hJ⟩:=actual_LlogL_unit_short_MVJ_all_p hmK hZero hMod hf.1 hf.2.2.choose_spec.2 hp hq.le hlam r hr hr0
  have hA:(shortLpUnitBudget p)^p≤ shortMomentC p:=by unfold shortMomentC;exact le_mul_of_one_le_left' le_self_add
  have hB:5^(p/2)*(shortLpUnitBudget p)^p≤ shortMomentC p:=by unfold shortMomentC;exact mul_le_mul_left le_add_self _
  fin_cases kind
  · change (∫⁻x,(pathNorm 0 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    unfold pathNorm longGaugeSq
    simp only [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    exact hM.trans (mul_le_mul_left hA _)
  · change (∫⁻x,(pathNorm 1 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    simp_rw [pathNorm_var _ _ _ hq]
    exact hV.trans (mul_le_mul_left hB _)
  · change (∫⁻x,(pathNorm 2 q lam (fun i=>radialShortError K f (r i) x))^p)≤_
    simp_rw [pathNorm_pow_jump]
    exact hJ.trans (mul_le_mul_left hB _)
end
end R324

end
