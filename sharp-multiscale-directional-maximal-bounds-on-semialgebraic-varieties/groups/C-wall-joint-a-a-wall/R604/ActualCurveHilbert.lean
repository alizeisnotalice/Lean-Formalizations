module
public import R604.ActualCurvePositive

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def curveHV {m:ℕ} (q:Fin 1→Fin m) (x:Ambient 2) (t:ℝ):ℝ:=
  (Real.pi*t)⁻¹*curveV q x t

theorem curveHV_measurable {m:ℕ} (q:Fin 1→Fin m) (x:Ambient 2):Measurable (curveHV q x):=
  (by fun_prop : Measurable (fun t:ℝ=>(Real.pi*t)⁻¹)).mul (curveV_measurable q x)

theorem curveHV_integrableOn {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {x:Ambient 2} (hs:0<x 0) (hs1:x 0<1) {A:Set ℝ} (hA:MeasurableSet A)
    {e:ℝ} (he:0<e) (hAbs:∀t∈A,e≤|t|):
    IntegrableOn (curveHV q x) A:=by
  have hBig:IntegrableOn (fun t=>(Real.pi*e)⁻¹*curveV q x t) A:=
    ((curveV_integrable hm q x hs hs1).const_mul _).integrableOn
  apply hBig.mono' (curveHV_measurable q x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hA] with t ht
  have hT:0 < |t| :=he.trans_le (hAbs t ht)
  have hV:0≤curveV q x t:=curveInputReal_nonneg hm _
  unfold curveHV
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg hV]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (mul_pos Real.pi_pos hT) (mul_pos Real.pi_pos he)).mpr
    (mul_le_mul_of_nonneg_left (hAbs t ht) Real.pi_pos.le)) hV

theorem curveHV_pos_integral {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {a b:ℝ} {x:Ambient 2} (hx:x∈curveStrip a b (1/(10*(m:ℝ))) (gridSlope q 0))
    (hs:0<x 0) (hs1:x 0<1) (hsm:(m:ℝ)⁻¹ < x 0/2):
    Real.log ((m:ℝ)*x 0/2)/(Real.pi*x 0)≤∫t in Ioo (x 0/4) 1,curveHV q x t :=by
  let A:=Ioo (x 0/2) (x 0-(m:ℝ)⁻¹)
  let B:=Ioo (x 0/4) 1
  have hA:MeasurableSet A:=measurableSet_Ioo
  have hB:MeasurableSet B:=measurableSet_Ioo
  have hSub:A⊆B:=by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2,inv_pos.mpr (zero_lt_one.trans hm)]⟩
  have hI:IntegrableOn (curveHV q x) B :=
    curveHV_integrableOn hm q hs hs1 hB (e:=x 0/4) (by positivity) (fun t ht=>by rw [abs_of_pos (by linarith [ht.1])];exact ht.1.le)
  have hNon:0≤ᵐ[volume.restrict B] curveHV q x:=by
    filter_upwards [ae_restrict_mem hB] with t ht
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (by linarith [ht.1]))) (curveInputReal_nonneg hm _)
  have hC:IntegrableOn (fun t=>(Real.pi*x 0)⁻¹*curveV q x t) A:=
    ((curveV_integrable hm q x hs hs1).const_mul _).integrableOn
  have H:(∫t in A,(Real.pi*x 0)⁻¹*curveV q x t)≤∫t in A,curveHV q x t:=by
    apply setIntegral_mono_on hC (hI.mono_set hSub) hA
    intro t ht
    unfold curveHV
    apply mul_le_mul_of_nonneg_right _ (show 0≤curveV q x t from curveInputReal_nonneg hm _)
    have ht0:0<t:=by linarith [ht.1]
    exact (inv_le_inv₀ (mul_pos Real.pi_pos hs) (mul_pos Real.pi_pos ht0)).mpr
      (mul_le_mul_of_nonneg_left (by linarith [ht.2,inv_pos.mpr (zero_lt_one.trans hm)]) Real.pi_pos.le)
  rw [integral_const_mul,curveV_good_integral hm q hx hs hs1 hsm] at H
  have H':(∫t in A,curveHV q x t)≤∫t in B,curveHV q x t:=
    setIntegral_mono_set hI hNon (Filter.Eventually.of_forall hSub)
  rw [div_eq_inv_mul]
  exact H.trans H'

theorem curveHV_neg_integral {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {x:Ambient 2} (hs:0<x 0) (hs1:x 0<1):
    -(4/(Real.pi*x 0))≤∫t in Ioo (-1:ℝ) (-x 0/4),curveHV q x t :=by
  let B:=Ioo (-1:ℝ) (-x 0/4)
  have hB:MeasurableSet B:=measurableSet_Ioo
  have hB0:∀t∈B,t<0:=fun t ht=>by linarith [ht.2]
  have hI:IntegrableOn (curveHV q x) B :=
    curveHV_integrableOn hm q hs hs1 hB (e:=x 0/4) (by positivity) (fun t ht=>by rw [abs_of_neg (hB0 t ht)];linarith [ht.2])
  let g:ℝ→ℝ:=fun t=> (Real.pi)⁻¹*(t^2)⁻¹
  have hg:ContinuousOn g (Icc (-1:ℝ) (-x 0/4)):=by
    unfold g
    exact continuousOn_const.mul ((continuous_id.pow 2).continuousOn.inv₀ (fun t ht=>pow_ne_zero _ (by change t≠0; linarith [ht.2])))
  have hgI:IntegrableOn g B:=(hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have H:(∫t in B,-g t)≤∫t in B,curveHV q x t:=by
    apply setIntegral_mono_on hgI.neg hI hB
    intro t ht
    have ht0:=hB0 t ht
    have hV:curveV q x t≤(x 0-t)⁻¹:=by
      have hT:0<(x-t • gridDirection q) 0:=by
        change 0<x 0-t*1
        linarith
      have H:=curveInputReal_le_inv hm (x-t • gridDirection q) hT
      change curveV q x t≤(x 0-t*1)⁻¹ at H
      simpa only [mul_one] using H
    have hV':curveV q x t≤(-t)⁻¹:=hV.trans ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith))
    have hP: (Real.pi*t)⁻¹≤0:=inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht0.le)
    have H:=mul_le_mul_of_nonpos_left hV' hP
    unfold curveHV g
    refine H.trans' ?_
    apply le_of_eq
    change -(Real.pi⁻¹*(t^2)⁻¹)=(Real.pi*t)⁻¹*(-t)⁻¹
    field_simp <;> ring
  rw [integral_neg,show (∫t in B,g t)=Real.pi⁻¹*(4/(x 0)-1) from ?_] at H
  · have HC:-(4/(Real.pi*x 0))≤-(Real.pi⁻¹*(4/x 0-1)):=by
      have H:0≤Real.pi⁻¹:=by positivity
      rw [show 4/(Real.pi*x 0)=Real.pi⁻¹*(4/x 0) by field_simp]
      nlinarith
    exact HC.trans H
  · unfold g B
    rw [integral_const_mul]
    congr 1
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith)]
    have hZero:(0:ℝ)∉uIcc (-1) (-x 0/4):=by
      rw [uIcc_of_le (by linarith)]
      intro H;linarith [H.2]
    have HE:(fun t:ℝ=>(t^2)⁻¹)=(fun t:ℝ=>t^(-2:ℤ)):=by funext t;norm_num [zpow_neg]
    rw [HE,integral_zpow (Or.inr ⟨by norm_num,hZero⟩)]
    norm_num [zpow_neg]
    field_simp <;> ring

theorem curveHilbert_eq {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {x:Ambient 2} (hs:0<x 0) (hs1:x 0<1):
    lineHilbertTruncation (gridDirection q) (x 0/4) (curveInput m) x=
      ((∫t in Ioo (x 0/4) 1,curveHV q x t)+(∫t in Ioo (-1:ℝ) (-x 0/4),curveHV q x t):ℝ):=by
  let A:=Ioo (x 0/4) 1
  let B:=Ioo (-1:ℝ) (-x 0/4)
  have hA:MeasurableSet A:=measurableSet_Ioo
  have hB:MeasurableSet B:=measurableSet_Ioo
  have hD:Disjoint A B:=disjoint_left.mpr fun t ht ht'=>by linarith [ht.1,ht'.2]
  have hIA:IntegrableOn (curveHV q x) A:=
    curveHV_integrableOn hm q hs hs1 hA (e:=x 0/4) (by positivity) (fun t ht=>by rw [abs_of_pos (by linarith [ht.1])];exact ht.1.le)
  have hIB:IntegrableOn (curveHV q x) B:=
    curveHV_integrableOn hm q hs hs1 hB (e:=x 0/4) (by positivity) (fun t ht=>by rw [abs_of_neg (by linarith [ht.2])];linarith [ht.2])
  change _=Complex.ofReal ((∫t in A,curveHV q x t)+(∫t in B,curveHV q x t))
  rw [←setIntegral_union hD hB hIA hIB]
  unfold lineHilbertTruncation
  rw [←integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
    ←integral_indicator (hA.union hB),←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : x 0 / 4 < |t|
  · rw [indicator_of_mem (show t∈{t:ℝ | x 0/4 < |t| } from ht)]
    by_cases hT:t∈A∪B
    · rw [indicator_of_mem hT]
      simp [curveInput,curveHV,curveV,Complex.real_smul]
    · rw [indicator_of_notMem hT]
      have hOut:t≤ -1∨1≤t:=by
        by_contra! H
        by_cases hSign:0≤t
        · rw [abs_of_nonneg hSign] at ht
          exact hT (Or.inl ⟨ht,H.2⟩)
        · rw [abs_of_neg (lt_of_not_ge hSign)] at ht
          exact hT (Or.inr ⟨H.1,by linarith⟩)
      have hZero:=curveV_zero_off q x t (hOut.elim (fun h=>Or.inr (by linarith)) (fun h=>Or.inl (by linarith [inv_nonneg.mpr (show (0:ℝ)≤m by positivity)])))
      unfold curveV at hZero; simp [curveInput,hZero]
  · rw [indicator_of_notMem (show t∉{t:ℝ | x 0/4 < |t| } from ht)]
    have hT:t∉A∪B:=by
      rintro (h|h)
      · apply ht
        rw [abs_of_pos (by linarith [h.1])]
        exact h.1
      · apply ht
        rw [abs_of_neg (by linarith [h.2])]
        linarith [h.2]
    rw [indicator_of_notMem hT,Complex.ofReal_zero]

theorem curveHilbert_lower {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {a b:ℝ} {x:Ambient 2} (hx:x∈curveStrip a b (1/(10*(m:ℝ))) (gridSlope q 0))
    (hs:0<x 0) (hs1:x 0<1) (hsm:(m:ℝ)⁻¹ < x 0/2):
    (Real.log ((m:ℝ)*x 0/2)-4)/(Real.pi*x 0)≤
      ‖lineHilbertTruncation (gridDirection q) (x 0/4) (curveInput m) x‖:=by
  rw [curveHilbert_eq hm q hs hs1,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have h1:=curveHV_pos_integral hm q hx hs hs1 hsm
  have h2:=curveHV_neg_integral hm q hs hs1
  rw [sub_div]
  linarith

end
end R604
