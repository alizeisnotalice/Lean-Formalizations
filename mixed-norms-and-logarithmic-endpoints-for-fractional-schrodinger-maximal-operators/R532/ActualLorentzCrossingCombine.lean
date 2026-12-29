module
public import R532.ActualLorentzLowPower
public import R532.ActualLorentzStrong

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLorentzRank_succ (k:ℤ):actualLorentzRank (k+1)=actualLorentzRank k/4:=by
  rw [actualLorentzRank_eq,actualLorentzRank_eq,zpow_add₀ (by norm_num:(1/4:ℝ)≠0),zpow_one]
  ring

theorem actualLorentzDiscrete_from_continuous {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:X→ℂ)(hV:ActualTailVanishing μ f){p:ℝ}(hp:1<p):
    actualLorentzDiscrete μ f p≤2*actualLorentzPower μ f p:=by
  let r:=actualLorentzRank
  let E:ℤ→Set ℝ:=fun k=>Icc (r k) (2*r k)
  let G:ℝ→ℝ≥0∞:=fun a=>ENNReal.ofReal (a^(actualCrossingOutputInv p)*actualQuantile μ f a)^p*(ENNReal.ofReal a)⁻¹
  let W:ℤ→ℝ≥0∞:=fun k=>(actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile μ f (2*r k)))^p
  have hv:0≤actualCrossingOutputInv p:=by unfold actualCrossingOutputInv;have h:1/p≤1:=(div_le_one (by linarith)).2 hp.le;linarith
  have hp0:0<p:=by linarith
  have hD:Pairwise (Disjoint on E):=by
    intro i j hij
    wlog h:i<j generalizing i j with H
    · exact (H (Ne.symm hij) (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij))).symm
    have hR:r j≤r (i+1):=by
      unfold r
      rw [actualLorentzRank_eq,actualLorentzRank_eq]
      exact zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) (by omega)
    have hE:r (i+1)=r i/4:=actualLorentzRank_succ i
    rw [hE] at hR
    apply Set.disjoint_left.mpr
    intro x hx hy
    have H':(r i)≤x∧x≤2*r j:=⟨hx.1,hy.2⟩
    linarith [actualLorentzRank_pos i]
  have hU:(⋃k,E k)⊆Ioi (0:ℝ):=by
    intro x hx
    obtain ⟨k,hk⟩:=mem_iUnion.mp hx
    exact (actualLorentzRank_pos k).trans_le hk.1
  have hW(k:ℤ):W k≤2*(∫⁻a in E k,G a):=by
    let a:=r k
    have ha:0<a:=actualLorentzRank_pos k
    let Q:=actualQuantile μ f (2*a)
    have hQ:0≤Q:=actualQuantile_nonneg hV (by positivity)
    let B:ℝ≥0∞:=ENNReal.ofReal (a^(actualCrossingOutputInv p)*Q)^p*(ENNReal.ofReal (2*a))⁻¹
    have hM:(∫⁻_ in E k,B)≤∫⁻x in E k,G x:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hx0:0<x:=ha.trans_le hx.1
      have hq:Q≤actualQuantile μ f x:=actualQuantile_antitone hV hx0 hx.2
      have hP:a^(actualCrossingOutputInv p)≤x^(actualCrossingOutputInv p):=Real.rpow_le_rpow ha.le hx.1 hv
      exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul hP hq hQ (Real.rpow_nonneg hx0.le _))) hp0.le) (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hx.2))
    refine le_trans ?_ (mul_le_mul_right hM 2)
    rw [setLIntegral_const,show volume (E k)=ENNReal.ofReal a by unfold E;rw [Real.volume_Icc];congr 1;ring]
    unfold W B
    rw [actualLorentzOutWeight_eq]
    change (ENNReal.ofReal (a^actualCrossingOutputInv p)*ENNReal.ofReal Q)^p≤_
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    have he:2*(ENNReal.ofReal (a^actualCrossingOutputInv p*Q)^p*(ENNReal.ofReal (2*a))⁻¹*ENNReal.ofReal a)
        =ENNReal.ofReal (a^actualCrossingOutputInv p*Q)^p:=by
      calc
        _=ENNReal.ofReal (a^actualCrossingOutputInv p*Q)^p*((2*ENNReal.ofReal a)*(ENNReal.ofReal (2*a))⁻¹):=by ac_rfl
        _=_:=by
          rw [←show ENNReal.ofReal (2*a)=2*ENNReal.ofReal a by rw [ENNReal.ofReal_mul (by norm_num)];norm_num,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top,mul_one]
    exact le_of_eq he.symm
  unfold actualLorentzDiscrete actualLorentzPower
  change (∑'k,W k)≤2*(∫⁻a in Ioi 0,G a)
  calc
    _≤∑'k,2*(∫⁻a in E k,G a):=ENNReal.tsum_le_tsum hW
    _=2*(∫⁻a in ⋃k,E k,G a):=by rw [ENNReal.tsum_mul_left,lintegral_iUnion (fun _=>measurableSet_Icc) hD]
    _≤_:=mul_le_mul_right (lintegral_mono_set hU) _

theorem actualQuantile_mono_norm {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f g:X→ℂ)(h:∀x,‖f x‖≤‖g x‖)(hV:ActualTailVanishing μ g){a:ℝ}(ha:0<a):
    actualQuantile μ f a≤actualQuantile μ g a:=
  actualQuantile_le (actualQuantile_nonneg hV ha)
    ((show actualTail μ f (actualQuantile μ g a)≤actualTail μ g (actualQuantile μ g a) from measure_mono fun x hx=>(show actualQuantile μ g a<‖f x‖ from hx).trans_le (h x)).trans (actualQuantile_tail hV ha))

theorem actualLorentz_vanishing_bounded {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)
    {B:ℝ}(hB:0≤B)(h:∀x,‖f x‖≤B):ActualTailVanishing μ f:=by
  intro a ha
  refine ⟨B,hB,?_⟩
  unfold actualTail
  rw [show {x|B<‖f x‖}=∅ by ext x;simp [not_lt_of_ge (h x)],measure_empty]
  exact zero_le

def actualLorentzSumConstant (p:ℝ):ℝ≥0∞:=
  (7*ENNReal.ofReal ((16:ℝ)^(actualCrossingOutputInv p*p)))*((ENNReal.ofReal ((4:ℝ)^actualCrossingOutputInv p))^p*(2:ℝ≥0∞)^(p-1))*2

theorem actualLorentz_sum_bound {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f g h:X→ℂ)(hf:Measurable f)(hg:Measurable g)(hh:∀x,‖h x‖≤‖f x+g x‖)
    (hF:ActualTailVanishing μ f)(hG:ActualTailVanishing μ g)
    (hH:ActualTailVanishing μ h){p:ℝ}(hp:1<p):
    actualLorentzSumConstant p≠⊤∧actualLorentzPower μ h p≤
      actualLorentzSumConstant p*(actualLorentzPower μ f p+actualLorentzPower μ g p):=by
  let v:=actualCrossingOutputInv p
  let W (f:X→ℂ)(k:ℤ):ℝ≥0∞:=actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile μ f (2*actualLorentzRank k))
  have hv:0≤v:=by unfold v actualCrossingOutputInv;have H:1/p≤1:=(div_le_one (by linarith)).2 hp.le;linarith
  have hp0:0<p:=by linarith
  have hSum:ActualTailVanishing μ (fun x=>f x+g x):=by
    intro a ha
    refine ⟨actualQuantile μ f (a/2)+actualQuantile μ g (a/2),add_nonneg (actualQuantile_nonneg hF (by positivity)) (actualQuantile_nonneg hG (by positivity)),?_⟩
    have H:actualTail μ (fun x=>f x+g x) (actualQuantile μ f (a/2)+actualQuantile μ g (a/2))≤
      actualTail μ f (actualQuantile μ f (a/2))+actualTail μ g (actualQuantile μ g (a/2)):=by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_contra hn
      have H:¬actualQuantile μ f (a/2)<‖f x‖∧¬actualQuantile μ g (a/2)<‖g x‖:=by simpa using hn
      exact not_lt_of_ge ((norm_add_le _ _).trans (add_le_add (not_lt.mp H.1) (not_lt.mp H.2))) hx
    refine H.trans ((add_le_add (actualQuantile_tail hF (by positivity)) (actualQuantile_tail hG (by positivity))).trans_eq ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),show a/2+a/2=a by ring]
  have hWeight(k:ℤ):actualLorentzOutWeight p k=ENNReal.ofReal ((4:ℝ)^v)*actualLorentzOutWeight p (k+1):=by
    rw [actualLorentzOutWeight_eq,actualLorentzOutWeight_eq,actualLorentzRank_succ,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    change ENNReal.ofReal ((actualLorentzRank k)^v)=ENNReal.ofReal ((4:ℝ)^v*(actualLorentzRank k/4)^v)
    rw [←Real.mul_rpow (by norm_num) (div_nonneg (actualLorentzRank_pos k).le (by norm_num)),show 4*(actualLorentzRank k/4)=actualLorentzRank k by ring]
  let L:=ENNReal.ofReal ((4:ℝ)^v)
  have hPoint(k:ℤ):W h k≤L*(W f (k+1)+W g (k+1)):=by
    let r:=actualLorentzRank k
    have hr:0<r:=actualLorentzRank_pos k
    have H₀:=actualQuantile_mono_norm μ h (fun x=>f x+g x) hh hSum (show 0<2*r by positivity)
    have H₁:=actualQuantile_add (μ:=μ) hf hg (show (fun x=>f x+g x)=ᵐ[μ](fun x=>f x+g x) from ae_eq_refl _) hF hG hr hr
    rw [show r+r=2*r by ring] at H₁
    have H₂:actualQuantile μ h (2*r)≤actualQuantile μ f (2*actualLorentzRank (k+1))+actualQuantile μ g (2*actualLorentzRank (k+1)):=by
      refine (H₀.trans H₁).trans ?_
      rw [actualLorentzRank_succ]
      exact add_le_add (actualQuantile_antitone hF (by positivity) (by linarith))
        (actualQuantile_antitone hG (by positivity) (by linarith))
    unfold W
    rw [hWeight,←mul_add,←mul_assoc,←ENNReal.ofReal_add (actualQuantile_nonneg hF (by have H:=actualLorentzRank_pos (k+1);positivity))
      (actualQuantile_nonneg hG (by have H:=actualLorentzRank_pos (k+1);positivity))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal H₂) _
  let J:=L^p*(2:ℝ≥0∞)^(p-1)
  have hJ:J≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
  have hDisc:actualLorentzDiscrete μ h p≤J*(actualLorentzDiscrete μ f p+actualLorentzDiscrete μ g p):=by
    unfold actualLorentzDiscrete
    change (∑'k,(W h k)^p)≤J*((∑'k,(W f k)^p)+(∑'k,(W g k)^p))
    calc
      _≤∑'k,J*((W f (k+1))^p+(W g (k+1))^p):=ENNReal.tsum_le_tsum fun k=>by
        refine (ENNReal.rpow_le_rpow (hPoint k) hp0.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact (mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le) _).trans_eq (by unfold J;rw [mul_assoc])
      _=_:=by
        have he (f:X→ℂ):(∑'k:ℤ,(W f (k+1))^p)=(∑'k:ℤ,(W f k)^p):=by
          exact (Equiv.addRight (1:ℤ)).tsum_eq (fun k=>(W f k)^p)
        rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,he f,he g]
  let D:ℝ≥0∞:=7*ENNReal.ofReal ((16:ℝ)^(v*p))
  change D*J*2≠⊤∧actualLorentzPower μ h p≤(D*J*2)*_
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hJ) (by norm_num),?_⟩
  refine (actualLorentzContinuous_bound hH hp).trans ?_
  change D*actualLorentzDiscrete μ h p≤_
  refine (mul_le_mul_right hDisc D).trans ?_
  have H:=add_le_add (actualLorentzDiscrete_from_continuous μ f hF hp)
    (actualLorentzDiscrete_from_continuous μ g hG hp)
  exact (mul_le_mul_right H (D*J)).trans_eq (by rw [←mul_add,mul_assoc]) |> fun h=>by simpa only [mul_assoc] using h

end
end R532
