module
public import R532.CFJLZ36.WeightedMax

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem lorentzTail_measurable (F:ℝ→ℝ≥0∞):Measurable (lorentzTail F):=by
  apply Antitone.measurable
  intro a b hab
  exact lintegral_mono_set (Ioi_subset_Ioi hab)

theorem levelMassSquared_le {m:ℝ→ℝ}(hm:Measurable m){K l:ℝ}(hK:0<K)(hl:0<l):
    ENNReal.ofReal (l^2)*volume (levelRegion m K l)≤
      ENNReal.ofReal (K^2)*(∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2)):=by
  have hM:MeasurableSet (levelRegion m K l):=measurableSet_lt measurable_const (hm.const_mul K)
  have hh:Measurable (fun x:ℝ=>ENNReal.ofReal (m x^2)):=(hm.pow_const (2:ℕ)).ennreal_ofReal
  rw [←lintegral_const_mul _ hh,←Measure.restrict_apply_univ,←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) hM] with x hx
  change l<K*m x at hx
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h:=pow_le_pow_left₀ hl.le hx.le 2
  rw [mul_pow] at h
  exact h

theorem lorentz_restrict_sq {g m:ℝ→ℝ}(hg:Measurable g)(hm:Measurable m)
    {K l:ℝ}(hK:0<K)(hl:0<l):
    (lorentzLayer ((levelRegion m K l).indicator g))^(2:ℝ)≤
      2*(ENNReal.ofReal (K^2)*(∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2))+
      (lorentzTail (tailDistribution g) l)^(2:ℝ)):=by
  have hM:MeasurableSet (levelRegion m K l):=measurableSet_lt measurable_const (hm.const_mul K)
  have H:=ENNReal.rpow_le_rpow (lorentz_restrict hg hM hl) (by norm_num:0≤(2:ℝ))
  refine H.trans ((ennreal_add_sq _ _).trans ?_)
  apply mul_le_mul_right
  have hSq:(ENNReal.ofReal l * (volume (levelRegion m K l))^(1/2:ℝ))^(2:ℝ)≤
      ENNReal.ofReal (K^2)*(∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2)):=by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hl.le (by norm_num),←ENNReal.rpow_mul,
      show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one,
      show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    exact levelMassSquared_le hm hK hl
  rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast] at hSq
  exact add_le_add hSq (by rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast])

/-- Weighted good/bad layer receiver; constants do not depend on
the number of annuli or any time stratum. -/
theorem weighted_error_budget {g m:ℝ→ℝ}(hg:Measurable g)(hgn:∀x,0≤g x)
    (hm:Measurable m)(hmn:∀x,0 ≤ m x){K q:ℝ}(hK:0<K)(hq:2<q)
    {F:ℝ→ℝ≥0∞}{B:ℝ}(hB:0≤B)
    (hf:∀l>0,F l≤ENNReal.ofReal B*((lorentzLayer ((levelRegion m K l).indicator g))^(2:ℝ)+
        ∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2))):
    ∃C>0,(∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(q-3))*F l)≤
      ENNReal.ofReal C*((∫⁻x,ENNReal.ofReal (g x^q))+(∫⁻x,ENNReal.ofReal (m x^q))):=by
  obtain ⟨D,hD,hDt⟩:=weightedHardyTail (tailDistribution_measurable g) hq
  rw [tailDistribution_weighted hg hgn hq] at hDt
  let E:=fun l:ℝ=>∫⁻x in levelRegion m K l,ENNReal.ofReal (m x^2)
  let W:=fun l:ℝ=>ENNReal.ofReal (l^(q-3))
  let R:=fun l:ℝ=>(lorentzTail (tailDistribution g) l)^(2:ℝ)
  have hE:Measurable E:=by
    apply Antitone.measurable
    intro a b hab
    exact lintegral_mono_set (fun x (hx:b<K*m x)=>hab.trans_lt hx)
  have hW:Measurable W:=(measurable_id.pow_const _).ennreal_ofReal
  have hR:Measurable R:=(lorentzTail_measurable _).pow_const (2:ℝ)
  let A:=ENNReal.ofReal B*(2*ENNReal.ofReal (K^2)+1)
  let A':=ENNReal.ofReal B*2
  let C:=1+B*((2*K^2+1)*(K^(q-2)/(q-2))+2*D/q)
  have hC:0<C:=by
    dsimp [C];positivity [Real.rpow_pos_of_pos hK (q-2),show 0<q-2 by linarith,show 0<q by linarith]
  refine ⟨C,hC,?_⟩
  have hPt:(∫⁻l in Ioi (0:ℝ),W l*F l)≤
      ∫⁻l in Ioi (0:ℝ),A*(W l*E l)+A'*(W l*R l):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with l hl
    refine (mul_le_mul_right (hf l hl) _).trans ?_
    have H:=lorentz_restrict_sq hg hm hK (show 0<l from hl)
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add_left H _) _) _).trans_eq ?_
    dsimp only [A,A',E,R]
    ring
  refine hPt.trans ?_
  have hm1:Measurable (fun l=>W l*E l):=hW.mul hE
  have hm2:Measurable (fun l=>W l*R l):=hW.mul hR
  rw [lintegral_add_left (hm1.const_mul A),lintegral_const_mul _ hm1,lintegral_const_mul _ hm2]
  have he := maxWeighted hm hmn hK hq
  change (∫⁻l in Ioi (0:ℝ),W l*E l)=_ at he
  rw [he]
  have hD' : (∫⁻l in Ioi (0:ℝ),W l*R l)≤ENNReal.ofReal D*
      (ENNReal.ofReal (1/q)*(∫⁻x,ENNReal.ofReal (g x^q))):=hDt
  refine (add_le_add_right (mul_le_mul_right hD' _) _).trans ?_
  rw [mul_add,add_comm]
  apply add_le_add
  · rw [←mul_assoc,←mul_assoc,show A'=ENNReal.ofReal (B*2) by dsimp [A'];rw [ENNReal.ofReal_mul hB];norm_num,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    have hP:0≤ B*((2*K^2+1)*(K^(q-2)/(q-2))):=by positivity [show 0<q-2 by linarith]
    calc
      _=B*(2*D/q):=by ring
      _≤_:=by linarith
  · rw [←mul_assoc,show A=ENNReal.ofReal (B*(2*K^2+1)) by dsimp [A];rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_mul (by norm_num)];norm_num,
      ←ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    have hP:0≤ B*(2*D/q):=by positivity [show 0<q by linarith]
    calc
      _=B*((2*K^2+1)*(K^(q-2)/(q-2))):=by ring
      _≤_:=by linarith

end
end R532.CFJLZ36
