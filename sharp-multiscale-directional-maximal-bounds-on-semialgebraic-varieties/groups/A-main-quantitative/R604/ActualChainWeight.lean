module
public import R604.ActualNormalizedChain

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

theorem FiberChainData.weight_integral_compact {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (hj:j<D.b)
    {u v:ℝ} (hu:u∈Ioo a c) (hv:v∈Ioo a c) (huv:u≤v):
    ∫t in u..v,D.w j t≤2:=by
  have hSub:Icc u v⊆Ioo a c:=fun t ht=>⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
  have hW:IntervalIntegrable (D.w j) volume u v:=
    ((D.weight_cont j hj).mono hSub).intervalIntegrable_of_Icc huv
  have hI:IntervalIntegrable (fun t=>D.w j t*D.sign (j+1)) volume u v:=hW.mul_const _
  have hDer:∀t∈uIcc u v,HasDerivAt (fun t=>D.X j t (D.pivot (j+1))) (D.w j t*D.sign (j+1)) t:=by
    rw [uIcc_of_le huv]
    intro t ht
    have H:=chain_coordinate_derivative (D.deriv_eq j hj t (hSub ht)) (D.pivot (j+1))
    change HasDerivAt (fun t=>D.X j t (D.pivot (j+1))) (D.w j t*D.X (j+1) t (D.pivot (j+1))) t at H
    rwa [D.pivot_value (j+1) (by omega) t (hSub ht)] at H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hI
  rw [intervalIntegral.integral_mul_const] at H
  have hNon:0≤∫t in u..v,D.w j t:=intervalIntegral.integral_nonneg huv
    (fun t ht=>(D.weight_pos j hj t (hSub ht)).le)
  have HA:=congrArg abs H
  rw [abs_mul,D.sign_unit (j+1) (by omega),mul_one,abs_of_nonneg hNon] at HA
  rw [HA]
  exact (abs_sub _ _).trans (by linarith [D.coordinate_bound j hj.le v hv (D.pivot (j+1)),D.coordinate_bound j hj.le u hu (D.pivot (j+1))])

def fiberExhaust (a c:ℝ) (k:ℕ):Set ℝ:=
  Icc (a+(c-a)/((k:ℝ)+3)) (c-(c-a)/((k:ℝ)+3))

theorem fiberExhaust_inside {a c:ℝ} (hac:a<c) (k:ℕ):fiberExhaust a c k⊆Ioo a c:=by
  intro t ht
  have h:0<(c-a)/((k:ℝ)+3):=by positivity
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem fiberExhaust_monotone {a c:ℝ} (hac:a<c):Monotone (fiberExhaust a c):=by
  intro j k hj t ht
  have H:(c-a)/((k:ℝ)+3)≤(c-a)/((j:ℝ)+3):=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (Nat.add_le_add_right hj 3))
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem fiberExhaust_cover {a c:ℝ} (hac:a<c):Ioo a c=⋃k:ℕ,fiberExhaust a c k:=by
  ext t
  constructor
  · intro ht
    let d:=min (t-a) (c-t)
    have hd:0<d:=lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k,hk⟩:=exists_nat_gt ((c-a)/d)
    have hM:(c-a)/((k:ℝ)+3)<d:=by
      apply (div_lt_iff₀ (by positivity)).mpr
      have H:= (div_lt_iff₀ hd).mp hk
      nlinarith
    exact mem_iUnion.mpr ⟨k,by
      change a+(c-a)/((k:ℝ)+3)≤t ∧ t≤c-(c-a)/((k:ℝ)+3)
      exact ⟨by linarith [min_le_left (t-a) (c-t)],by linarith [min_le_right (t-a) (c-t)]⟩⟩
  · intro h
    obtain ⟨k,hk⟩:=mem_iUnion.mp h
    exact fiberExhaust_inside hac k hk

theorem FiberChainData.weight_lintegral {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j<D.b):
    (∫⁻t in Ioo a c,ENNReal.ofReal (D.w j t) ∂volume)≤2:=by
  let ν:Measure ℝ:=volume.withDensity (fun t=>ENNReal.ofReal (D.w j t))
  rw [←withDensity_apply _ measurableSet_Ioo]
  change ν (Ioo a c)≤_
  rw [fiberExhaust_cover hac,(fiberExhaust_monotone hac).measure_iUnion]
  apply iSup_le
  intro k
  unfold ν fiberExhaust
  rw [withDensity_apply _ measurableSet_Icc]
  let u:=a+(c-a)/((k:ℝ)+3)
  let v:=c-(c-a)/((k:ℝ)+3)
  have hD:0<(c-a)/((k:ℝ)+3):=by positivity
  have hD2:2*((c-a)/((k:ℝ)+3))≤c-a:=by
    have H:(c-a)/((k:ℝ)+3)≤(c-a)/2:=div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [show (0:ℝ)≤k by positivity])
    linarith
  have huv:u≤v:=by unfold u v;linarith
  have hu:u∈Ioo a c:=⟨by unfold u;linarith,by unfold u;linarith⟩
  have hv:v∈Ioo a c:=⟨by unfold v;linarith,by unfold v;linarith⟩
  have hI:IntegrableOn (D.w j) (Icc u v):=((D.weight_cont j hj).mono (fiberExhaust_inside hac k)).integrableOn_compact isCompact_Icc
  have hNon:0≤ᵐ[volume.restrict (Icc u v)] D.w j:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (D.weight_pos j hj t (fiberExhaust_inside hac k ht)).le
  change (∫⁻t in Icc u v,ENNReal.ofReal (D.w j t) ∂volume)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hI hNon,←restrict_Ioo_eq_restrict_Icc,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le huv]
  exact (ENNReal.ofReal_le_ofReal (D.weight_integral_compact j hj hu hv huv)).trans_eq (by norm_num)

theorem FiberChainData.weight_integrable {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j<D.b):IntegrableOn (D.w j) (Ioo a c):=by
  refine ⟨(D.weight_cont j hj).aestronglyMeasurable measurableSet_Ioo,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hEq:(fun t=>ENNReal.ofReal ‖D.w j t‖)=ᵐ[volume.restrict (Ioo a c)] fun t=>ENNReal.ofReal (D.w j t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (D.weight_pos j hj t ht)]
  rw [lintegral_congr_ae hEq]
  exact (D.weight_lintegral hac j hj).trans_lt (by norm_num)

end
end R604
