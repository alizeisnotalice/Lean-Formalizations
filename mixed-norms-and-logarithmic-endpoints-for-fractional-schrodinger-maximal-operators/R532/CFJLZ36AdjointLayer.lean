module
public import R532.ActualMixedWeakTests
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- The tail estimate forced by the literal restricted weak L²
condition. The domain E may be any measurable set of finite mass. -/
theorem adjointWeak2_distribution {M:ℝ→ℝ≥0∞}(hM:Measurable M){a:ℝ}(ha:0≤a)
    (h:∀D:Set ℝ,MeasurableSet D→0<volume D→volume D<⊤→∀t:ℝ,0<t→
      (∀x∈D,ENNReal.ofReal t≤M x)→t*Real.sqrt (volume.real D)≤a)
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤){t:ℝ}(ht:0<t):
    volume.restrict E {x|ENNReal.ofReal t≤M x}≤volume E ∧
      volume.restrict E {x|ENNReal.ofReal t≤M x}≤ENNReal.ofReal (a^2*t^(-2:ℝ)):=by
  let D:=E∩{x|ENNReal.ofReal t≤M x}
  have hS:MeasurableSet {x|ENNReal.ofReal t≤M x}:=measurableSet_le measurable_const hM
  have hD:MeasurableSet D:=hE.inter hS
  have hSub:D⊆E:=inter_subset_left
  have hDfin:volume D<⊤:=(measure_mono hSub).trans_lt hEfin
  rw [Measure.restrict_apply hS,inter_comm]
  change volume D≤volume E ∧ volume D≤_
  refine ⟨measure_mono hSub,?_⟩
  by_cases hD0:volume D=0
  · rw [hD0];exact bot_le
  have HH:=h D hD (bot_lt_iff_ne_bot.mpr hD0) hDfin t ht (fun x hx=>hx.2)
  have hSqrt:Real.sqrt (volume.real D)≤a/t:=(le_div_iff₀ ht).2 (by linarith)
  have hSq:=pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2
  have hDreal:0≤volume.real D:=ENNReal.toReal_nonneg
  rw [Real.sq_sqrt hDreal] at hSq
  have H:volume.real D≤a^2*t^(-2:ℝ):=by
    rw [Real.rpow_neg ht.le,Real.rpow_two,←div_eq_mul_inv,←div_pow]
    exact hSq
  exact ((ENNReal.ofReal_le_ofReal H):ENNReal.ofReal (volume.real D)≤_).trans_eq' (ENNReal.ofReal_toReal hDfin.ne)

theorem adjointWeak2_tailIntegral {l:ℝ}(hl:0<l):
    (∫⁻t in Ioi l,ENNReal.ofReal (t^(-2:ℝ)))=ENNReal.ofReal l⁻¹:=by
  have hI:=integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hl
  have hN:∀ᵐt∂volume.restrict (Ioi l),0≤t^(-2:ℝ):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hl.trans ht).le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI hN,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hl]
  congr 1
  norm_num
  rw [Real.rpow_neg hl.le,Real.rpow_one]

/-- Lorentz L^{2,1} duality on every finite-measure set, directly
from the weak bound and the layer-cake formula. -/
theorem adjointWeak2_setIntegral {M:ℝ→ℝ≥0∞}(hM:Measurable M){a:ℝ}(ha:0≤a)
    (h:∀D:Set ℝ,MeasurableSet D→0<volume D→volume D<⊤→∀t:ℝ,0<t→
      (∀x∈D,ENNReal.ofReal t≤M x)→t*Real.sqrt (volume.real D)≤a)
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤):
    (∫⁻x in E,M x)≤ENNReal.ofReal (2*a)*(volume E)^(1/2:ℝ):=by
  let μ:=volume.restrict E
  let F:=fun t:ℝ=>μ {x|ENNReal.ofReal t≤M x}
  have hF:Measurable F:=by
    apply Antitone.measurable
    intro t u htu
    exact measure_mono (fun x hx=>(ENNReal.ofReal_le_ofReal htu).trans hx)
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hM.aemeasurable]
  change (∫⁻t in Ioi 0,F t)≤_
  have hB:∀t:ℝ,0<t→F t≤volume E ∧ F t≤ENNReal.ofReal (a^2*t^(-2:ℝ)):=
    fun t ht=>adjointWeak2_distribution hM ha h hE hEfin ht
  by_cases hA:a=0
  · have H:(∫⁻t in Ioi 0,F t)=0:=by
      trans ∫⁻t in Ioi (0:ℝ),(0:ℝ≥0∞)
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have HH: F t≤0:=by simpa [hA] using (hB t ht).2
        exact le_antisymm HH bot_le
      · simp
    rw [H];exact bot_le
  by_cases hE0:volume E=0
  · have H:(∫⁻t in Ioi 0,F t)=0:=by
      trans ∫⁻t in Ioi (0:ℝ),(0:ℝ≥0∞)
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        have HH: F t≤0:=by simpa [hE0] using (hB t ht).1
        exact le_antisymm HH bot_le
      · simp
    rw [H];exact bot_le
  have ha0:0<a:=lt_of_le_of_ne ha (Ne.symm hA)
  let m:=volume.real E
  have hm:0<m:=ENNReal.toReal_pos hE0 hEfin.ne
  have hsm:0<Real.sqrt m:=Real.sqrt_pos.2 hm
  let l:=a/Real.sqrt m
  have hl:0<l:=div_pos ha0 hsm
  have hUnion:Ioi (0:ℝ)=Ioc 0 l∪Ioi l:=by
    ext t
    constructor
    · intro ht
      rcases le_or_gt t l with H|H
      · exact Or.inl ⟨ht,H⟩
      · exact Or.inr H
    · rintro (H|H)
      · exact H.1
      · exact hl.trans H
  have hDis:Disjoint (Ioc (0:ℝ) l) (Ioi l):=Set.disjoint_left.mpr fun t ht hu=>not_lt_of_ge ht.2 hu
  rw [hUnion,lintegral_union measurableSet_Ioi hDis]
  have h1:(∫⁻t in Ioc 0 l,F t)≤ENNReal.ofReal l*volume E:=by
    calc
      _≤∫⁻t in Ioc 0 l,volume E:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
        exact (hB t ht.1).1
      _=_:=by rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
  have h2:(∫⁻t in Ioi l,F t)≤ENNReal.ofReal (a^2/l):=by
    calc
      _≤∫⁻t in Ioi l,ENNReal.ofReal (a^2*t^(-2:ℝ)):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        exact (hB t (hl.trans ht)).2
      _=ENNReal.ofReal (a^2)*(∫⁻t in Ioi l,ENNReal.ofReal (t^(-2:ℝ))):=by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg a)]
        have Hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(-2:ℝ))):=(measurable_id.pow_const _).ennreal_ofReal
        rw [lintegral_const_mul _ Hm]
      _=_:=by rw [adjointWeak2_tailIntegral hl,←ENNReal.ofReal_mul (sq_nonneg a),div_eq_mul_inv]
  refine (add_le_add h1 h2).trans_eq ?_
  have hmE:volume E=ENNReal.ofReal m:=(ENNReal.ofReal_toReal hEfin.ne).symm
  rw [hmE,←ENNReal.ofReal_mul hl.le,←ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hm.le (by norm_num),←ENNReal.ofReal_mul (by positivity),←Real.sqrt_eq_rpow]
  congr 1
  unfold l
  have HS:Real.sqrt m^2=m:=Real.sq_sqrt hm.le
  field_simp [hsm.ne',ha0.ne']
  nlinarith

end
end R532.CFJLZ36
