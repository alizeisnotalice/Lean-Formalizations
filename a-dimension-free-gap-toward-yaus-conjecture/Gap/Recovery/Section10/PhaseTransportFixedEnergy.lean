module
public import Gap.Recovery.Section10.PhaseTransportAnnulusEnergy
public import Gap.Recovery.AnnulusFixedHilbertHeat
public import Gap.Endpoint.WeakPositiveTrace
public import Gap.Recovery.Section10.PhaseKillingCurrentDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace YauGap.Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace Interval
variable {n:ℕ}{V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]

theorem phase_fixedSpaceHeat_probe_weak (hn:0<n){t:ℝ}(ht:0<t)
    {F:Amb n→V}(hF:Integrable F (round n))(L:V→L[ℝ]ℝ)(x:Amb n):
    L (fixedSpaceHeat n t F x)=heatApply (kernel n) t (L∘F) x:=by
  let K:=kernel n t x
  obtain ⟨B,hB⟩:=norm_ae_bounded_round (round_support n) (kernel_slice hn ht x).continuous.continuousOn
  have hI:Integrable (fun y=>K y • F y) (round n):=hF.bdd_smul B (kernel_slice hn ht x).continuous.aestronglyMeasurable (by simpa only [K] using hB)
  unfold fixedSpaceHeat
  rw [←L.integral_comp_comm hI,heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by change L (K y • F y)=K y*L (F y);rw [map_smul,smul_eq_mul]

set_option maxHeartbeats 3000000 in
theorem phase_fixedSpace_annulus_energy (hn:0<n){a l:ℝ}(ha:0<a)(hal:a≤l)
    {F:Amb n→V}(hF:MemLp F 2 (round n)):
    ∃ U:Amb n→V,ContDiff ℝ ∞ U∧
      (∀x,‖x‖=Real.sqrt n→U x=∫t in a..l,fixedSpaceHeat n t F x)∧
      (∫x,l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x∂round n)≤
        2*(∫x,⟪F x,U x⟫_ℝ∂round n):=by
  let b:=stdOrthonormalBasis ℝ V
  let f i:=innerSL ℝ (b i) ∘ F
  have hf i:MemLp (f i) 2 (round n):=(innerSL ℝ (b i)).comp_memLp' hF
  obtain ⟨Z,hZ,hG,hRep⟩ : ∃ Z:Fin (Module.finrank ℝ V)→Amb n→ℝ,∃ hZ:∀i,ContDiff ℝ ∞ (Z i),
      (∀i,roundPrimitiveGraphMap hn (ha.le.trans hal) ((hf i).toLp (f i))-roundPrimitiveGraphMap hn ha.le ((hf i).toLp (f i))=
        smoothRoundH2 (round n) (round_support n) (Z i) (hZ i))∧
      (∀i x,‖x‖=Real.sqrt n→Z i x=∫t in a..l,heatApply (kernel n) t (f i) x):=by
    choose Z hZ hG hRep using fun i=>phase_primitive_graph_difference_value hn ha hal (hf i)
    exact ⟨Z,hZ,hG,hRep⟩
  let U (x:Amb n):V:=∑i,Z i x • b i
  have hU:ContDiff ℝ ∞ U:=ContDiff.sum (fun i _=>(hZ i).smul contDiff_const)
  have hCoord(i:Fin (Module.finrank ℝ V))(x:Amb n):⟪b i,U x⟫_ℝ=Z i x:=by
    unfold U
    rw [inner_sum]
    simp only [real_inner_smul_right,OrthonormalBasis.inner_eq_ite]
    simp
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    have hInt(i:Fin (Module.finrank ℝ V)):IntervalIntegrable (fun t=>heatApply (kernel n) t (f i) x) volume a l:=by
      have hc:ContinuousOn (fun t=>heatApply (kernel n) t (f i) x) (Icc a l):= (actual_heat_spatial_jets_on_weak (b:=l) hn ha (hf i)).1.comp
        ((continuous_const (y:=x)).prodMk continuous_id).continuousOn (fun t ht=>⟨mem_univ _,ht⟩)
      exact hc.intervalIntegrable_of_Icc hal
    have hEq(t:ℝ)(ht:0<t):fixedSpaceHeat n t F x=∑i,heatApply (kernel n) t (f i) x • b i:=by
      conv_lhs => rw [←b.sum_repr' (fixedSpaceHeat n t F x)]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      exact phase_fixedSpaceHeat_probe_weak hn ht (hF.integrable (by norm_num)) (innerSL ℝ (b i)) x
    unfold U
    simp_rw [hRep _ x hx]
    rw [intervalIntegral.integral_of_le hal]
    have hEq':(fun t=>fixedSpaceHeat n t F x)=ᵐ[volume.restrict (Ioc a l)]fun t=>∑i,heatApply (kernel n) t (f i) x • b i:=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht=>hEq t (ha.trans ht.1)
    rw [integral_congr_ae hEq',integral_finsetSum _ (fun i _=>(hInt i).1.smul_const _)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_of_le hal,integral_smul_const]
  · have hStep(i:Fin (Module.finrank ℝ V)):
      (∫x,l⁻¹*(Z i x)^2+‖gradS (Z i) x‖^2∂round n)≤2*(∫x,f i x*Z i x∂round n):=by
      have h:=phase_annulus_graph_energy hn ha.le hal (ha.trans_le hal) ((hf i).toLp (f i))
      dsimp only at h
      rw [hG i] at h
      let u:=smoothRoundH2 (round n) (round_support n) (Z i) (hZ i)
      have hV:roundH2Value u=ᵐ[round n] Z i:=(memLp_roundSupport (round_support n) (hZ i).continuous).coeFn_toLp
      have hD:roundH2Gradient u=ᵐ[round n] gradS (Z i):=(memLp_roundSupport (round_support n) (contDiff_gradS (hZ i)).continuous).coeFn_toLp
      change l⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2≤2*⟪(hf i).toLp (f i),roundH2Value u⟫_ℝ at h
      rw [lp_norm_sq_eq_of_ae _ _ hV,lp_norm_sq_eq_of_ae _ _ hD,L2.inner_def] at h
      have he:(∫x,roundH2Value u x*((hf i).toLp (f i)) x∂round n)=∫x,f i x*Z i x∂round n:=by
        apply integral_congr_ae
        filter_upwards [hV,(hf i).coeFn_toLp] with x hx hy
        rw [hx,hy,mul_comm]
      change _≤2*(∫x,roundH2Value u x*((hf i).toLp (f i)) x∂round n) at h
      rw [he] at h
      simp only [Real.norm_eq_abs,sq_abs] at h
      rw [←integral_const_mul,←integral_add] at h
      · exact h
      · exact (round_integrable_of_continuous ((hZ i).continuous.pow 2)).const_mul _
      · exact round_integrable_of_continuous ((contDiff_gradS (hZ i)).continuous.norm.pow 2)
    have hSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hStep i)
    have hI₁ (i:Fin (Module.finrank ℝ V)):Integrable (fun x=>l⁻¹*(Z i x)^2+‖gradS (Z i) x‖^2) (round n):=
      round_integrable_of_continuous ((((hZ i).continuous.pow 2).const_mul l⁻¹).add
        ((contDiff_gradS (hZ i)).continuous.norm.pow 2))
    have hI₂ (i:Fin (Module.finrank ℝ V)):Integrable (fun x=>f i x*Z i x) (round n):=
      memLp_one_iff_integrable.mp ((hf i).mul (memLp_roundSupport (round_support n) (hZ i).continuous))
    rw [←Finset.mul_sum,←integral_finsetSum _ (fun i _=>hI₁ i),←integral_finsetSum _ (fun i _=>hI₂ i)] at hSum
    have hL(x:Amb n):(∑i,(l⁻¹*(Z i x)^2+‖gradS (Z i) x‖^2))=l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x:=by
      have hSq:(∑i,(Z i x)^2)=‖U x‖^2:=by
        simp_rw [←hCoord]
        simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (U x)
      rw [Finset.sum_add_distrib,←Finset.mul_sum,hSq]
      have he := fixedSpaceGradientEnergy_coordinates hU x
      have heq (i:Fin (Module.finrank ℝ V)):(fun y=>⟪(stdOrthonormalBasis ℝ V) i,U y⟫_ℝ)=Z i:=funext (hCoord i)
      simp_rw [heq] at he
      rw [he]
    have hR(x:Amb n):(∑i,f i x*Z i x)=⟪F x,U x⟫_ℝ:=by
      unfold U f
      rw [inner_sum]
      simp only [Function.comp_apply,innerSL_apply_apply,real_inner_smul_right]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm (b i) (F x),mul_comm]
    simp_rw [hL,hR] at hSum
    exact hSum

end YauGap.Recovery
