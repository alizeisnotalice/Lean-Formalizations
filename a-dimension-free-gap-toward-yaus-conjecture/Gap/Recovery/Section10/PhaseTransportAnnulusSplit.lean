module
public import Gap.Recovery.Section10.PhaseTransportHeatSplit
public import Gap.Recovery.WeakPotentialHeatBand

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving TensorProduct
open scoped ContDiff Topology InnerProductSpace ENNReal TensorProduct
variable {n:ℕ}

theorem phase_continuousOn_time_row {U W : Type*} [TopologicalSpace U] [TopologicalSpace W]
    {F : U × ℝ → W} {a b : ℝ} (hF : ContinuousOn F (univ ×ˢ Icc a b)) (x : U) :
    ContinuousOn (fun t => F (x,t)) (Icc a b) := by
  let j := fun t : ℝ => (x,t)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  exact hF.comp hj.continuousOn (fun t ht => ⟨mem_univ _,ht⟩)

theorem phase_fixedSpace_heat_time_continuous {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
    (hn:0<n){a l:ℝ}(ha:0<a){F:Amb n→V}(hF:MemLp F 2 (round n))(x:Amb n):
    ContinuousOn (fun t=>fixedSpaceHeat n t F x) (Icc a l):=by
  let b:=stdOrthonormalBasis ℝ V
  let f i:=innerSL ℝ (b i) ∘ F
  have hf(i:Fin (Module.finrank ℝ V)):MemLp (f i) 2 (round n):=(innerSL ℝ (b i)).comp_memLp' hF
  have hc(i:Fin (Module.finrank ℝ V)):ContinuousOn (fun t=>heatApply (kernel n) t (f i) x) (Icc a l):=
    (actual_heat_spatial_jets_on_weak (b:=l) hn ha (hf i)).1.comp
       ((continuous_const (y:=x)).prodMk continuous_id).continuousOn (fun t ht=>⟨mem_univ _,ht⟩)
  have hC:ContinuousOn (fun t=>∑i,heatApply (kernel n) t (f i) x • b i) (Icc a l):=
    continuousOn_finsetSum _ (fun i _=>(hc i).smul continuousOn_const)
  apply hC.congr
  intro t ht
  change fixedSpaceHeat n t F x=∑i,heatApply (kernel n) t (f i) x • b i
  conv_lhs => rw [←b.sum_repr' (fixedSpaceHeat n t F x)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact phase_fixedSpaceHeat_probe_weak hn (ha.trans_le ht.1) (hF.integrable (by norm_num)) (innerSL ℝ (b i)) x

set_option maxHeartbeats 400000 in
theorem phase_weak_killing_annulus_split (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ){g:Amb n→ℝ}{dg:Amb n→Amb n}
    (hg:VolumeHOne g dg){a l:ℝ}(ha:0<a)(hal:a≤l)(x:Amb n):
    sphereBivector n x (gradS (fun y=>∫t in a..l,heatApply (kernel n) t (fun z=>ρ z*g z) y) x)=
      (∫t in a..l,fixedSpaceHeat n t (killingCurrent (weakChargeCurrent ρ A dg)) x)+
      (∫t in a..l,normalScoreVector n (weighted ρ) A g t x)∧
      IntervalIntegrable (fun t=>normalScoreVector n (weighted ρ) A g t x) volume a l:=by
  let f:=fun y=>ρ y*g y
  let R:=weakChargeCurrent ρ A dg
  let G:=fun t=>gradS (heatApply (kernel n) t f) x
  let J:=sphereBivectorCLM n x
  let T:=fun t=>fixedSpaceHeat n t (killingCurrent R) x
  let S:=fun t=>normalScoreVector n (weighted ρ) A g t x
  have hf:MemLp f 2 (round n):=by
    apply hg.1.of_le_mul (c:=p.upper) (pair.1.continuous.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
    filter_upwards [round_support n] with y hy
    change ‖ρ y*g y‖≤p.upper*‖g y‖
    rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 y hy).1.le]
    exact mul_le_mul_of_nonneg_right (p.le_upper y hy) (norm_nonneg _)
  have hGjoint:ContinuousOn (fun q:Amb n×ℝ=>gradS (heatApply (kernel n) q.2 f) q.1) (univ ×ˢ Icc a l):=
    round_annular_heat_gradient_continuous_weak (b:=l) hn ha hf
  have hGc:ContinuousOn G (Icc a l):=phase_continuousOn_time_row hGjoint x
  have hT:ContinuousOn T (Icc a l):=
    phase_fixedSpace_heat_time_continuous hn ha (phase_killingCurrent_memLp hn (weak_current_memLp pair p hg.2.1)) x
  have hEq(t:ℝ)(ht:t∈Icc a l):J (G t)=T t+S t:=
    phase_weak_killing_heat_split hn pair p hg (ha.trans_le ht.1) x
  have hS:ContinuousOn S (Icc a l):=
    ((J.continuous.comp_continuousOn hGc).sub hT).congr
      (fun t ht=>(eq_sub_iff_add_eq).mpr ((add_comm _ _).trans (hEq t ht).symm))
  have hGi:=hGc.intervalIntegrable_of_Icc (μ:=volume) hal
  have hTi:=hT.intervalIntegrable_of_Icc (μ:=volume) hal
  have hSi:=hS.intervalIntegrable_of_Icc (μ:=volume) hal
  refine ⟨?_,hSi⟩
  change J (gradS (fun y=>∫t in a..l,heatApply (kernel n) t f y) x)=_
  rw [round_annular_heat_gradient_weak hn ha hal hf]
  change J (∫t in a..l,G t)=(∫t in a..l,T t)+(∫t in a..l,S t)
  rw [←J.intervalIntegral_comp_comm hGi,←intervalIntegral.integral_add hTi hSi]
  exact intervalIntegral.integral_congr (fun t ht=>hEq t (by rwa [uIcc_of_le hal] at ht))
end YauGap.Recovery
