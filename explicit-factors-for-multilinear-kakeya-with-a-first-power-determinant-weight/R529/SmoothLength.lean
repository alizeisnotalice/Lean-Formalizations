module
public import R529.GaussianChord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset
open scoped Topology ENNReal BigOperators NNReal
noncomputable section
set_option maxHeartbeats 6000000

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

def chordSlope (f:ℝ→E)(h t:ℝ):ℝ:=‖f (t+h)-f t‖/h

lemma chordSlope_continuous {f:ℝ→E}(hf:Continuous f)(h:ℝ):Continuous (chordSlope f h) := by
  unfold chordSlope
  fun_prop

/-- Integrate all translates of a uniform finite partition. This avoids any
assumed length formula for smooth curves. -/
lemma partition_average_bound {f:ℝ→E}(hf:Continuous f){C:ℝ}
    (hC:∀(N:ℕ)(t:Fin (N+1)→ℝ),StrictMono t→
      (∑i:Fin N,‖f (t i.castSucc)-f (t i.succ)‖)≤C)
    (a b:ℝ)(hab:a<b)(N:ℕ)(hN:0<N):
    (∫t in a..b,chordSlope f ((b-a)/N) t)≤C:=by
  let h:ℝ:=(b-a)/N
  have hp:0<h:=div_pos (sub_pos.mpr hab) (by exact_mod_cast hN)
  let t:Fin (N+1)→ℝ:=fun i=>a+(i.val:ℝ)*h
  have h0:t 0=a:=by simp [t]
  have hlast:t (Fin.last N)=b:=by
    dsimp [t,h]; field_simp [ne_of_gt (show (0:ℝ)<N by exact_mod_cast hN)];ring
  have hstep (i:Fin N): t i.succ=t i.castSucc+h:=by
    simp [t,Fin.val_succ,Fin.val_castSucc];ring
  have H:∀s:ℝ,(∑i:Fin N,chordSlope f h (s+t i.castSucc))≤C/h:=by
    intro s
    unfold chordSlope
    rw [← Finset.sum_div]
    apply (div_le_div_iff_of_pos_right hp).mpr
    let T:Fin (N+1)→ℝ:=fun j=>s+t j
    have hT:StrictMono T:=by
      intro i j hij
      change s+(a+(i.val:ℝ)*h)<s+(a+(j.val:ℝ)*h)
      have hij':(i.val:ℝ)<j.val:=by exact_mod_cast hij
      linarith [mul_lt_mul_of_pos_right hij' hp]
    convert hC N T hT using 1
    apply Finset.sum_congr rfl
    intro i hi
    change ‖f (s+t i.castSucc+h)-f (s+t i.castSucc)‖=‖f (s+t i.castSucc)-f (s+t i.succ)‖
    have he:s+t i.castSucc+h=s+t i.succ:=by rw [hstep];ring
    rw [he,norm_sub_rev]
  have hi(i:Fin N):IntervalIntegrable (fun s=>chordSlope f h (s+t i.castSucc)) volume 0 h:=
    ((chordSlope_continuous hf h).comp (continuous_id.add continuous_const)).intervalIntegrable 0 h
  have hh:=intervalIntegral.integral_mono_on (μ:=volume) hp.le
    (Continuous.intervalIntegrable (continuous_finsetSum _ (fun i _=>(chordSlope_continuous hf h).comp
      (continuous_id.add continuous_const))) 0 h)
    (continuous_const.intervalIntegrable 0 h) (fun s _=>H s)
  change (∫ s in (0:ℝ)..h,∑i:Fin N,chordSlope f h (s+t i.castSucc))≤(∫ s in (0:ℝ)..h,C/h) at hh
  rw [intervalIntegral.integral_finsetSum (fun i _=>hi i)] at hh
  have eqi(i:Fin N):(∫s in (0:ℝ)..h,chordSlope f h (s+t i.castSucc))=
      ∫s in t i.castSucc..t i.succ,chordSlope f h s:=by
    rw [intervalIntegral.integral_comp_add_right,zero_add,hstep,add_comm h]
  simp_rw [eqi] at hh
  rw [intervalIntegral.sum_fin_integral_adjacent_intervals (fun i=>(chordSlope_continuous hf h).intervalIntegrable _ _),h0,hlast] at hh
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  have he:h*(C/h)=C:=by field_simp [hp.ne']
  simpa [he] using hh

lemma slope_limit {f:ℝ→E}{f':E}{t:ℝ}(hf:HasDerivAt f f' t)
    (h:ℕ→ℝ)(hp:∀i,0<h i)(h0:Tendsto h atTop (𝓝 0)):
    Tendsto (fun i=>chordSlope f (h i) t) atTop (𝓝 ‖f'‖):=by
  have hh:Tendsto h atTop (𝓝[≠] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr
    ⟨h0,Eventually.of_forall (fun i=>(hp i).ne')⟩
  have H: Tendsto (fun i=>‖(h i)⁻¹ • (f (t+h i)-f t)‖) atTop (𝓝 ‖f'‖):=
    (hf.tendsto_slope_zero.comp hh).norm
  convert H using 1
  funext i
  unfold chordSlope
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp i))]
  ring

theorem compact_speed_bound [CompleteSpace E]{f:ℝ→E}{f':ℝ→E}
    (hf:∀t,HasDerivAt f (f' t) t)(hc:Continuous f'){C:ℝ}
    (hC:∀(N:ℕ)(t:Fin (N+1)→ℝ),StrictMono t→
      (∑i:Fin N,‖f (t i.castSucc)-f (t i.succ)‖)≤C)
    (a b:ℝ)(hab:a<b):
    (∫⁻t in Ioc a b,ENNReal.ofReal ‖f' t‖)≤ENNReal.ofReal C:=by
  let h:ℕ→ℝ:=fun i=>(b-a)/(i+1)
  have hp:∀i,0<h i:=by intro i;dsimp [h]; positivity
  have h0:Tendsto h atTop (𝓝 0):=by
    have H:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b-a)
    convert H using 1 <;> simp [h,div_eq_mul_inv]
  have hfcont:Continuous f:=continuous_iff_continuousAt.mpr fun i=>(hf i).continuousAt
  let ν:Measure ℝ:=volume.restrict (Ioc a b)
  let G:ℕ→ℝ→ℝ≥0∞:=fun i t=>ENNReal.ofReal (chordSlope f (h i) t)
  have Gm:∀i,Measurable (G i):=fun i=>ENNReal.measurable_ofReal.comp (chordSlope_continuous hfcont _).measurable
  have hpt:∀t,liminf (fun i=>G i t) atTop=ENNReal.ofReal ‖f' t‖:=by
    intro t
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (slope_limit (hf t) h hp h0)).liminf_eq
  change (∫⁻ t,ENNReal.ofReal ‖f' t‖ ∂ν)≤_
  simp_rw [←hpt]
  apply (lintegral_liminf_le (μ:=ν) Gm).trans
  apply liminf_le_of_frequently_le' 
  apply Frequently.of_forall
  intro i
  have hi:Integrable (chordSlope f (h i)) ν:=
    ((chordSlope_continuous hfcont _).intervalIntegrable a b).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun t=>div_nonneg (norm_nonneg _) (hp i).le))]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hab.le]
  simpa [h,Nat.cast_add,Nat.cast_one] using partition_average_bound hfcont hC a b hab (i+1) (Nat.succ_pos i)

/-- True global speed bound from the finite partition estimate, by Fatou
on each compact interval and increasing exhaustion of the real line. -/
theorem global_speed_bound [CompleteSpace E]{f:ℝ→E}{f':ℝ→E}
    (hf:∀t,HasDerivAt f (f' t) t)(hc:Continuous f'){C:ℝ}
    (hC:∀(N:ℕ)(t:Fin (N+1)→ℝ),StrictMono t→
      (∑i:Fin N,‖f (t i.castSucc)-f (t i.succ)‖)≤C):
    (∫⁻t,ENNReal.ofReal ‖f' t‖)≤ENNReal.ofReal C:=by
  let S:ℕ→Set ℝ:=fun i=>Ioc (-(i+1:ℝ)) (i+1:ℝ)
  have hS:Monotone S:=by
    intro i j hij
    apply Set.Ioc_subset_Ioc
    · have h:(i:ℝ)≤j:=by exact_mod_cast hij
      linarith
    · have h:(i:ℝ)≤j:=by exact_mod_cast hij
      linarith
  have he:(⋃i,S i)=Set.univ:=by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨i,hi⟩:=exists_nat_gt |t|
    refine mem_iUnion.mpr ⟨i,?_⟩
    have hA:=abs_le.mp (le_of_lt hi)
    dsimp [S];constructor <;> linarith [hA.1,hA.2]
  rw [← setLIntegral_univ,←he,setLIntegral_iUnion_of_directed _ hS.directed_le]
  apply iSup_le
  intro i
  apply compact_speed_bound hf hc hC
  have hi:0≤(i:ℝ):=by positivity
  linarith

end
end R529
