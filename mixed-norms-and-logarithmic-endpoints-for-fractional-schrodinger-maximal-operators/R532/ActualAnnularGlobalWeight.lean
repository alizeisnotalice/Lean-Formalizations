module
public import R532.ActualAnnularGlobalPairing
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical Topology
noncomputable section

def cubicFarWeight (R X y:ℝ):ℝ:=1/(1+((2*Real.pi*y-X)/R)^2)
theorem cubicFarWeight_nonneg (R X y:ℝ):0≤cubicFarWeight R X y:=by unfold cubicFarWeight;positivity
theorem cubicFarWeight_le_one (R X y:ℝ):cubicFarWeight R X y≤1:=by
  unfold cubicFarWeight
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith[sq_nonneg ((2*Real.pi*y-X)/R)]
theorem cubicFarWeight_measurable (R X:ℝ):Measurable (cubicFarWeight R X):=by
  unfold cubicFarWeight
  fun_prop

def cubicWeightBase (y:ℝ):ℝ:=1/(1+y^2)
theorem cubicWeightBase_integrable:Integrable cubicWeightBase:=by
  have H:=integrable_rpow_neg_one_add_norm_sq (μ:=(volume:Measure ℝ)) (r:=2) (by simp)
  convert H using 1
  ext y
  unfold cubicWeightBase
  simp [Real.norm_eq_abs,sq_abs,Real.rpow_neg_one,one_div]

theorem cubicFarWeight_integral (R X:ℝ)(hR:0<R):
    Integrable (cubicFarWeight R X)∧
    (∫y,cubicFarWeight R X y)=(R/(2*Real.pi))*(∫y,cubicWeightBase y):=by
  let a:=2*Real.pi/R
  let z:=X/(2*Real.pi)
  have ha:0<a:=by unfold a;positivity
  have he:cubicFarWeight R X=fun y=>cubicWeightBase (a*(y-z)):=by
    ext y
    unfold cubicFarWeight cubicWeightBase a z
    have he:(2*Real.pi*y-X)/R=(2*Real.pi/R)*(y-X/(2*Real.pi)):=by
      field_simp[Real.pi_ne_zero,hR.ne'] <;> simp [hR.le] <;> ring
    rw[he]
  have hF:Integrable (fun y=>cubicWeightBase (a*y)):=(integrable_comp_mul_left_iff _ ha.ne').mpr cubicWeightBase_integrable
  have hI:Integrable (fun y=>cubicWeightBase (a*(y-z))):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-z)).integrable_comp_of_integrable hF
  refine ⟨he ▸ hI,?_⟩
  rw[he]
  have hInt:(∫y,cubicWeightBase (a*(y-z)))=∫y,cubicWeightBase (a*y):=by
    simpa only[Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-z)).integral_comp
        (Homeomorph.addRight _).measurableEmbedding (fun y:ℝ=>cubicWeightBase (a*y))
  rw[hInt,Measure.integral_comp_mul_left]
  simp [abs_of_pos ha,a,div_eq_mul_inv]
  field_simp[Real.pi_ne_zero,hR.ne'] <;> simp [hR.le]

theorem cubicFarWeight_uniform_sum:
    ∃B≥0,∀R>0,∀(T:Finset ℤ)(y:ℝ),∑l∈T,cubicFarWeight R (cubicGridCenter R l) y≤B:=by
  let V:=fun k:ℤ=>(if k=0 then 1 else 1/(k:ℝ)^2)
  have hV:∀k,0≤V k:=by intro k;unfold V;split <;> positivity
  have hVs:Summable V:=by
    have H:Summable (fun k:ℤ=>1/(k:ℝ)^2):=Real.summable_one_div_int_pow.mpr (by norm_num)
    have h0:Summable (fun k:ℤ=>if k=0 then (1:ℝ) else 0):=summable_of_ne_finset_zero (s:={0}) (by simp)
    apply (H.add h0).congr
    intro k
    by_cases hk:k=0 <;> simp[V,hk]
  let B:=4*(∑'k:ℤ,V k)
  have hB:0≤B:=mul_nonneg (by norm_num) (tsum_nonneg hV)
  refine ⟨B,hB,?_⟩
  intro R hR T y
  let v:=2*Real.pi*y/R
  let k:ℤ:=⌊v⌋
  have hv₁:(k:ℝ)≤v:=Int.floor_le _
  have hv₂:v<(k:ℝ)+1:=Int.lt_floor_add_one _
  have hPoint(l:ℤ):cubicFarWeight R (cubicGridCenter R l) y≤4*V (l-k):=by
    unfold cubicFarWeight cubicGridCenter
    have he:(2*Real.pi*y-((l:ℝ)+1/2)*R)/R=v-(l:ℝ)-1/2:=by unfold v;field_simp[hR.ne']<;>ring
    rw[he]
    by_cases hl:l=k
    · subst l
      simp[V]
      have H:0≤(v-(k:ℝ)-1/2)^2:=sq_nonneg _
      rw[←one_div]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    · have hdiff:l-k≠0:=sub_ne_zero.mpr hl
      simp only[V,if_neg hdiff,Int.cast_sub]
      have H:((l:ℝ)-(k:ℝ))^2≤4*(1+(v-(l:ℝ)-1/2)^2):=by
        have ha:‖v-(k:ℝ)-1/2‖≤1/2:=by rw[Real.norm_eq_abs];exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hb:(v-(k:ℝ)-1/2)^2≤(1/2:ℝ)^2:=by
          simpa[Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith[sq_nonneg ((v-(k:ℝ)-1/2)+(v-(l:ℝ)-1/2))]
      have hN:(l:ℝ)-(k:ℝ)≠0:=by exact_mod_cast hdiff
      apply (div_le_iff₀ (by positivity)).mpr
      rw[mul_one_div,div_mul_eq_mul_div]
      exact (le_div_iff₀ (sq_pos_of_ne_zero hN)).mpr (by nlinarith)
  calc
    _≤∑l∈T,4*V (l-k):=Finset.sum_le_sum (fun l _=>hPoint l)
    _=4*(∑l∈T,V (l-k)):= (Finset.mul_sum ..).symm
    _=4*(∑j∈T.image (fun l=>l-k),V j):=by
      rw[Finset.sum_image]
      exact fun a _ b _ hab=>by omega
    _≤B:=mul_le_mul_of_nonneg_left (hVs.sum_le_tsum _ (fun i _=>hV i)) (by norm_num)

end
end R532
