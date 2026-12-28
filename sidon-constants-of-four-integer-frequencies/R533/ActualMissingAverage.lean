module
public import R533.ActualMissingLarge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def circularDistance (t:ℝ):ℝ:=|wrappedAngle t|
def halfCircularDistance (α:ℝ):ℝ:=circularDistance (2*α)/2

theorem circularDistance_bounds (t:ℝ):0≤circularDistance t∧circularDistance t≤π:=
  ⟨abs_nonneg _,abs_le.mpr (wrappedAngle_mem t)⟩

theorem circularDistance_arccos (t:ℝ):circularDistance t=Real.arccos (cos t):=by
  rw[←cos_wrappedAngle t,←Real.cos_abs]
  exact (Real.arccos_cos (abs_nonneg _) (circularDistance_bounds t).2).symm

theorem circularDistance_eq_abs {t:ℝ}(ht:|t|≤π):circularDistance t=|t|:=by
  rw[circularDistance_arccos,←Real.cos_abs,Real.arccos_cos (abs_nonneg _) ht]

theorem circularDistance_congruent {s t:ℝ}(h:phaseCongruent s t):
    circularDistance s=circularDistance t:=by
  rw[circularDistance_arccos,circularDistance_arccos,phaseCongruent_cos h]

theorem circularDistance_neg (t:ℝ):circularDistance (-t)=circularDistance t:=by
  simp[circularDistance_arccos]

theorem circularDistance_second_half {t:ℝ}(ht:π≤t)(ht2:t≤2*π):
    circularDistance t=2*π-t:=by
  have h:phaseCongruent t (t-2*π):=⟨1,by push_cast;ring⟩
  rw[circularDistance_congruent h,circularDistance_eq_abs (by rw[abs_of_nonpos (by linarith)];linarith),
    abs_of_nonpos (by linarith)]
  ring

def missingAverage (g α s:ℝ):ℝ:=(cos (circularDistance (s-α)/g)+cos (circularDistance (s+α)/g))/2
def missingAStar (g α:ℝ):ℝ:=sInf (range (missingAverage g α))

theorem missingAverage_neg_alpha (g α s:ℝ):missingAverage g (-α) s=missingAverage g α s:=by
  unfold missingAverage
  rw[sub_neg_eq_add,show s+ -α=s-α by ring,add_comm]

theorem missingAverage_neg_s (g α s:ℝ):missingAverage g α (-s)=missingAverage g α s:=by
  unfold missingAverage
  rw[show -s-α=-(s+α) by ring,show -s+α=-(s-α) by ring,circularDistance_neg,circularDistance_neg,add_comm]

theorem missingAverage_s_congruent (g α:ℝ){s t:ℝ}(h:phaseCongruent s t):
    missingAverage g α s=missingAverage g α t:=by
  obtain ⟨z,hz⟩:=h
  unfold missingAverage
  rw[circularDistance_congruent (show phaseCongruent (s-α) (t-α) from ⟨z,by linarith⟩),
    circularDistance_congruent (show phaseCongruent (s+α) (t+α) from ⟨z,by linarith⟩)]

theorem missingAStar_alpha_shift (g α:ℝ)(z:ℤ):
    missingAStar g (α+(z:ℝ)*π)=missingAStar g α:=by
  unfold missingAStar
  congr 1
  ext v
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨s-(z:ℝ)*π,?_⟩
    unfold missingAverage
    rw[show s-(α+(z:ℝ)*π)=s-(z:ℝ)*π-α by ring]
    rw[circularDistance_congruent (show phaseCongruent (s+(α+(z:ℝ)*π)) (s-(z:ℝ)*π+α) from ⟨z,by ring⟩)]
  · rintro ⟨s,rfl⟩
    refine ⟨s+(z:ℝ)*π,?_⟩
    unfold missingAverage
    rw[show s+(z:ℝ)*π-(α+(z:ℝ)*π)=s-α by ring]
    rw[circularDistance_congruent (show phaseCongruent (s+(z:ℝ)*π+(α+(z:ℝ)*π)) (s+α) from ⟨z,by ring⟩)]

theorem missingAStar_alpha_neg (g α:ℝ):missingAStar g (-α)=missingAStar g α:=by
  unfold missingAStar
  congr 1
  rw[funext (fun s=>missingAverage_neg_alpha g α s)]

theorem missingAStar_alpha_reduce (g α:ℝ):missingAStar g α=missingAStar g (halfCircularDistance α):=by
  let z:=toIocDiv Real.two_pi_pos (-π) (2*α)
  let β:=wrappedAngle (2*α)/2
  have hβ:α=β+(z:ℝ)*π:=by
    unfold β z
    rw[wrappedAngle_eq]
    ring
  have hAbs:halfCircularDistance α=|β|:=by unfold halfCircularDistance circularDistance β;rw[abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _=missingAStar g (β+(z:ℝ)*π):=by rw[←hβ]
    _=missingAStar g β:=missingAStar_alpha_shift g β z
    _=missingAStar g (halfCircularDistance α):=by
      rw[hAbs]
      by_cases h:0≤β
      · rw[abs_of_nonneg h]
      · rw[abs_of_nonpos ((lt_of_not_ge h).le),missingAStar_alpha_neg]

theorem missingAverage_canonical_s (g α s:ℝ):
    missingAverage g α s=missingAverage g α (circularDistance s):=by
  have hx:phaseCongruent s (wrappedAngle s):=⟨toIocDiv Real.two_pi_pos (-π) s,by rw[wrappedAngle_eq];ring⟩
  rw[missingAverage_s_congruent g α hx]
  unfold circularDistance
  by_cases h:0≤wrappedAngle s
  · rw[abs_of_nonneg h]
  · rw[abs_of_nonpos ((lt_of_not_ge h).le),missingAverage_neg_s]

theorem missingAStar_g_one (α:ℝ):missingAStar 1 α= -|cos α|:=by
  have he(s:ℝ):missingAverage 1 α s=cos s*cos α:=by
    unfold missingAverage circularDistance
    rw[div_one,div_one,Real.cos_abs,Real.cos_abs,cos_wrappedAngle,cos_wrappedAngle,Real.cos_sub,Real.cos_add]
    ring
  have hL:IsLeast (range (missingAverage 1 α)) (-|cos α|):=by
    refine ⟨?_,?_⟩
    · by_cases h:0≤cos α
      · refine ⟨π,?_⟩
        rw[he,Real.cos_pi,abs_of_nonneg h,neg_one_mul]
      · refine ⟨0,?_⟩
        rw[he,Real.cos_zero,abs_of_nonpos ((lt_of_not_ge h).le),one_mul,neg_neg]
    · rintro y ⟨s,rfl⟩
      rw[he]
      calc
        _≤ -|cos s*cos α|:=by rw[abs_mul];nlinarith[abs_cos_le_one s,abs_nonneg (cos α)]
        _≤_:=neg_abs_le _
  exact hL.csInf_eq

theorem missingAverage_first_interval {g α s:ℝ}
    (ha:0≤α)(haπ:α≤π/2)(hs:0≤s)(hsπ:s≤π-α):
    missingAverage g α s=cos (s/g)*cos (α/g):=by
  have h1:|s-α|≤π:=abs_le.mpr ⟨by linarith[Real.pi_pos],by linarith⟩
  have h2:|s+α|≤π:=abs_le.mpr ⟨by linarith[Real.pi_pos],by linarith⟩
  unfold missingAverage
  rw[circularDistance_eq_abs h1,circularDistance_eq_abs h2]
  by_cases hg:g=0
  · simp[hg]
  have hm:cos (|s-α|/g)=cos ((s-α)/g):=by
    by_cases h:0≤s-α
    · rw[abs_of_nonneg h]
    · rw[abs_of_nonpos ((lt_of_not_ge h).le),neg_div,cos_neg]
  rw[hm,abs_of_nonneg (by linarith : 0≤s+α),
    sub_div,show (s+α)/g=s/g+α/g from add_div _ _ _,Real.cos_sub,Real.cos_add]
  ring

theorem missingAverage_second_interval {g α s:ℝ}
    (ha:0≤α)(haπ:α≤π/2)(hs:π-α≤s)(hsπ:s≤π):
    missingAverage g α s=cos ((π-α)/g)*cos ((π-s)/g):=by
  have h1:|s-α|≤π:=abs_le.mpr ⟨by linarith[Real.pi_pos],by linarith⟩
  unfold missingAverage
  rw[circularDistance_eq_abs h1,abs_of_nonneg (by linarith : 0≤s-α),
    circularDistance_second_half (by linarith : π≤s+α) (by linarith[Real.pi_pos] : s+α≤2*π)]
  have hA:(s-α)/g=(π-α)/g-(π-s)/g:=by rw[←sub_div];congr 1;ring
  have hB:(2*π-(s+α))/g=(π-α)/g+(π-s)/g:=by rw[←add_div];congr 1;ring
  rw[hA,hB,Real.cos_sub,Real.cos_add]
  ring

theorem missingAStar_reduced_ge_two {g α:ℝ}(hg:2≤g)(ha:0≤α)(haπ:α≤π/2):
    missingAStar g α=(cos (π/g)+cos ((π-2*α)/g))/2:=by
  have hg':0<g:=by linarith
  have hπ:π-α≤π:=by linarith
  have hαcos:0≤cos (α/g):=Real.cos_nonneg_of_mem_Icc ⟨by have H:=div_nonneg ha hg'.le;linarith[Real.pi_pos],by
    exact (div_le_self ha (by linarith)).trans haπ⟩
  have hβcos:0≤cos ((π-α)/g):=Real.cos_nonneg_of_mem_Icc ⟨by have H:=div_nonneg (show 0≤π-α by linarith[Real.pi_pos]) hg'.le;linarith[Real.pi_pos],by
    exact (div_le_iff₀ hg').2 (by nlinarith[Real.pi_pos])⟩
  have hval:missingAverage g α (π-α)=cos ((π-α)/g)*cos (α/g):=
    missingAverage_first_interval ha haπ (by linarith[Real.pi_pos]) le_rfl
  have hformula:cos ((π-α)/g)*cos (α/g)=(cos (π/g)+cos ((π-2*α)/g))/2:=by
    have ha1:(π-α)/g+α/g=π/g:=by rw[←add_div];congr 1;ring
    have ha2:(π-α)/g-α/g=(π-2*α)/g:=by rw[←sub_div];congr 1;ring
    rw[←ha1,←ha2,Real.cos_add,Real.cos_sub]
    ring
  have hL:IsLeast (range (missingAverage g α)) (cos ((π-α)/g)*cos (α/g)):=by
    refine ⟨⟨π-α,hval⟩,?_⟩
    rintro y ⟨s,rfl⟩
    rw[missingAverage_canonical_s]
    obtain ⟨hs,hsπ⟩:=circularDistance_bounds s
    by_cases h:circularDistance s≤π-α
    · rw[missingAverage_first_interval ha haπ hs h]
      exact mul_le_mul_of_nonneg_right
        (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by exact (div_le_self (by linarith[Real.pi_pos]) (by linarith)).trans hπ)
          (div_le_div_of_nonneg_right h hg'.le)) hαcos
    · rw[missingAverage_second_interval ha haπ (le_of_not_ge h) hsπ]
      exact mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by exact (div_le_self ha (by linarith)).trans (by linarith[Real.pi_pos]))
          (div_le_div_of_nonneg_right (by linarith) hg'.le)) hβcos
  exact hL.csInf_eq.trans hformula

theorem actual_missingAStar_formula (g α:ℝ)(hg:2≤g):
    missingAStar g α=(cos (π/g)+cos ((π-2*halfCircularDistance α)/g))/2:=by
  rw[missingAStar_alpha_reduce g α]
  have hA:=circularDistance_bounds (2*α)
  exact missingAStar_reduced_ge_two hg (by unfold halfCircularDistance;linarith[hA.1])
    (by unfold halfCircularDistance;linarith[hA.2])


/-- The canonical wrapped magnitude is exactly the circular distance,
including at antipodal breakpoints. -/
theorem circularDistance_isLeast (t:ℝ):
    IsLeast (range (fun z:ℤ=>|t-(z:ℝ)*(2*π)|)) (circularDistance t):=by
  refine ⟨⟨toIocDiv Real.two_pi_pos (-π) t,by change |t-(toIocDiv Real.two_pi_pos (-π) t:ℝ)*(2*π)|=circularDistance t;rw[←wrappedAngle_eq];rfl⟩,?_⟩
  rintro d ⟨q,rfl⟩
  let r:=wrappedAngle t
  let z:=toIocDiv Real.two_pi_pos (-π) t-q
  have hr:|r|≤π:=abs_le.mpr (wrappedAngle_mem t)
  have he:t-(q:ℝ)*(2*π)=r+(z:ℝ)*(2*π):=by
    unfold r z
    rw[wrappedAngle_eq]
    push_cast
    ring
  change circularDistance t≤|t-(q:ℝ)*(2*π)|
  rw[he]
  change |r|≤|r+(z:ℝ)*(2*π)|
  by_cases hz:z=0
  · simp[hz]
  · have ha:1≤z.natAbs:=by omega
    have hb:1≤|(z:ℝ)|:=by rw[←natAbs_real];exact_mod_cast ha
    have hc:2*π≤|(z:ℝ)*(2*π)|:=by
      rw[abs_mul,abs_of_nonneg Real.two_pi_pos.le]
      nlinarith[Real.pi_pos]
    have H:|(z:ℝ)*(2*π)|≤|r+(z:ℝ)*(2*π)|+|r|:=by
      calc
        _=|(r+(z:ℝ)*(2*π))-r|:=by ring_nf
        _≤_:=abs_sub _ _
    linarith

theorem halfCircularDistance_isLeast (α:ℝ):
    IsLeast (range (fun z:ℤ=>|α-(z:ℝ)*π|)) (halfCircularDistance α):=by
  have H:=circularDistance_isLeast (2*α)
  have he (z:ℤ):|2*α-(z:ℝ)*(2*π)|=2*|α-(z:ℝ)*π|:=by
    rw[show 2*α-(z:ℝ)*(2*π)=2*(α-(z:ℝ)*π) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  unfold halfCircularDistance
  constructor
  · obtain ⟨z,hz⟩:=H.1
    refine ⟨z,?_⟩
    change |α-(z:ℝ)*π|=circularDistance (2*α)/2
    change |2*α-(z:ℝ)*(2*π)|=circularDistance (2*α) at hz
    rw[←hz,he]
    ring
  · rintro d ⟨z,rfl⟩
    have H':circularDistance (2*α)≤|2*α-(z:ℝ)*(2*π)|:=H.2 ⟨z,rfl⟩
    rw[he] at H'
    linarith
end
end R533.Actual
