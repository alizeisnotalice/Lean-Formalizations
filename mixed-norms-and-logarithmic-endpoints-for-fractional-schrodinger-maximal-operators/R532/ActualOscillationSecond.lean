module
public import R532.ActualOscillationFirst
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem actualSlope_growth {a b lam:ℝ}(hab:a≤b)(u du:ℝ→ℝ)
    (hdu:ContinuousOn du (Icc a b))(hD:∀x∈Icc a b,HasDerivAt u (du x) x)
    (hLow:∀x∈Icc a b,lam≤du x) :
    ∀x∈Icc a b,∀y∈Icc a b,x≤y→lam*(y-x)≤u y-u x:=by
  intro x hx y hy hxy
  have hSub:Icc x y⊆Icc a b:=Icc_subset_Icc hx.1 hy.2
  have hC:=hdu.mono hSub
  have hI:IntervalIntegrable du volume x y:=hC.intervalIntegrable_of_Icc hxy
  have hFTC:∫z in x..y,du z=u y-u x:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hxy];exact fun z hz=>hD z (hSub hz)) hI
  have hM:=intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c:=lam)) hI
    (fun z hz=>hLow z (hSub hz))
  rw [hFTC,intervalIntegral.integral_const,smul_eq_mul] at hM
  linarith

theorem actualSlope_cut {a b t:ℝ}(hab:a≤b)(u:ℝ→ℝ)(hu:ContinuousOn u (Icc a b))
    (hM:MonotoneOn u (Icc a b)):
    ∃c∈Icc a b,
      (a<c→∀x∈Icc a c,u x≤t)∧(c<b→∀x∈Icc c b,t≤u x):=by
  by_cases h:a=b
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,fun h=>False.elim (lt_irrefl _ h),fun h=>False.elim (lt_irrefl _ h)⟩
  by_cases hA:t≤u a
  · exact ⟨a,⟨le_rfl,hab⟩,fun h=>False.elim (lt_irrefl _ h),fun h x hx=>
      hA.trans (hM ⟨le_rfl,hab⟩ hx hx.1)⟩
  by_cases hB:u b≤t
  · exact ⟨b,⟨hab,le_rfl⟩,fun h x hx=>(hM hx ⟨hab,le_rfl⟩ hx.2).trans hB,
      fun h=>False.elim (lt_irrefl _ h)⟩
  obtain ⟨c,hc,he⟩:=intermediate_value_Icc hab hu
    (show t∈Icc (u a) (u b) from ⟨(lt_of_not_ge hA).le,(lt_of_not_ge hB).le⟩)
  refine ⟨c,hc,fun h x hx=>?_,fun h x hx=>?_⟩
  · exact (hM ⟨hx.1,hx.2.trans hc.2⟩ hc hx.2).trans_eq he
  · exact he.symm.le.trans (hM hc ⟨hc.1.trans hx.1,hx.2⟩ hx.1)

theorem actualOscillation_second_pos {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hLow:∀x∈Icc a b,lam≤du x):
    ‖∫x in a..b,actualPhaseExp f x‖≤10/Real.sqrt lam:=by
  let s:=Real.sqrt lam
  have hs:0<s:=Real.sqrt_pos.2 hlam
  have hSq:s*s=lam:=Real.mul_self_sqrt hlam.le
  have hGrowth:=actualSlope_growth hab u du hdu huD hLow
  have hM:MonotoneOn u (Icc a b):=fun x hx y hy hxy=>by
    have H:=hGrowth x hx y hy hxy
    linarith [mul_nonneg hlam.le (sub_nonneg.mpr hxy)]
  obtain ⟨c,hc,hcL,hcR⟩:=actualSlope_cut hab u hu hM (t:= -s)
  obtain ⟨d,hd,hdL,hdR⟩:=actualSlope_cut hab u hu hM (t:=s)
  have hcd:c≤d:=by
    by_contra h
    have h':d<c:=lt_of_not_ge h
    have H:=hcL (hd.1.trans_lt h') d ⟨hd.1,h'.le⟩
    have H':=hdR (h'.trans_le hc.2) d ⟨le_rfl,hd.2⟩
    linarith
  have hLen:d-c≤2/s:=by
    by_cases h:c=d
    · rw [h,sub_self];positivity
    have hlt:c<d:=lt_of_le_of_ne hcd h
    have hV:=hcR (hlt.trans_le hd.2) c ⟨le_rfl,hc.2⟩
    have hU:=hdL (hc.1.trans_lt hlt) d ⟨hd.1,le_rfl⟩
    have hG:=hGrowth c hc d hd hcd
    have hB:lam*(d-c)≤2*s:=by linarith
    apply (le_div_iff₀ hs).2
    have H: (d-c)*s*s≤(2*s):=by
      rw [mul_assoc,hSq,mul_comm];exact hB
    have H':(d-c)*s≤2:=(mul_le_mul_iff_left₀ hs).mp (by simpa [mul_comm,mul_left_comm,mul_assoc] using H)
    exact H'
  have hLsub:Icc a c⊆Icc a b:=Icc_subset_Icc le_rfl hc.2
  have hRsub:Icc d b⊆Icc a b:=Icc_subset_Icc hd.1 le_rfl
  have hL:‖∫x in a..c,actualPhaseExp f x‖≤4/s:=by
    by_cases h:a=c
    · rw [h,intervalIntegral.integral_same,norm_zero];positivity
    have hlt:a<c:=lt_of_le_of_ne hc.1 h
    exact actualOscillation_first hc.1 hs f u du (hf.mono hLsub) (hu.mono hLsub) (hdu.mono hLsub)
      (fun x hx=>hfD x (hLsub hx)) (fun x hx=>huD x (hLsub hx))
      (fun x hx=>by have H:=hcL hlt x hx;linarith [neg_le_abs (u x)])
      (Or.inl (fun x hx=>hlam.le.trans (hLow x (hLsub hx))))
  have hR:‖∫x in d..b,actualPhaseExp f x‖≤4/s:=by
    by_cases h:d=b
    · rw [h,intervalIntegral.integral_same,norm_zero];positivity
    have hlt:d<b:=lt_of_le_of_ne hd.2 h
    exact actualOscillation_first hd.2 hs f u du (hf.mono hRsub) (hu.mono hRsub) (hdu.mono hRsub)
      (fun x hx=>hfD x (hRsub hx)) (fun x hx=>huD x (hRsub hx))
      (fun x hx=>(hdR hlt x hx).trans (le_abs_self _))
      (Or.inl (fun x hx=>hlam.le.trans (hLow x (hRsub hx))))
  have hMid:‖∫x in c..d,actualPhaseExp f x‖≤2/s:=by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx=>le_of_eq (actualPhaseExp_norm f x))).trans ?_
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hcd)]
    exact hLen
  have hInt:∀x∈Icc a b,∀y∈Icc a b,x≤y→IntervalIntegrable (actualPhaseExp f) volume x y:=
    fun x hx y hy hxy=>((actualPhaseExp_continuousOn hf).mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
  have hEq:(∫x in a..b,actualPhaseExp f x)=(∫x in a..c,actualPhaseExp f x)+(∫x in c..d,actualPhaseExp f x)+(∫x in d..b,actualPhaseExp f x):=by
    rw [intervalIntegral.integral_add_adjacent_intervals (hInt a ⟨le_rfl,hab⟩ c hc hc.1) (hInt c hc d hd hcd),
      intervalIntegral.integral_add_adjacent_intervals (hInt a ⟨le_rfl,hab⟩ d hd hd.1) (hInt d hd b ⟨hab,le_rfl⟩ hd.2)]
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hL hMid) hR).trans_eq (by change 4/s+2/s+4/s=10/s;ring)))

theorem actualOscillation_second {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)
    (hLow:(∀x∈Icc a b,lam≤du x)∨(∀x∈Icc a b,du x≤ -lam)):
    ‖∫x in a..b,actualPhaseExp f x‖≤10/Real.sqrt lam:=by
  rcases hLow with h|h
  · exact actualOscillation_second_pos hab hlam f u du hf hu hdu hfD huD h
  · have H:=actualOscillation_second_pos hab hlam (-f) (-u) (-du) hf.neg hu.neg hdu.neg
      (fun x hx=>(hfD x hx).neg) (fun x hx=>(huD x hx).neg)
      (fun x hx=>by change lam≤ -du x;linarith [h x hx])
    have he(x:ℝ):actualPhaseExp (-f) x=(starRingEnd ℂ) (actualPhaseExp f x):=by
      unfold actualPhaseExp
      rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
      simp [Pi.neg_apply,Complex.ofReal_neg]
    simp_rw [he,intervalIntegral.integral_of_le hab] at H
    have H':‖(starRingEnd ℂ) (∫x in Ioc a b,actualPhaseExp f x)‖≤10/Real.sqrt lam:=by
      rw [←integral_conj]
      exact H
    rw [Complex.norm_conj] at H'
    simpa [intervalIntegral.integral_of_le hab] using H'

end
end R532
