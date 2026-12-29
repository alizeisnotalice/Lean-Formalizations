module
public import R532.CFJLZ36.ForwardNorm

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def finiteTimeSelector (F:ℝ×ℝ→ℂ)(t:ℕ→ℝ):ℕ→ℝ→ℝ
  | 0,_=>t 0
  | n+1,x=>if ‖F (finiteTimeSelector F t n x,x)‖≤‖F (t (n+1),x)‖ then t (n+1) else finiteTimeSelector F t n x

theorem finiteTimeSelector_measurable {F:ℝ×ℝ→ℂ}(hF:Measurable F)(t:ℕ→ℝ)(n:ℕ):
    Measurable (finiteTimeSelector F t n):=by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x=>if ‖F (finiteTimeSelector F t n x,x)‖≤‖F (t (n+1),x)‖ then t (n+1) else finiteTimeSelector F t n x)
    exact measurable_const.ite
      (measurableSet_le ((hF.comp (ih.prodMk measurable_id)).norm) ((hF.comp (measurable_const.prodMk measurable_id)).norm)) ih

theorem finiteTimeSelector_range (F:ℝ×ℝ→ℂ){t:ℕ→ℝ}(ht:∀i,|t i| ≤1)(n:ℕ)(x:ℝ):
    |finiteTimeSelector F t n x| ≤1:=by
  induction n with
  | zero => exact ht _
  | succ n ih => unfold finiteTimeSelector;split;exact ht _;exact ih

theorem finiteTimeSelector_step (F:ℝ×ℝ→ℂ)(t:ℕ→ℝ)(n:ℕ)(x:ℝ):
    ‖F (finiteTimeSelector F t (n+1) x,x)‖=
      max ‖F (finiteTimeSelector F t n x,x)‖ ‖F (t (n+1),x)‖:=by
  change ‖F ((if ‖F (finiteTimeSelector F t n x,x)‖≤‖F (t (n+1),x)‖ then t (n+1) else finiteTimeSelector F t n x),x)‖=_
  split
  · rename_i h
    exact (max_eq_right h).symm
  · rename_i h
    exact (max_eq_left (le_of_not_ge h)).symm

theorem finiteTimeSelector_monotone (F:ℝ×ℝ→ℂ)(t:ℕ→ℝ)(x:ℝ):
    Monotone (fun n=>‖F (finiteTimeSelector F t n x,x)‖):=
  monotone_nat_of_le_succ (fun n=>by rw [finiteTimeSelector_step];exact le_max_left _ _)

theorem finiteTimeSelector_dominates (F:ℝ×ℝ→ℂ)(t:ℕ→ℝ)(n:ℕ)(x:ℝ):
    ‖F (t n,x)‖≤‖F (finiteTimeSelector F t n x,x)‖:=by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [finiteTimeSelector_step];exact le_max_right _ _

/-- The true maximal norm over all rational times, with a common
measurable maximizing selector for every finite prefix. -/
theorem maximal_of_selected {α s p:ℝ}(hα:0<α)(hs:0<s)(hp:0<p)
    {C:ℝ}(hC:0<C)
    (hSelected:∀T:ℝ→ℝ,Measurable T→(∀y,|T y| ≤1)→∀f:GlideSchwartz,
      eLpNorm (fun x=>actualEndpointMultiplier α s 0 0 0 (T x) x f) (ENNReal.ofReal p) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume):
    ∀f:GlideSchwartz,eLpNorm (actualEndpointMaximal α s 0 0 0 f) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  intro f
  obtain ⟨e,he⟩:=exists_surjective_nat ℚ
  let t:=fun n=>actualEndpointTime (e n:ℝ)
  let F:=fun z:ℝ×ℝ=>actualEndpointMultiplier α s 0 0 0 z.1 z.2 f
  have hF:Measurable F:=(actualEndpoint_multiplier_continuous hα hs 0 0 0 f).measurable
  let T:=finiteTimeSelector F t
  have hTm(n:ℕ):Measurable (T n):=finiteTimeSelector_measurable hF t n
  have hT(n:ℕ)(x:ℝ):|T n x| ≤1:=finiteTimeSelector_range F (fun n=>actualEndpointTime_abs _) n x
  let U:=fun n x=>ENNReal.ofReal ‖F (T n x,x)‖
  have hUm(n:ℕ):Measurable (U n):=((hF.comp ((hTm n).prodMk measurable_id)).norm).ennreal_ofReal
  have hMon:Monotone U:=fun i j hij x=>ENNReal.ofReal_le_ofReal (finiteTimeSelector_monotone F t x hij)
  have hEq(x:ℝ):actualEndpointMaximal α s 0 0 0 f x=⨆n:ℕ,U n x:=by
    apply le_antisymm
    · unfold actualEndpointMaximal
      apply iSup_le
      intro r
      obtain ⟨n,hn⟩:=he r
      rw [←hn]
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (finiteTimeSelector_dominates F t n x))
    · exact iSup_le (fun n=>actualEndpoint_maximal_norm_le hα hs (hT n x) 0 0 0 x f)
  let S:=ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume
  have hP:∀n,(∫⁻x,(U n x)^p)≤S^p:=by
    intro n
    have H:=hSelected (T n) (hTm n) (hT n) f
    have hm:Measurable (fun x=>F (T n x,x)):=hF.comp ((hTm n).prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le] at H
    have h':(∫⁻x,(U n x)^p)^(1/p)≤S:=by
      simpa only [U,←ofReal_norm] using H
    have HP:=ENNReal.rpow_le_rpow h' hp.le
    rwa [←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one] at HP
  have hTop(x:ℝ):(actualEndpointMaximal α s 0 0 0 f x)^p=⨆n:ℕ,(U n x)^p:=by
    rw [hEq,ENNReal.iSup_rpow_of_nonneg hp.le]
  have hInt:(∫⁻x,(actualEndpointMaximal α s 0 0 0 f x)^p)≤S^p:=by
    simp_rw [hTop]
    rw [lintegral_iSup (fun n=>(hUm n).pow_const p) (fun i j hij x=>ENNReal.rpow_le_rpow (hMon hij x) hp.le)]
    exact iSup_le hP
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top
    (actualEndpointMaximal_measurable hα hs 0 0 0 f).aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  change (∫⁻x,(actualEndpointMaximal α s 0 0 0 f x)^p)^(1/p)≤S
  exact (ENNReal.rpow_le_rpow hInt (one_div_nonneg.mpr hp.le)).trans_eq (by rw [←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one])

end
end R532.CFJLZ36
