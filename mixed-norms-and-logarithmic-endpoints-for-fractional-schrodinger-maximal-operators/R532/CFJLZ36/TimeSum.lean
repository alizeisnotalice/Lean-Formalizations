module
public import R532.CFJLZ36.HighNorm
public import R532.CFJLZ36.TimePartition

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem real_norm_const_mul (a:ℝ)(ha:0≤a)(f:ℝ→ℝ)(p:ℝ≥0∞):
    eLpNorm (fun x=>a*f x) p volume=ENNReal.ofReal a*eLpNorm f p volume:=by
  change eLpNorm (a • f) p volume=_
  rw [eLpNorm_const_smul,←ofReal_norm,Real.norm_of_nonneg ha]

theorem finite_geometric_coeff_bound (C:ℝ)(hC:0≤C){r:ℝ}(hr:0≤r)(hr1:r<1)
    (I:Finset ℕ)(M:ℝ≥0∞):
    (∑j∈I,ENNReal.ofReal (C*r^j)*M)≤ENNReal.ofReal (C/(1-r))*M:=by
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←Finset.mul_sum]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (finite_geometric_sum hr hr1 I) hC).trans_eq (by ring)

theorem centeredMax_norm_bound {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g){q:ℝ}(hq:1<q):
    eLpNorm (shortInteriorCenteredMax (fun x=>‖g x‖)) (ENNReal.ofReal q) volume≤
       ENNReal.ofReal ((6*q*2^(q-1)/(q-1))^(1/q))*eLpNorm g (ENNReal.ofReal q) volume:=by
  let m:=shortInteriorCenteredMax (fun x=>‖g x‖)
  have hm:Measurable m:=shortInteriorCenteredMax_measurable _
  have hm0:∀x,0 ≤ m x:=fun _=>ENNReal.toReal_nonneg
  have hq0:0<q:=zero_lt_one.trans hq
  have hqp:ENNReal.ofReal q≠0:=by positivity
  have H:=shortInteriorCenteredMax_strong hg.norm hI.norm (fun _=>norm_nonneg _) hq
  have hNorm(x:ℝ):‖m x‖ₑ^q=ENNReal.ofReal (m x^q):=by
    rw [←ofReal_norm,Real.norm_of_nonneg (hm0 x),ENNReal.ofReal_rpow_of_nonneg (hm0 x) hq0.le]
  have hgNorm(x:ℝ):‖g x‖ₑ^q=ENNReal.ofReal (‖g x‖^q):=by rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hg.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le]
  simp_rw [hNorm,hgNorm]
  refine (ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
      ENNReal.ofReal_rpow_of_nonneg (by positivity [sub_pos.mpr hq]) (one_div_nonneg.mpr hq0.le)]

def highIndex (α:ℝ)(I:Finset ℕ)(h:ℕ):Finset ℕ:=I.filter (fun j=>h∈highTimes α j)

theorem sum_high_reorder (α:ℝ)(I:Finset ℕ)(f:ℕ→ℕ→ℝ):
    (∑j∈I,∑h∈highTimes α j,f j h)=
      ∑h∈I.biUnion (highTimes α),∑j∈highIndex α I h,f j h:=by
  let H:=I.biUnion (highTimes α)
  have hS:∀j∈I,highTimes α j⊆H:=fun j hj k hk=>Finset.mem_biUnion.mpr ⟨j,hj,hk⟩
  calc
    _=∑j∈I,∑h∈H,if h∈highTimes α j then f j h else 0:=by
      apply Finset.sum_congr rfl;intro j hj
      rw [←Finset.sum_filter]
      congr 1
      ext h;exact ⟨fun hh=> (Finset.mem_filter.mpr ⟨hS j hj hh,hh⟩),fun hh=>(Finset.mem_filter.mp hh).2⟩
    _=∑h∈H,∑j∈I,if h∈highTimes α j then f j h else 0:=Finset.sum_comm
    _=_:=by simp_rw [highIndex,Finset.sum_filter];rfl

end
end R532.CFJLZ36
