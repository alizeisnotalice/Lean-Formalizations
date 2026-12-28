module
public import R529.GaussianAngular
public import R529.LinePolynomial

@[expose] public section
namespace R529
open Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {p:Type*}[Fintype p][DecidableEq p]

def signEvent (u v:EuclideanSpace ℝ p):Set (EuclideanSpace ℝ p) :=
  {z | inner ℝ u z * inner ℝ v z < 0}

lemma signEvent_measurable (u v:EuclideanSpace ℝ p):MeasurableSet (signEvent u v):=
  measurableSet_lt (by fun_prop) measurable_const

lemma antipodal_event_mass (u:EuclideanSpace ℝ p)(hu:‖u‖=1):
    (stdGaussian (EuclideanSpace ℝ p)) (signEvent u (-u))=1:=by
  have h:=gaussian_unit_scalar_law u hu
  have hset:signEvent u (-u)=(fun z=>inner ℝ u z) ⁻¹' ({0}:Set ℝ)ᶜ:=by
    ext z
    simp only [signEvent,mem_setOf_eq,inner_neg_left,Set.mem_preimage,mem_compl_iff,mem_singleton_iff]
    constructor
    · intro H hz;simp [hz] at H
    · intro H
      have hsq:=sq_pos_of_ne_zero H
      nlinarith
  rw [hset,← Measure.map_apply h.measurable (measurableSet_singleton 0).compl, h.map_eq, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _)]
  have h0:gaussianReal 0 1 ({0}:Set ℝ)=0:=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero) (by simp)
  rw [h0,measure_univ,tsub_zero]

/-- Chord length is bounded by pi times the genuine Gaussian strict sign-change probability. -/
theorem gaussian_chord_le (u v:EuclideanSpace ℝ p)(hu:‖u‖=1)(hv:‖v‖=1):
    ‖u-v‖≤Real.pi*((stdGaussian (EuclideanSpace ℝ p)) (signEvent u v)).toReal:=by
  by_cases huv:u=v
  · subst v; simp only [sub_self,norm_zero]; positivity
  by_cases hanti:v= -u
  · subst v
    rw [antipodal_event_mass u hu,ENNReal.toReal_one,mul_one]
    calc
      ‖u- -u‖=2:=by rw [sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))];norm_num
      _≤Real.pi:=by linarith [Real.pi_gt_three]
  let a:=‖u+v‖/2
  let b:=‖u-v‖/2
  have hs:u+v≠0:=by
    intro h; apply hanti
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
  have hd:u-v≠0:=sub_ne_zero.mpr huv
  let e:EuclideanSpace ℝ p:=‖u+v‖⁻¹ • (u+v)
  let f:EuclideanSpace ℝ p:=‖u-v‖⁻¹ • (u-v)
  have he:‖e‖=1:=norm_smul_inv_norm hs
  have hf:‖f‖=1:=norm_smul_inv_norm hd
  have hEF:inner ℝ e f=0:=by
    dsimp [e,f]
    rw [real_inner_smul_left,real_inner_smul_right,(real_inner_add_sub_eq_zero_iff u v).mpr (hu.trans hv.symm),mul_zero,mul_zero]
  have hA:a^2+b^2=1:=by
    dsimp [a,b]
    rw [div_pow,div_pow,norm_add_sq_real,norm_sub_sq_real,hu,hv];ring
  have ha:0<a:=div_pos (norm_pos_iff.mpr hs) (by norm_num)
  have hb:0<b:=div_pos (norm_pos_iff.mpr hd) (by norm_num)
  have hAe:a•e=(2:ℝ)⁻¹ • (u+v):=by
    dsimp [a,e];rw [smul_smul]; congr 1; field_simp [norm_ne_zero_iff.mpr hs]
  have hBf:b•f=(2:ℝ)⁻¹ • (u-v):=by
    dsimp [b,f];rw [smul_smul];congr 1;field_simp [norm_ne_zero_iff.mpr hd]
  have hU:a•e+b•f=u:=by rw [hAe,hBf];module
  have hV:a•e-b•f=v:=by rw [hAe,hBf];module
  have hLaw:=gaussian_unit_pair_law e f he hf hEF
  have hset:signEvent u v=(fun z=> (inner ℝ e z,inner ℝ f z)) ⁻¹' signCone a b:=by
    ext z
    change inner ℝ u z*inner ℝ v z<0 ↔ (a*inner ℝ e z+b*inner ℝ f z)*(a*inner ℝ e z-b*inner ℝ f z)<0
    rw [← hU,← hV,inner_add_left,inner_sub_left];simp only [real_inner_smul_left]
  have hprob:(stdGaussian (EuclideanSpace ℝ p)) (signEvent u v)=gaussianPair (signCone a b):=by
    rw [hset,← Measure.map_apply hLaw.measurable (signCone_measurable a b),hLaw.map_eq]
    rfl
  rw [hprob]
  convert gaussian_signCone_lower hb hA using 1
  dsimp [b];ring

variable {n d:ℕ}

lemma sample_gaussian_sum {N:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n)
    (t:Fin (N+1)→ℝ)(ht:StrictMono t):
    (∑ i:Fin N,(stdGaussian (CoeffSpace n d))
      (signEvent (radialEval A (x+t i.castSucc•v)) (radialEval A (x+t i.succ•v))))≤d:=by
  classical
  let μ:=stdGaussian (CoeffSpace n d)
  let S:Fin N→Set (CoeffSpace n d):=fun i=>signEvent
    (radialEval A (x+t i.castSucc•v)) (radialEval A (x+t i.succ•v))
  have hS:∀i,MeasurableSet (S i):=fun i=>signEvent_measurable _ _
  change ∑ i:Fin N,μ (S i)≤(d:ℝ≥0∞)
  simp_rw [← lintegral_indicator_one (hS _)]
  rw [← lintegral_finsetSum (f:=fun i=>(S i).indicator 1) _ (fun i _=>measurable_const.indicator (hS i))]
  calc
    _≤∫⁻ z, (d:ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro z
      change (∑i:Fin N,(S i).indicator (fun _=>1:CoeffSpace n d→ℝ≥0∞) z)≤d
      have hh:∀i:Fin N,(S i).indicator (fun _=>1:CoeffSpace n d→ℝ≥0∞) z =
        if i ∈ signChanges (signedLinePoly A z x v) t then 1 else 0:=by
        intro i
        have he:z∈S i ↔ i∈signChanges (signedLinePoly A z x v) t:=by
          simp only [S,signEvent,mem_setOf_eq,signChanges,Finset.mem_filter,Finset.mem_univ,true_and]
          rw [real_inner_comm z (radialEval A (x+t i.castSucc•v)),real_inner_comm z (radialEval A (x+t i.succ•v))]
          exact (signedLinePoly_sign A hA z x v (t i.castSucc) (t i.succ)).symm
        by_cases hm:i∈signChanges (signedLinePoly A z x v) t
        · rw [Set.indicator_of_mem (he.mpr hm),if_pos hm]
        · rw [Set.indicator_of_notMem (fun h=>hm (he.mp h)),if_neg hm]
      simp_rw [hh]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact_mod_cast (signChanges_card_le_degree _ t ht).trans (signedLinePoly_degree A z x v)
    _=_:=by simp [μ]

theorem radialEval_partition_chords {N:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n)
    (t:Fin (N+1)→ℝ)(ht:StrictMono t):
    (∑i:Fin N,‖radialEval A (x+t i.castSucc•v)-radialEval A (x+t i.succ•v)‖)≤Real.pi*d:=by
  let μ:=stdGaussian (CoeffSpace n d)
  let e:Fin N→ℝ≥0∞:=fun i=>μ (signEvent (radialEval A (x+t i.castSucc•v)) (radialEval A (x+t i.succ•v)))
  calc
    _≤∑i:Fin N,Real.pi*(e i).toReal:=by
      apply Finset.sum_le_sum
      intro i hi
      exact gaussian_chord_le _ _ (radialEval_norm A hA _) (radialEval_norm A hA _)
    _=Real.pi*(∑i:Fin N,e i).toReal:=by
      rw [ENNReal.toReal_sum (fun i _=>measure_ne_top μ _),Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact_mod_cast ENNReal.toReal_mono (by finiteness:((d:ℝ≥0∞))≠∞) (sample_gaussian_sum A hA x v t ht)

end
end R529
