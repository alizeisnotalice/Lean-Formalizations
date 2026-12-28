module

public import R543.ActualGaussianFrequency
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- Genuine bounded separated cover, with all centers in the tested set. -/
theorem actual_finite_net {d:ℕ}(S:Set (EVec d))(hS:TotallyBounded S){w:ℝ}(hw:0< w):
    ∃P:Finset (EVec d),(↑P:Set (EVec d))⊆S ∧
      (∀x∈P,∀y∈P,x≠y→ w/2< dist x y) ∧ S⊆⋃x∈P,ball x w :=by
  let e:NNReal:=⟨w/4,by positivity⟩
  have he:e≠0:=by intro h;have hh:=congrArg (fun x:NNReal=>(x:ℝ)) h;change w/4=0 at hh;linarith
  obtain ⟨Q,hQ,hQfin,hQc⟩:=exists_finite_isCover_of_totallyBounded he hS
  have hPack:packingNumber (2*e) S≠⊤:=
    ne_of_lt ((packingNumber_two_mul_le_externalCoveringNumber e S).trans_lt
      ((hQc.externalCoveringNumber_le_encard).trans_lt (Set.encard_ne_top_iff.mpr hQfin).lt_top))
  let A:=maximalSeparatedSet (2*e) S
  have hA:A.Finite:=Set.encard_ne_top_iff.mp (by unfold A;rw [encard_maximalSeparatedSet hPack];exact hPack)
  let P:=hA.toFinset
  have hEq:(↑P:Set (EVec d))=A:=hA.coe_toFinset
  have hSub:(↑P:Set (EVec d))⊆S:=by rw [hEq];exact maximalSeparatedSet_subset
  refine ⟨P,hSub,?_,?_⟩
  · intro x hx y hy hxy
    have hSep:IsSeparated ((2*e:NNReal):ℝ≥0∞) A:=isSeparated_maximalSeparatedSet
    have hh:=hSep (show x∈A by rw [←hEq];exact hx) (show y∈A by rw [←hEq];exact hy) hxy
    change ((2*e:NNReal):ℝ≥0∞)<edist x y at hh
    rw [edist_dist,←ENNReal.ofReal_coe_nnreal] at hh
    have hh':((2*e:NNReal):ℝ)< dist x y:=(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hh
    change 2*(w/4)< dist x y at hh'
    linarith
  · intro x hx
    obtain ⟨y,hy,hdist⟩:=isCover_maximalSeparatedSet hPack hx
    change y∈A at hy
    refine mem_iUnion₂.mpr ⟨y,by rw [←hEq] at hy;exact hy,?_⟩
    have hh:edist x y≤((2*e:NNReal):ℝ≥0∞):=hdist
    rw [edist_dist,←ENNReal.ofReal_coe_nnreal] at hh
    have hh':dist x y≤((2*e:NNReal):ℝ):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
    change dist x y≤ 2*(w/4) at hh'
    exact hh'.trans_lt (by linarith)

/-- Genuine volume comparison for every finite separated set, uniform
in its cardinality and the position of the larger balls. -/
theorem actual_net_overlap {d:ℕ}{w:ℝ}(hw:0< w)(P:Finset (EVec d))
    (hSep:∀x∈P,∀y∈P,x≠y→ w/2< dist x y)(K:ℕ)(x:EVec d):
    (P.filter fun y=>x∈ball y ((K:ℝ)*w)).card≤(4*K+1)^d :=by
  let F:=P.filter fun y=>x∈ball y ((K:ℝ)*w)
  let V:=volume (ball (0:EVec d) (w/4))
  have hVpos:0< V:=measure_ball_pos volume _ (by positivity)
  have hVfin:V≠∞:=measure_ball_lt_top.ne
  have hD:PairwiseDisjoint (↑F:Set (EVec d)) (fun y=>ball y (w/4)):=by
    intro y hy z hz hyz
    apply ball_disjoint_ball
    exact (show w/4+w/4=w/2 by ring).le.trans (hSep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz).le
  have hSub:(⋃y∈F,ball y (w/4))⊆ball x (((4*K+1:ℕ):ℝ)*(w/4)):=by
    intro z hz
    obtain ⟨y,hy,hz'⟩:=mem_iUnion₂.mp hz
    have hxy:dist y x<(K:ℝ)*w:=by rw [dist_comm];exact (Finset.mem_filter.mp hy).2
    have hzy:dist z y< w/4:=hz'
    exact (dist_triangle z y x).trans_lt (by push_cast;linarith)
  have h:=measure_mono (μ:=volume) hSub
  rw [measure_biUnion_finset hD (fun _ _=>measurableSet_ball),
    Measure.addHaar_ball_mul_of_pos volume x (show 0<((↑(4*K+1):ℝ)) by positivity),
    finrank_euclideanSpace_fin] at h
  have hEq:∑y∈F,volume (ball y (w/4))=(F.card:ℝ≥0∞)*V:=by
    simp_rw [Measure.addHaar_ball_center volume]
    simp [V,Finset.sum_const,nsmul_eq_mul]
  rw [hEq,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,←Nat.cast_pow] at h
  have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVfin) h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hh
  have hVR:0< V.toReal:=ENNReal.toReal_pos hVpos.ne' hVfin
  exact_mod_cast ((mul_le_mul_iff_left₀ hVR).mp hh)

theorem actual_net_measure_overlap {d:ℕ}(μ:Measure (EVec d)){w:ℝ}(hw:0< w)
    (P:Finset (EVec d))(hSep:∀x∈P,∀y∈P,x≠y→ w/2< dist x y)(K:ℕ)
    (S:Set (EVec d))(hS:MeasurableSet S):
    (∑x∈P,μ (ball x ((K:ℝ)*w)∩S))≤((4*K+1)^d:ℕ)*μ S :=by
  let ν:=μ.restrict S
  let f (x:EVec d):EVec d→ℝ≥0∞:=(ball x ((K:ℝ)*w)).indicator 1
  calc
    _ = ∑x∈P,∫⁻y,f x y ∂ν:=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (∫⁻ y,f x y ∂ν)=ν (ball x ((K:ℝ)*w)) from lintegral_indicator_one measurableSet_ball,
        Measure.restrict_apply measurableSet_ball]
    _ = ∫⁻y,∑x∈P,f x y ∂ν:=(lintegral_finsetSum P fun _ _=>measurable_one.indicator measurableSet_ball).symm
    _ ≤ ∫⁻_ : EVec d,(((4*K+1)^d:ℕ):ℝ≥0∞) ∂ν:=by
      apply lintegral_mono
      intro y
      simp only [f,Set.indicator_apply,Pi.one_apply,←Finset.sum_filter]
      simpa using (show (((P.filter fun p=>y∈ball p ((K:ℝ)*w)).card:ℕ):ℝ≥0∞)≤
        (((4*K+1)^d:ℕ):ℝ≥0∞) from by exact_mod_cast actual_net_overlap hw P hSep K y)
    _ = _:=by simp [ν]

end
end R545.Actual
